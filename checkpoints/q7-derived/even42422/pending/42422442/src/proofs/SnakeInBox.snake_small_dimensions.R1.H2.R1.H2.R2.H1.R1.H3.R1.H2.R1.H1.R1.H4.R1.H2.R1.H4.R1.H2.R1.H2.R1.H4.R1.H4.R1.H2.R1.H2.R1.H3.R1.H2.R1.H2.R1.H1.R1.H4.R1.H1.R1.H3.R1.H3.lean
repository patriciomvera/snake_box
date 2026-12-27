import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s23820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644333632) (lf 57349) (lf 57349)) (node (lf 16577388723) (lf 7527082324569524437036) (lf 16577388723) (lf 16577388723)) (node (lf 14832804045) (lf 107762541953032) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 936838887815544852) (lf 2056427) (lf 2056427))) (node (node (lf 1140957195) (lf 86865713807376) (lf 1140957195) (lf 1140957195)) (node (lf 175926223028280) (lf 7896161322331974303790) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 130852286480404) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 9076897053841562697766) (lf 3359007) (lf 3359007))) (node (node (lf 12819095695) (lf 1080976068271767568) (lf 12819095695) (lf 12819095695)) (node (lf 128107132035269) (lf 9298077847537477845046) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 1130517868967493702) (lf 130307900154029) (lf 130307900154029)) (lf 3490145)) (node (node (lf 11068532865973856059428) (lf 9372026940224896368670) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 108856349229064) (lf 16309182643) (lf 16309182643)) (lf 138546787147792))) (node (node (node (lf 1335435) (lf 1008918479804039244) (lf 1335435) (lf 1335435)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 698136016963354636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 7305658340891777351716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9961376916589078724614) (lf 11543085072) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 125907840344261) (lf 9371765743541136310324) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 1108019656671526968) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 136355548889104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928820162629) (lf 1144050657008795702) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574827) (lf 1130533264412213352) (lf 69826572574827) (lf 69826572574827)) (lf 3260781)) (node (node (lf 61026049810471) (lf 136351521865768) (lf 61026049810471) (lf 61026049810471)) (node (lf 134155184283844) (lf 9372081008709192351820) (lf 134155184283844) (lf 134155184283844)) (node (lf 136905641205941) (lf 1062963868517138440) (lf 136905641205941) (lf 136905641205941)) (lf 112155286634531))) (node (node (node (lf 13221798021) (lf 2031811) (lf 13221798021) (lf 13221798021)) (node (lf 8389140541) (lf 1117015864433705004) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1130534357749841932) (lf 1990885) (lf 1990885)) (node (lf 138555110064352) (lf 9002947946860493013028) (lf 138555110064352) (lf 138555110064352))) (node (node (lf 1466515) (lf 900818886352863248) (lf 1466515) (lf 1466515)) (node (lf 98531217821732469624815622) (lf 8855355988668131672116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1062940781927301158) (lf 132506789404873) (lf 132506789404873)) (lf 3473729)) (node (node (lf 127005875364007) (lf 8855247890182446678046) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 2031680) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 936825693675814920) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3252619)) (node (node (lf 16107552940) (lf 136352864206888) (lf 16107552940) (lf 16107552940)) (node (lf 189121772027976) (lf 16644964464) (lf 189121772027976) (lf 189121772027976)) (node (lf 69826975031351) (lf 8560226075896518934540) (lf 69826975031351) (lf 69826975031351)) (lf 1144009973803499566))) (node (node (node (lf 40134926016521) (lf 1144030866671910996) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228309039) (lf 1135002771931004974) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1062934733740933134) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 9002893904764476096550) (lf 3211529) (lf 3211529))) (node (node (lf 1761463) (lf 109955995140112) (lf 1761463) (lf 1761463)) (node (lf 7047028807) (lf 1135043457619820596) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 138004682096696) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 10920724715757726105608) (lf 8855355976573503766558) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12396716465226405969936) (lf 9298077857433082495048) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856721) (lf 747687700647411720) (lf 132507057856721) (lf 132507057856721)) (lf 3539327)) (node (node (lf 64324987297813) (lf 1080980466318344232) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 1135043460572610656) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 8707610878401625505806) (lf 140204310323415) (lf 140204310323415)) (lf 954870335600754742)))) (node (node (node (node (lf 548871) (lf 13423108168) (lf 548871) (lf 548871)) (node (lf 1107989974220161190) (lf 9371756731943835041836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 114359611817992) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 936839987327189012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 42334217707533) (lf 98959536488464) (lf 42334217707533) (lf 42334217707533)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130494776941264932) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 1098987168514752568) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 14362001424) (lf 303139) (lf 303139)) (node (lf 127556839325892) (lf 131953610063926) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057627309) (lf 1071965573368102982) (lf 132507057627309) (lf 132507057627309)) (lf 3195235)) (node (node (lf 11611234469) (lf 810742494416699432) (lf 11611234469) (lf 11611234469)) (node (lf 64327135158293) (lf 123158993305676) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300533) (lf 134148203675656) (lf 68727329300533) (lf 68727329300533)) (lf 10603749406))) (node (node (node (lf 1089541) (lf 1135019264605519939) (lf 1089541) (lf 1089541)) (node (lf 1564827) (lf 1117004869317263404) (lf 1564827) (lf 1564827)) (node (lf 15101305041) (lf 85221546852364) (lf 15101305041) (lf 15101305041)) (node (lf 17114800369) (lf 9002758795676143108132) (lf 17114800369) (lf 17114800369))) (node (node (lf 96217938911367) (lf 1135001672419213328) (lf 96217938911367) (lf 96217938911367)) (node (lf 125907571875973) (lf 954862082686713908) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049378) (lf 139654620758032) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928551661581) (lf 954873077803057216) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361578709332567834670) (lf 1071986464089030764) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3244399)) (node (node (lf 11745452199) (lf 12214255656) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 16644735060) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 1099005860212703240) (lf 139104664330421) (lf 139104664330421)) (lf 117660831105064))) (node (node (node (lf 4764803079) (lf 17046986878) (lf 4764803079) (lf 4764803079)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 85221680775182) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 9076861023945032040484) (lf 3219847) (lf 3219847))) (node (node (lf 5704425491) (lf 1080962874132037648) (lf 5704425491) (lf 5704425491)) (node (lf 1035945575462789314) (lf 16644472884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899593) (lf 1130538757541249062) (lf 136904835899593) (lf 136904835899593)) (lf 3178821)) (node (node (lf 1035927981061849222) (lf 8264961087021922041886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 136353669611584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 747675606019325960) (lf 62129856913489) (lf 62129856913489)) (lf 3187075)) (node (node (lf 1466419) (lf 954875276826345512) (lf 1466419) (lf 1466419)) (node (lf 12765696389844770111562) (lf 17047683198) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13798700558169410289718) (lf 9076861010750892507148) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 918833290969448500))) (node (node (node (lf 9740205152082650513412) (lf 1135024764781297750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 1107970730014720014) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 8707755006783841157158) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 131948912050192) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 954863182198341686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613)) (lf 3178841)) (node (node (lf 11745468587) (lf 117658348077086) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353737) (lf 131954818023496) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177937) (lf 936838887815544840) (lf 16175177937) (lf 16175177937)) (lf 94560953065488)) (node (node (lf 1098981675319574692) (lf 1008923970718318632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321749) (lf 129752774959212) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 936826793187803150) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1008913531129298998)))) (node (node (node (node (lf 1138821) (lf 1135017065582231619) (lf 1138821) (lf 1138821)) (node (lf 35737953542185) (lf 7822239236948668891180) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523604055) (lf 129752774836232) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 108856349229076) (lf 2089087) (lf 2089087))) (node (node (lf 112711552835717) (lf 131948911853584) (lf 112711552835717) (lf 112711552835717)) (node (lf 1663171) (lf 9371954891426951331886) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130511269615927332) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 1071971067906097208) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 16912449552) (lf 1351843) (lf 1351843)) (node (lf 12175328511995280900106) (lf 9371900852629469298742) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127393965) (lf 1044949473161969744) (lf 139104127393965) (lf 139104127393965)) (lf 3342691)) (node (node (lf 15906218149) (lf 954857684640038952) (lf 15906218149) (lf 15906218149)) (node (lf 64327135043605) (lf 139651667968076) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 1044942872669356040) (lf 136905641320629) (lf 136905641320629)) (lf 136350381883422))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 891797947766325260) (lf 942181) (lf 942181)) (node (lf 16980582625) (lf 1044925280483213348) (lf 16980582625) (lf 16980582625))) (node (node (lf 95668115988618) (lf 95661806960656) (lf 95668115988618) (lf 95668115988618)) (node (lf 7822338331541218279556) (lf 1135006070465888308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 137999849816102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 8560226107782356140102) (lf 3309881) (lf 3309881))) (node (node (lf 30239724216359) (lf 136350045372446) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 13690830912) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 1108015258960576620) (lf 140203907735727) (lf 140203907735727)) (lf 3457393)) (node (node (lf 16040452263) (lf 109955995140136) (lf 16040452263) (lf 16040452263)) (node (lf 14967038151) (lf 131955757547606) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040563618382004) (lf 639588116658765836) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 16644595752))) (node (node (node (lf 1171591) (lf 963886881576763476) (lf 1171591) (lf 1171591)) (node (lf 16980091061) (lf 8855256906177794457646) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 85221681070094) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 1044926379994841126) (lf 3318163) (lf 3318163))) (node (node (lf 1302675) (lf 900819985864507408) (lf 1302675) (lf 1302675)) (node (lf 1035945575395639430) (lf 8855392017465150701620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 138001997414456) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 57727112241189) (lf 918821190502973470) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 1144031961552699456) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 1107963581577674760) (lf 132507192107241) (lf 132507192107241)) (lf 3416479)) (node (node (lf 16308936883) (lf 1144026463994478632) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 9371909876321398472788) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 738668407972724750) (lf 136905775538359) (lf 136905775538359)) (lf 1008905283517022260))) (node (node (node (lf 2885787659) (lf 1080987068958376032) (lf 2885787659) (lf 2885787659)) (node (lf 17114325175) (lf 9298077843139431333934) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 16844783636) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 8560226090190170095654) (lf 3244303) (lf 3244303))) (node (node (lf 156136825651220) (lf 918844280247222288) (lf 156136825651220) (lf 156136825651220)) (node (lf 57729259970569) (lf 1135007169977516086) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1130531062973005892) (lf 68727060930637) (lf 68727060930637)) (lf 3342681)) (node (node (lf 15772016811) (lf 139648580960286) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430988) (lf 7896161336625625464904) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974481) (lf 1107975676205760520) (lf 1974481) (lf 1974481)) (lf 1335312)) (node (node (lf 134153036538020) (lf 136355548889128) (lf 134153036538020) (lf 134153036538020)) (node (lf 8389369941) (lf 10402037768) (lf 8389369941) (lf 8389369941)) (node (lf 16712130793) (lf 8707754993589701623822) (lf 16712130793) (lf 16712130793)) (lf 1335360)))) (node (node (node (node (lf 1204359) (lf 963882476215304227) (lf 1204359) (lf 1204359)) (node (lf 516139) (lf 11543248940) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 134150821412872) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 135247849521172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 112161729912970) (lf 783720896249823248) (lf 112161729912970) (lf 112161729912970)) (node (lf 97926090784102505085681668) (lf 100067638165556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 936838890701586468) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 1071984262045827128) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 1135023662652096528) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 1117024661197946934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368015970476) (lf 1130534362313244752) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342697)) (node (node (lf 130303739076749) (lf 900818886352863272) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963908) (lf 9371954907919625748556) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104933028069) (lf 1062958370958917640) (lf 139104933028069) (lf 139104933028069)) (lf 98966985670696))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (node (lf 9224227824150015983770) (lf 139649520484396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 1130531059214909452) (lf 843843) (lf 843843)) (node (lf 139654890193136) (lf 7674737337554715590692) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 44531361898509) (lf 136351119163408) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 936839992360697894) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522875) (lf 9076861048134287851600) (lf 3522875) (lf 3522875))) (node (node (lf 56628003266567) (lf 1116987276191432734) (lf 56628003266567) (lf 56628003266567)) (node (lf 130306960662733) (lf 14227767360) (lf 130306960662733) (lf 130306960662733)) (node (lf 9372026984762366017710) (lf 1130538762775740532) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3228021)) (node (node (lf 131403384938639) (lf 13422362664) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 131956428636256) (lf 6510272597) (lf 6510272597)) (node (lf 2023543) (lf 9076545758776975998988) (lf 2023543) (lf 2023543)) (lf 1135001675037114412))) (node (node (node (lf 1630343) (lf 136353670258772) (lf 1630343) (lf 1630343)) (node (lf 4362592311) (lf 918829986595995694) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130512367651176462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567))) (node (node (lf 1499295) (lf 1080963973643681808) (lf 1499295) (lf 1499295)) (node (lf 40136939708425) (lf 9371909858729212428340) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 138004279394360) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 31338833158153) (lf 1144001175226941470) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192777) (lf 1144052852273938496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194345) (lf 108856348934152) (lf 16175194345) (lf 16175194345)) (lf 3359103)) (node (node (lf 64324987412501) (lf 2031656) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056415) (lf 1144050659022061652) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 7231871352502177021966) (lf 136905775440055) (lf 136905775440055)) (lf 100066497396790))) (node (node (node (lf 13624270987) (lf 138555109433468) (lf 13624270987) (lf 13624270987)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 138002668584980) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 9076734924254977064998) (lf 3391773) (lf 3391773))) (node (node (lf 157236471513119) (lf 1135017065582231568) (lf 157236471513119) (lf 157236471513119)) (node (lf 7047028745) (lf 7822338321638029361206) (lf 7047028745) (lf 7047028745)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 24741897609229) (lf 9371909846634584522782) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 8265105225299742343240) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 1044926379994693640) (lf 16443662547) (lf 16443662547)) (lf 117660831105040)) (node (node (lf 11437260579666835947558) (lf 1116988376642601004) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1024093) (lf 91269867290632) (lf 1024093) (lf 1024093)) (node (lf 1040507) (lf 9076734911060837531662) (lf 1040507) (lf 1040507)) (lf 116561319460928))))) (node (node (node (node (node (lf 90117) (lf 138549404860480) (lf 90117) (lf 90117)) (node (lf 12819292327) (lf 98967589650476) (lf 12819292327) (lf 12819292327)) (node (lf 16980353237) (lf 138001863180296) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 91263223513108) (lf 2072701) (lf 2072701))) (node (node (lf 1140957189) (lf 918821190502694928) (lf 1140957189) (lf 1140957189)) (node (lf 175926223011896) (lf 8855392014166615818286) (lf 175926223011896) (lf 175926223011896)) (node (lf 9003074085041038983332) (lf 138005084798996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408159) (lf 1098986069003108408) (lf 3408159) (lf 3408159))) (node (node (lf 1843359) (lf 136353132675088) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747652) (lf 9371864823832450269238) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823949) (lf 1130531063107223622) (lf 132507057823949) (lf 132507057823949)) (lf 3514795)) (node (node (lf 11068532857727317475340) (lf 1135043456143425566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 1144050658216755272) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 114354578456584) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810737553727979550))) (node (node (node (lf 1597579) (lf 1080976068271767619) (lf 1597579) (lf 1597579)) (node (lf 1548443) (lf 1117002670293975084) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 85221546557452) (lf 15101321425) (lf 15101321425)) (node (lf 17114833145) (lf 7674593222366639472676) (lf 17114833145) (lf 17114833145))) (node (node (lf 9961448974183116652550) (lf 954857684640038928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 112713432342661) (lf 900818886352961588) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 1135039055815114768) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 9372080996614564446262) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767)) (lf 3342701)) (node (node (lf 34637770711055) (lf 1135006070465789992) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 1071971067906097160) (lf 136905641074869) (lf 136905641074869)) (lf 112163272884264))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9076734923155465437220) (lf 3162371) (lf 3162371))) (node (node (lf 1728659) (lf 918833285130780688) (lf 1728659) (lf 1728659)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1130533259983028262) (lf 136904835915977) (lf 136904835915977)) (lf 3506497)) (node (node (lf 819750800901554310) (lf 1116991674238009374) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132676) (lf 16912449600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1044912086343319560) (lf 1974385) (lf 1974385)) (lf 3277175)) (node (node (lf 16107552940) (lf 1135017065582231592) (lf 16107552940) (lf 16107552940)) (node (lf 189122443133000) (lf 138554572243056) (lf 189122443133000) (lf 189122443133000)) (node (lf 65427854778423) (lf 8707800028486463782924) (lf 65427854778423) (lf 65427854778423)) (lf 819754099167117364))) (node (node (node (lf 9740061023700435124228) (lf 1080981571400237142) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1130533258372415502) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 9076680881059448520742) (lf 3260681) (lf 3260681))) (node (node (lf 14429708435) (lf 112155286831120) (lf 14429708435) (lf 14429708435)) (node (lf 4899528713) (lf 9372080995515052818484) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 138005084799032) (lf 15906726059) (lf 15906726059)) (lf 3293515)) (node (node (lf 3154485291) (lf 9298077834343338311710) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 116561655005256) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 90163711868936) (lf 16175177961) (lf 16175177961)) (lf 10939293712)) (node (node (lf 134702322573477) (lf 136353669611560) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 8781397854696597929998) (lf 140204310323383) (lf 140204310323383)) (lf 963870381587324982)))) (node (node (node (node (lf 548875) (lf 13423370312) (lf 548875) (lf 548875)) (node (lf 35737953558581) (lf 7379517379178834346028) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 138002668584968) (lf 6510338135) (lf 6510338135)) (node (lf 16980549869) (lf 1098969576328445972) (lf 16980549869) (lf 16980549869))) (node (node (lf 5167751181) (lf 109955994943504) (lf 5167751181) (lf 5167751181)) (node (lf 680003) (lf 1117010367009701934) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 90170355810340) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 1107994367903711288) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 15033171984) (lf 319523) (lf 319523)) (node (lf 127557309112518) (lf 16644489270) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127590605) (lf 1130534361642156102) (lf 139104127590605) (lf 139104127590605)) (lf 3228003)) (node (node (lf 11611234445) (lf 900814488306286632) (lf 11611234445) (lf 11611234445)) (node (lf 7852433477) (lf 131955086458956) (lf 7852433477) (lf 7852433477)) (node (lf 68727329169461) (lf 135247849521160) (lf 68727329169461) (lf 68727329169461)) (lf 13087522846))) (node (node (node (lf 872488965) (lf 1144026463994478627) (lf 872488965) (lf 872488965)) (node (lf 2056383) (lf 9371864818334892130348) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 137998104985612) (lf 1843421) (lf 1843421)) (node (lf 17114800353) (lf 9076545771971115532324) (lf 17114800353) (lf 17114800353))) (node (node (lf 783713206178758790) (lf 1144008871808172048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 125908377247941) (lf 1008905279020466228) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1107975678689460260) (lf 16577781927) (lf 16577781927)) (node (lf 3178809) (lf 8707908145663846449220) (lf 3178809) (lf 3178809))) (node (node (lf 1026915284114751620) (lf 1144052852273938448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344237589254090412032012) (lf 1080973869248479296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 1130534364192292972) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3285391)) (node (node (lf 11745452175) (lf 1008906378532012072) (lf 11745452175) (lf 11745452175)) (node (lf 14430134471) (lf 138552693194836) (lf 14430134471) (lf 14430134471)) (node (lf 134705544077493) (lf 1099008059235991560) (lf 134705544077493) (lf 134705544077493)) (lf 123158389325864))) (node (node (node (lf 4764852231) (lf 17046683715) (lf 4764852231) (lf 4764852231)) (node (lf 8389107757) (lf 8855247898978539700270) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 738675560569667598) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 9003083054849314373668) (lf 3227907) (lf 3227907))) (node (node (lf 3556941829) (lf 1135006070465789968) (lf 3556941829) (lf 3556941829)) (node (lf 963880284776317062) (lf 138550545711156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803273) (lf 107762541953080) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 8486322024707295297670) (lf 1116992773749653534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 1144030862041055296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 78069083783176) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)) (node (node (lf 3691421747) (lf 1080976068271767592) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 139654889193596) (lf 1827037) (lf 1827037)) (node (lf 13798732086115580952630) (lf 747675606019375118) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 12080930868))) (node (node (node (lf 9740205152083120300038) (lf 1135024762163740739) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 137999715434516) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 8781541983078813581350) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 16643522576) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 1008906378532094006) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 936856485035114564) (lf 68727060930667) (lf 68727060930667)) (lf 3211609)) (node (node (lf 11611234443) (lf 131951999451166) (lf 11611234443) (lf 11611234443)) (node (lf 1080987069898653896) (lf 16644636744) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175145169) (lf 1044925280483049480) (lf 16175145169) (lf 16175145169)) (lf 10939269136)) (node (node (lf 134153036538034) (lf 136353803845672) (lf 134153036538034) (lf 134153036538034)) (node (lf 6510321741) (lf 85221546491912) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 7305793436785970806798) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 136351656992822)))) (node (node (node (node (lf 1204357) (lf 13690830883) (lf 1204357) (lf 1204357)) (node (lf 1405154423445291048) (lf 9297978762848117375020) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6376054815) (lf 138004547862536) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 114354578456596) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 94567463469188) (lf 16643325968) (lf 94567463469188) (lf 94567463469188)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1098992666072973368) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 17046683664) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 8855446061760190873654) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 1130531063778312272) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178857)) (node (node (lf 12684992653) (lf 11677319208) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319301) (lf 8265096220299510841420) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1062957271447273480) (lf 139104664576213) (lf 139104664576213)) (lf 1134996726899245086))) (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (node (lf 1400987) (lf 131952938975276) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 936833944040112140) (lf 827459) (lf 827459)) (node (lf 16980517089) (lf 1098968476816965668) (lf 16980517089) (lf 16980517089))) (node (node (lf 95668115988614) (lf 918829986595848208) (lf 95668115988614) (lf 95668115988614)) (node (lf 8412634141899923931268) (lf 1144013269854847028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139051561) (lf 1130511269750145062) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359035) (lf 8707800060372300988486) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546759) (lf 7527046288075924013086) (lf 30239321546759) (lf 30239321546759)) (node (lf 121510062301381) (lf 1080976068271767616) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 1130538762238869612) (lf 140203773485231) (lf 140203773485231)) (lf 3482023)) (node (node (lf 12819226767) (lf 524328) (lf 12819226767) (lf 12819226767)) (node (lf 16577716439) (lf 16644751446) (lf 16577716439) (lf 16577716439)) (node (lf 9150688575524852891828) (lf 9076437672385918910476) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 94568939257900))) (node (node (node (lf 11208351879) (lf 1008922875703066708) (lf 11208351879) (lf 11208351879)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1098969576328593446) (lf 3350935) (lf 3350935))) (node (node (lf 1499283) (lf 918834384642424848) (lf 1499283) (lf 1499283)) (node (lf 1646665) (lf 1117009267900710964) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 114359611818040) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342661)) (node (node (lf 31338833174537) (lf 10603724830) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192781) (lf 1135039055815114816) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 91262015406088) (lf 16175194349) (lf 16175194349)) (lf 3473789)) (node (node (lf 16308953267) (lf 14227767336) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 1117015867118059604) (lf 1810587) (lf 1810587)) (node (lf 140204444672231) (lf 7305649321597894688782) (lf 140204444672231) (lf 140204444672231)) (lf 136351522775092))) (node (node (node (lf 9597722763) (lf 1135030262339436640) (lf 9597722763) (lf 9597722763)) (node (lf 12819226783) (lf 9371864819434403758126) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 138001863180308) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 8707800042780114944038) (lf 3195157) (lf 3195157))) (node (node (lf 156136825651212) (lf 13422362640) (lf 156136825651212) (lf 156136825651212)) (node (lf 7047094345) (lf 109963377180726) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930605) (lf 1062957274601717828) (lf 68727060930605) (lf 68727060930605)) (lf 3359067)) (node (node (lf 15771984011) (lf 1117009266424315934) (lf 15771984011) (lf 15771984011)) (node (lf 131956429430984) (lf 1117009269242888264) (lf 131956429430984) (lf 131956429430984)) (node (lf 1990771) (lf 91263223513096) (lf 1990771) (lf 1990771)) (lf 116559171977232)) (node (node (lf 1499191) (lf 138555109113896) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 16844488712) (lf 761941) (lf 761941)) (node (lf 16712114409) (lf 8781541969884674048014) (lf 16712114409) (lf 16712114409)) (lf 548928)))) (node (node (node (node (lf 1335431) (lf 963882476215304259) (lf 1335431) (lf 1335431)) (node (lf 11585104751533025017898) (lf 136350985093164) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 138005084798984) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 1098992666072973332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 112161729912964) (lf 810742494416699408) (lf 112161729912964) (lf 112161729912964)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130517866685792292) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1071986461069115448) (lf 3162411) (lf 3162411))) (node (node (lf 88253503491431971867082756) (lf 1144030862041055248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 9298239977124063477814) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1130537660848177232) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178861)) (node (node (lf 8707709974640019669132) (lf 918833285130780712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134155184283858) (lf 9298239989218691383372) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104933028053) (lf 1098987168514752520) (lf 139104933028053) (lf 139104933028053)) (lf 100066497314856))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (node (lf 4362575925) (lf 8855392013067104190508) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139654890193120) (lf 8560226089090658467876) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 44531361898505) (lf 1135002771930857488) (lf 44531361898505) (lf 44531361898505)) (node (lf 56630687883271) (lf 8855337974269622157364) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960348811304) (lf 1130517866820010022) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 9297933719155262193694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 14362001472) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 76969572139016) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3277173)) (node (node (lf 8781505959233624260750) (lf 954873077803057192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272585) (lf 16644833376) (lf 6510272585) (lf 6510272585)) (node (lf 69826975260759) (lf 936825693676175372) (lf 69826975260759) (lf 69826975260759)) (lf 1144008874291871788))) (node (node (node (lf 13356032135) (lf 136353670520916) (lf 13356032135) (lf 13356032135)) (node (lf 4362592303) (lf 11677466670) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 936833944174329870) (lf 1876069) (lf 1876069)) (node (lf 3358983) (lf 8560172046994641551398) (lf 3358983) (lf 3358983))) (node (node (lf 1761439) (lf 136351656099856) (lf 1761439) (lf 1761439)) (node (lf 5436416071) (lf 1117015864970575924) (lf 5436416071) (lf 5436416071)) (node (lf 7315742795) (lf 129752774836280) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 57728185999397) (lf 109961766567966) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750363153) (lf 112163608428616) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974511) (lf 129749619998728) (lf 1974511) (lf 1974511)) (lf 3383707)) (node (node (lf 31339638464533) (lf 16912449576) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826971) (lf 9372081013107238862932) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 7305658328797149446158) (lf 136905775308983) (lf 136905775308983)) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 139654621061246) (lf 13624500363) (lf 13624500363)) (node (lf 1441187619047702584) (lf 16644423726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 127553751547924) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 8707908129171172032550) (lf 3473693) (lf 3473693))) (node (node (lf 1288081174635470862) (lf 1144024264971190288) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016382146554406048989228) (lf 1130537660042870852) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163)) (node (node (lf 33538124849165) (lf 8855446048566051340318) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 1117010368754532424) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1062940778772611080) (lf 16443662515) (lf 16443662515)) (lf 123156241842192)) (node (node (lf 93696104730989123407855654) (lf 9371729710346070769708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 137999849668616) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 9076861011850404134926) (lf 2072827) (lf 2072827)) (lf 117653516083264))))) (node (node (node (node (node (lf 155655) (lf 138546787147840) (lf 155655) (lf 155655)) (node (lf 16577454263) (lf 1116991675177533484) (lf 16577454263) (lf 16577454263)) (node (lf 16980353229) (lf 108862053597192) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 882796790993436692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3020038157) (lf 10603446288) (lf 3020038157) (lf 3020038157)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 138005219033108) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1107993268392067128) (lf 3490079) (lf 3490079))) (node (node (lf 1835166) (lf 1144026463994478608) (lf 1835166) (lf 1835166)) (node (lf 114362699792580) (lf 117659958689846) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104396091597) (lf 1062958374113345606) (lf 139104396091597) (lf 139104396091597)) (lf 3539297)) (node (node (lf 11068532865973856059404) (lf 1144050655398182942) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929188018558074372242) (lf 9372081006510169096264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 127550328602632) (lf 2007157) (lf 2007157)) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 1080976073842098252) (lf 1597587) (lf 1597587)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 738675560435449868) (lf 15101321425) (lf 15101321425)) (node (lf 17114833137) (lf 8560036937906308562980) (lf 17114833137) (lf 17114833137))) (node (node (lf 9961448981879698046982) (lf 1080958476085461008) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 125908377215173) (lf 918833285130879028) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 1144046255204073488) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140365) (lf 918844280247222336) (lf 51132727140365) (lf 51132727140365)) (node (lf 69826438324271) (lf 1130537662458789992) (lf 69826438324271) (lf 69826438324271)) (lf 3162479)) (node (node (lf 61026049777679) (lf 1144013269854748712) (lf 61026049777679) (lf 61026049777679)) (node (lf 7986667603) (lf 123159530176596) (lf 7986667603) (lf 7986667603)) (node (lf 139104664461525) (lf 1107999865461932040) (lf 139104664461525) (lf 139104664461525)) (lf 116559171977256))) (node (node (node (lf 1006706695) (lf 16912449603) (lf 1006706695) (lf 1006706695)) (node (lf 499765) (lf 1144050656337707052) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1107970729880502284) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8707908128071660404772) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 12080021520) (lf 14161436819) (lf 14161436819)) (node (lf 118210990497927) (lf 123157382692916) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803301) (lf 1071947981182058534) (lf 136905372803301) (lf 136905372803301)) (lf 3522881)) (node (node (lf 1035927981531652258) (lf 9371756724247253647390) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8117504253868195217548) (lf 17046683712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 1107962482066030600) (lf 62129856946281) (lf 62129856946281)) (lf 3309943)) (node (node (lf 1966254) (lf 1144024264971190312) (lf 1966254) (lf 1966254)) (node (lf 189122443116616) (lf 139654083887216) (lf 189122443116616) (lf 189122443116616)) (node (lf 13798732086116386390102) (lf 9076734909961325903884) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 98966985769012))) (node (node (node (lf 9740205138888510980100) (lf 136353804476502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 1071941932995690510) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449))) (node (node (lf 14429905055) (lf 524304) (lf 14429905055) (lf 14429905055)) (node (lf 57729259986953) (lf 918834384642506806) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 138005219033144) (lf 16040943819) (lf 16040943819)) (lf 3457357)) (node (node (lf 7181033515) (lf 9371864810638310735902) (lf 7181033515) (lf 7181033515)) (node (lf 132505178579145) (lf 117661166649416) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 882795691481792520) (lf 16175177937) (lf 16175177937)) (lf 112161125400643)) (node (node (lf 134702859460773) (lf 1135023662652096552) (lf 134702859460773) (lf 134702859460773)) (node (lf 1663131) (lf 1144050660901109872) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363734) (lf 9076545759876487626766) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1008906378532012067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873085252239432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772813353) (lf 7527091331768779194412) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620447) (lf 127553751547912) (lf 8523620447) (lf 8523620447)) (node (lf 16980549821) (lf 1107976775717404692) (lf 16980549821) (lf 16980549821))) (node (node (lf 81000834017446539126980612) (lf 112155286634512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 137999715598372) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1044949469739221048) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 16107044880) (lf 352291) (lf 352291)) (node (lf 127557309112516) (lf 8855392018564662329398) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573)) (lf 3260771)) (node (node (lf 12684992677) (lf 918828887084204072) (lf 12684992677) (lf 12684992677)) (node (lf 5704818709) (lf 16644669516) (lf 5704818709) (lf 5704818709)) (node (lf 13724904574675183108148) (lf 891820483057057800) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 954852741804097566))) (node (node (node (lf 1409359877) (lf 1144026468625399884) (lf 1409359877) (lf 1409359877)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 1843409) (lf 882790748511567884) (lf 1843409) (lf 1843409)) (node (lf 17114734817) (lf 891802890870915108) (lf 17114734817) (lf 17114734817))) (node (node (lf 86871016292486) (lf 810743593928343568) (lf 86871016292486) (lf 86871016292486)) (node (lf 117111747289221) (lf 1080962874132135988) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959)) (node (lf 3211577) (lf 9076861041537218084932) (lf 3211577) (lf 3211577))) (node (node (lf 1026919682161262724) (lf 810734797835272222) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 136352864206912) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 1130537662727225452) (lf 132507192090799) (lf 132507192090799)) (lf 3309935)) (node (node (lf 12819226791) (lf 1080963973643681832) (lf 12819226791) (lf 12819226791)) (node (lf 16577650899) (lf 139652204838996) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 1108015258624950280) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 131952334995496))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (node (lf 1024061) (lf 9371756733043346669614) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 747682759824424974) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 891803990382542886) (lf 3285391) (lf 3285391))) (node (node (lf 5704687637) (lf 1144013269854748688) (lf 5704687637) (lf 5704687637)) (node (lf 1035937878814244998) (lf 139650057355316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 138001863180344) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973)) (node (node (lf 31338833174565) (lf 9297978755151535980574) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898083468) (lf 1080981565829988416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171728) (lf 936826793187459080) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375485)) (node (node (lf 12282405043) (lf 136353132675112) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 1117010369559838804) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 891790796242714638) (lf 140204444672243) (lf 140204444672243)) (lf 954870335466537012))) (node (node (node (lf 9740205152083120300036) (lf 1144031966183538774) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819292335) (lf 7896125293534955274286) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 137999849668628) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 9002902911963730853926) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 138546787123216) (lf 1269899) (lf 1269899)) (node (lf 7047028805) (lf 1080963973643763766) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478797) (lf 1130517868833275972) (lf 68726792478797) (lf 68726792478797)) (lf 3277145)) (node (node (lf 15772000427) (lf 16644292638) (lf 15772000427) (lf 15772000427)) (node (lf 123159329734856) (lf 138551887888456) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974505) (lf 1062939679260966920) (lf 1974505) (lf 1974505)) (lf 112155286855696)) (node (node (lf 134152566751396) (lf 136354475016232) (lf 134152566751396) (lf 134152566751396)) (node (lf 8389402717) (lf 137998104625160) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 7674737325460087685134) (lf 16712130805) (lf 16712130805)) (lf 1135007172595253302)))) (node (node (node (node (lf 1597573) (lf 13691805772) (lf 1597573) (lf 1597573)) (node (lf 516157) (lf 900814488306450476) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 130852286480392) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227967) (lf 129749620293652) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112159649513604) (lf 138546786926608) (lf 112159649513604) (lf 112159649513604)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1107999865461932088) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 1080980466318344208) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1117015865104793654) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 1062963871671484496) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625)) (node (node (lf 15906349229) (lf 819754091852234792) (lf 15906349229) (lf 15906349229)) (node (lf 134705007206597) (lf 9371909871923351961676) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 936857579513495560) (lf 139104664576181) (lf 139104664576181)) (lf 1144003926154002462))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (node (lf 2056363) (lf 16644407340) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130517865075179532) (lf 827427) (lf 827427)) (node (lf 16712081633) (lf 1107975676205924388) (lf 16712081633) (lf 16712081633))) (node (node (lf 783713206178758790) (lf 11677319184) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 891803996086911014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391803) (lf 9076861042636729712710) (lf 3391803) (lf 3391803))) (node (node (lf 30239724199943) (lf 8264916051025648255006) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306155323589) (lf 136353132675136) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 1108016360619688046) (lf 140203773452463) (lf 140203773452463)) (lf 3178869)) (node (node (lf 16040583343) (lf 123151745286184) (lf 16040583343) (lf 16040583343)) (node (lf 16577650887) (lf 138552827412566) (lf 16577650887) (lf 16577650887)) (node (lf 9298262528114529304756) (lf 1107962482066096140) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 11544059948))) (node (node (node (lf 13355835527) (lf 1008922877850550356) (lf 13355835527) (lf 13355835527)) (node (lf 138551150149804) (lf 9371765740242601426990) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990851) (lf 1130511268139532302) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1107976775717552166) (lf 3482023) (lf 3482023))) (node (node (lf 1761427) (lf 12214255632) (lf 1761427) (lf 1761427)) (node (lf 4899528773) (lf 9298113875234985246772) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465800) (lf 138002668585016) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162439)) (node (node (lf 57728185999399) (lf 954849988058808350) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750395921) (lf 138555109113920) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194345) (lf 3758260232) (lf 16175194345) (lf 16175194345)) (lf 3506557)) (node (node (lf 8929043885775664726162) (lf 14362001448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827027) (lf 1117024663211212884) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 7674584203072756809742) (lf 140204444672215) (lf 140204444672215)) (lf 136351521988660))) (node (node (node (lf 11476770955) (lf 1144037459110920227) (lf 11476770955) (lf 11476770955)) (node (lf 17114325167) (lf 116559910174766) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 108862053597204) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 8781587019075087368230) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 1080973869248479248) (lf 1302559) (lf 1302559)) (node (lf 5436416009) (lf 8265042165009354391606) (lf 5436416009) (lf 5436416009)) (node (lf 62129722466349) (lf 1130533261996294212) (lf 62129722466349) (lf 62129722466349)) (lf 3391835)) (node (node (lf 8633859947400709554314) (lf 9371900839435329765406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 9298113886230101524552) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 891803990382395400) (lf 7986913395) (lf 7986913395)) (lf 116561319460880)) (node (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369933) (lf 90170355646472) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437736) (lf 9076689875064563744782) (lf 136905708437736) (lf 136905708437736)) (lf 1597504)))) (node (node (node (node (lf 1597575) (lf 963882483530252364) (lf 1597575) (lf 1597575)) (node (lf 1564861) (lf 1135001672419377196) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 135250333057032) (lf 17114587295) (lf 17114587295)) (node (lf 17114783983) (lf 1108015258624950292) (lf 17114783983) (lf 17114783983))) (node (node (lf 1171471) (lf 94562295316496) (lf 1171471) (lf 1171471)) (node (lf 97926681115941660810297348) (lf 8855256909476329340980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1108015258624950328) (lf 3244331) (lf 3244331))) (node (node (lf 88255274378863047984037892) (lf 136353803845648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 9372026953419035902006) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007367613317292) (lf 1130538760359821392) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195245)) (node (node (lf 1433647) (lf 12080021544) (lf 1433647) (lf 1433647)) (node (lf 134154714497220) (lf 9372026965513663807564) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104933028021) (lf 1107994367903711240) (lf 139104933028021) (lf 139104933028021)) (lf 10939269160))) (node (node (node (lf 11074117765) (lf 2031779) (lf 11074117765) (lf 11074117765)) (node (lf 4362575917) (lf 1117009267363840044) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581)) (node (lf 139654890127584) (lf 8707800041680603316260) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 44531361882121) (lf 1144009971319816208) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027736550504451858498) (lf 1117002670830846004) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960214593576) (lf 1044926383417786406) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375425) (lf 9076870070726705397868) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 7527082316872943042590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 15033172032) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374702) (lf 882782497342062600) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309941)) (node (node (lf 16174669997) (lf 963880277192015912) (lf 16174669997) (lf 16174669997)) (node (lf 6510256201) (lf 138553498501216) (lf 6510256201) (lf 6510256201)) (node (lf 69826975260727) (lf 1107962482066391052) (lf 69826975260727) (lf 69826975260727)) (lf 900815587817930787))) (node (node (node (lf 22541129293831) (lf 1135023665269669972) (lf 22541129293831) (lf 22541129293831)) (node (lf 4362592287) (lf 954858784151830574) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437)) (node (lf 3490055) (lf 8707745999584586399782) (lf 3490055) (lf 3490055))) (node (node (lf 1499271) (lf 1135007169977434128) (lf 1499271) (lf 1499271)) (node (lf 57729796874311) (lf 9298239976024551850036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 138004547862584) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 57727112224777) (lf 112160789856286) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843385361) (lf 7822338331533634011208) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 134148203380744) (lf 16175194321) (lf 16175194321)) (lf 3408255)) (node (node (lf 64325255864357) (lf 17046683688) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 9372026971011221946454) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 7674593210272011567118) (lf 140204310421719) (lf 140204310421719)) (lf 954863187500105782))) (node (node (node (lf 7453250302387237781643) (lf 86864103194640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 138004279394324) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 9003056034351061729318) (lf 3490077) (lf 3490077))) (node (node (lf 1302671) (lf 13690830864) (lf 1302671) (lf 1302671)) (node (lf 128106595147973) (lf 8855355989767643299894) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101)) (lf 3375457)) (node (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1098969576328445960) (lf 16577880275) (lf 16577880275)) (lf 123158389325840)) (node (node (lf 11437512784544570728498) (lf 810742495222071340) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 15101305037) (lf 10402332680) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 747687700647411732) (lf 2089211) (lf 2089211)) (lf 123156241842240))))) (node (node (node (node (node (lf 286727) (lf 918844288233209928) (lf 286727) (lf 286727)) (node (lf 16577388711) (lf 9297969755648862617644) (lf 16577388711) (lf 16577388711)) (node (lf 1135030266232471756) (lf 138001997414408) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088513050675216444) (lf 891803990382395412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5167521805) (lf 1144001175226662928) (lf 5167521805) (lf 5167521805)) (node (lf 581699) (lf 9371900848231422787630) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 936857579513495608) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 14227767312) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747652) (lf 123157516910646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091565) (lf 1130533262130511942) (lf 139104396091565) (lf 139104396091565)) (lf 3162467)) (node (node (lf 11068532865973856010252) (lf 9372080983420424912926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 130849266139144) (lf 68727329415221) (lf 68727329415221)) (lf 10940039198))) (node (node (node (lf 7158066364012550996100) (lf 136353133649996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1130494775330652172) (lf 1843423) (lf 1843423)) (node (lf 17114833121) (lf 8707610890496253411364) (lf 17114833121) (lf 17114833121))) (node (node (lf 96217938911371) (lf 136350984929296) (lf 96217938911371) (lf 96217938911371)) (node (lf 117111478853765) (lf 12080119860) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1098968479434702884) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 8560226106682844512324) (lf 3408175) (lf 3408175))) (node (node (lf 125906229436549) (lf 138555109113872) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 13422362688) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 1130538761970434152) (lf 69826438291503) (lf 69826438291503)) (lf 3211631)) (node (node (lf 11142328850567594852366) (lf 900819985864507432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7986667591) (lf 131955623329876) (lf 7986667591) (lf 7986667591)) (node (lf 139104664461493) (lf 1062977062656868360) (lf 139104664461493) (lf 139104664461493)) (lf 116561319460904))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1130538755796418572) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 9003056033251550101540) (lf 3195139) (lf 3195139))) (node (node (lf 3556941843) (lf 954862082686615568) (lf 3556941843) (lf 3556941843)) (node (lf 127007083520135) (lf 131953475846196) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388489) (lf 1130534359494672422) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)) (node (node (lf 1035923583015338118) (lf 819741997895434270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 1080980466318344256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 738668406630367240) (lf 62129856946257) (lf 62129856946257)) (lf 3342711)) (node (node (lf 1966252) (lf 13690830888) (lf 1966252) (lf 1966252)) (node (lf 778333) (lf 16913465468) (lf 778333) (lf 778333)) (node (lf 13798732086116386258998) (lf 9076842996352382992396) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 900818892459933748))) (node (node (node (lf 79791760605864921497911300) (lf 136353804738646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243487) (lf 9298059828740921819182) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1130534357884059662) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 963870386419810438) (lf 116553870213136) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 5436416069) (lf 12214337590) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 891820488761327684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244369)) (node (node (lf 90068884478223274941366282) (lf 116558836432926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 123158724870216) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974509) (lf 891802890870751240) (lf 1974509) (lf 1974509)) (lf 116559171977283)) (node (node (lf 103366241173668) (lf 1144030862041055272) (lf 103366241173668) (lf 103366241173668)) (node (lf 9224371956932425629850) (lf 9372081028500401651824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 891790796243009550) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1008906383028650038)))) (node (node (node (node (lf 1106053) (lf 963880284506996808) (lf 1106053) (lf 1106053)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 138004279394312) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 107756703383572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112711552835723) (lf 327696) (lf 112711552835723) (lf 112711552835723)) (node (lf 1630403) (lf 1117015864567922734) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 1062963868517138488) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 2031632) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845)) (lf 3309923)) (node (node (lf 11611185293) (lf 11543085096) (lf 11611185293) (lf 11611185293)) (node (lf 7852433429) (lf 138552156323916) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320661) (lf 936856480001851400) (lf 136905641320661) (lf 136905641320661)) (lf 136350045331486))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1130511268005314572) (lf 843877) (lf 843877)) (node (lf 16980582641) (lf 936838887815708708) (lf 16980582641) (lf 16980582641))) (node (node (lf 95667109314694) (lf 819750793317302288) (lf 95667109314694) (lf 95667109314694)) (node (lf 8412670172896167502018) (lf 136351521964084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 91269867438118) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 9003083072441500418116) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113556504708) (lf 10603528222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 1144024264971190336) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058031) (lf 1108015261108060268) (lf 132507192058031) (lf 132507192058031)) (lf 3408241)) (node (node (lf 11745419407) (lf 136351656099880) (lf 11745419407) (lf 11745419407)) (node (lf 135804653068487) (lf 123159664394326) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513076) (lf 1108019656671526920) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 131954482479144))) (node (node (node (lf 9666409167489381498887) (lf 963886874261880867) (lf 9666409167489381498887) (lf 9666409167489381498887)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1130494775464869902) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 936839987327336486) (lf 3293443) (lf 3293443))) (node (node (lf 10182981059645083369476) (lf 100059853537296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486466154191170060422) (lf 7896161325630509187124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 108862053597240) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741)) (node (node (lf 22542605918217) (lf 9371765731446508404766) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 136353803845696) (lf 1712209) (lf 1712209)) (node (lf 1657386792527921232) (lf 1044913185854963720) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3391869)) (node (node (lf 12148170899) (lf 1135019264605519912) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 9298122900026426048596) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 6125057700878335901710) (lf 136905775538391) (lf 136905775538391)) (lf 963869287243235380))) (node (node (node (lf 1006739467) (lf 1080987066810892384) (lf 1006739467) (lf 1006739467)) (node (lf 12819292319) (lf 8855355985369596788782) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 10402332692) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 9076689888258703278118) (lf 3211535) (lf 3211535))) (node (node (lf 4093812749) (lf 139646432968720) (lf 4093812749) (lf 4093812749)) (node (lf 4899512329) (lf 136351656181814) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 1044942876092203076) (lf 68726792478765) (lf 68726792478765)) (lf 3293529)) (node (node (lf 11745452171) (lf 138549069316126) (lf 11745452171) (lf 11745452171)) (node (lf 131955422757064) (lf 139651399532616) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175145169) (lf 1098968476816801800) (lf 16175145169) (lf 16175145169)) (lf 286736)) (node (node (lf 1098981675319574692) (lf 1144037459110920232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794717) (lf 85221680726024) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 8560181040999756775438) (lf 136905775554793) (lf 136905775554793)) (lf 524323)))) (node (node (node (node (lf 1138823) (lf 954875284275494988) (lf 1138823) (lf 1138823)) (node (lf 499755) (lf 918828887084367916) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 138004682096648) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 134148203675668) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 918828891447050372) (lf 139646432772112) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97926681115943860034904130) (lf 9372080992216517935150) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 936838892849070116) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1062977062656868408) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 136353669611536) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 9371954895824997842998) (lf 15772246155) (lf 15772246155)) (node (lf 8855504637150434525356) (lf 1130533262801600592) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309929)) (node (node (lf 15906218125) (lf 98960341893160) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653364932) (lf 1117015866581188684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706483601589) (lf 1044943972181000200) (lf 134706483601589) (lf 134706483601589)) (lf 98959536488483))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (node (lf 2056347) (lf 138550008840236) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 1044920335097200652) (lf 942183) (lf 942183)) (node (lf 1144052860462170336) (lf 7674728330355460833316) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 9346855575561) (lf 1080959575597105168) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670172895966150788) (lf 7822320306140008218676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 1130512369261789222) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 8707908152260916215888) (lf 3473723) (lf 3473723))) (node (node (lf 56628540203047) (lf 8855211861385427648542) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1144026463994478656) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 1130538762373087342) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195253)) (node (node (lf 16040452239) (lf 918844280247222312) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 139652339056726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 7674584201973245181964) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 954870334929666092))) (node (node (node (lf 1368199) (lf 1080980471888609364) (lf 1368199) (lf 1368199)) (node (lf 1564735) (lf 900815587818078254) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 891797947900542990) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 1302663) (lf 954863182198259728) (lf 1302663) (lf 1302663)) (node (lf 57729259987013) (lf 9371900851529957670964) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 127553751547960) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211591)) (node (node (lf 57727112241161) (lf 136350045569054) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418129) (lf 139654620758080) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 107756703088648) (lf 132507192074449) (lf 132507192074449)) (lf 3539325)) (node (node (lf 1482805) (lf 15033172008) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 9372026969911710318676) (lf 1827019) (lf 1827019)) (node (lf 140204444672183) (lf 8560027918612425900046) (lf 140204444672183) (lf 140204444672183)) (lf 1135006073083625524))) (node (node (node (lf 13624254603) (lf 1144046257687216240) (lf 13624254603) (lf 13624254603)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 138001997414420) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 9002947947960004640806) (lf 3375389) (lf 3375389))) (node (node (lf 157234323775502) (lf 136352864206864) (lf 157234323775502) (lf 157234323775502)) (node (lf 57729796874249) (lf 1117002670965063734) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1071964473856475204) (lf 68726792429645) (lf 68726792429645)) (lf 3490139)) (node (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 936839987327189000) (lf 16577896691) (lf 16577896691)) (lf 117653516083216)) (node (node (lf 65424767508519) (lf 8855220876281263800364) (lf 65424767508519) (lf 65424767508519)) (node (lf 761933) (lf 137999715434504) (lf 761933) (lf 761933)) (node (lf 1024123) (lf 8560226076996030562318) (lf 1024123) (lf 1024123)) (lf 116553870237760)))) (node (node (node (node (lf 1204363) (lf 1008918477656555596) (lf 1204363) (lf 1204363)) (node (lf 1548467) (lf 1144008871808335916) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 138005219033096) (lf 1843297) (lf 1843297)) (node (lf 17114718431) (lf 747687701855387684) (lf 17114718431) (lf 17114718431))) (node (node (lf 25840603766799) (lf 900814488306286608) (lf 25840603766799) (lf 25840603766799)) (node (lf 117111747322053) (lf 9297978767246163886132) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 1108016358136594488) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414891845003001860) (lf 136354475016208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710733) (lf 1135043457754038326) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1062977065811017832) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 25841409253391) (lf 1008905279020367912) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 1144050658485190732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 1044949469739221000) (lf 136905641205973) (lf 136905641205973)) (lf 109964249595944))) (node (node (node (lf 13221601413) (lf 2031683) (lf 13221601413) (lf 13221601413)) (node (lf 532541) (lf 9371909854331165917228) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 1071941932861472780) (lf 1925349) (lf 1925349)) (node (lf 139654621692128) (lf 8781587017975575740452) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 5570207763) (lf 98960341893136) (lf 5570207763) (lf 5570207763)) (node (lf 12027736542807803314182) (lf 9371846808334429126708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803303) (lf 1130531060959739942) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408193) (lf 9076897092324469669996) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952352403462) (lf 98966650126366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 16107044928) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788341934) (lf 891789696731021320) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342709)) (node (node (lf 16107552940) (lf 1080973869248479272) (lf 16107552940) (lf 16107552940)) (node (lf 1549291054145634376) (lf 139653010145376) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 69826975162455) (lf 7674737324360576057356) (lf 69826975162455) (lf 69826975162455)) (lf 11678277678))) (node (node (node (lf 40133315338247) (lf 1135023662652096579) (lf 40133315338247) (lf 40133315338247)) (node (lf 8523358271) (lf 1080959575597252654) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1130531059349127182) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 8781532975879558823974) (lf 3178761) (lf 3178761))) (node (node (lf 1761415) (lf 1144014369366392848) (lf 1761415) (lf 1761415)) (node (lf 44535120453641) (lf 9372026952319524274228) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 130852286480440) (lf 16040960235) (lf 16040960235)) (lf 3342663)) (node (node (lf 57728185999369) (lf 8265060166213724373022) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 8855355999663247949896) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177961) (lf 135247849226248) (lf 16175177961) (lf 16175177961)) (lf 3506559)) (node (node (lf 64325255864341) (lf 963886874261880872) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 1144050659156279382) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 8560036925811680657422) (lf 140204310421687) (lf 140204310421687)) (lf 954863182198366262))) (node (node (node (lf 1155085) (lf 774706000279355408) (lf 1155085) (lf 1155085)) (node (lf 175926223028284) (lf 139649654702126) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 129752774836244) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 9076861025044543668262) (lf 3522845) (lf 3522845))) (node (node (lf 1826975) (lf 954875276826345488) (lf 1826975) (lf 1826975)) (node (lf 128107132035271) (lf 1117004869988352054) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 936857584546742342) (lf 139104127639725) (lf 139104127639725)) (lf 3408225)) (node (node (lf 11068316684945203691532) (lf 9298239963929923944478) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 1107976775717404680) (lf 16577880243) (lf 16577880243)) (lf 138549404860432)) (node (node (lf 12282388647) (lf 7379508371979579588652) (lf 12282388647) (lf 12282388647)) (node (lf 16980386013) (lf 16844783624) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 90163711868948) (lf 2056435) (lf 2056435)) (lf 131952334995520))))))
set_option maxRecDepth 524288 in
private def p23820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3134627805f00860e8c7878e5d1bb1397e07e8cc9885a041265ac24104fd1bb60c6812a8d5b3d443564007890e002400384d90a8a117421d8ecf0975193632686ed0781319e0218c67095a1abe14780e105a1188608981488a5311b40048001071a076c14e8f1f0425145e2fe8620884b1cac357433383e602f40238049008a010c66483331bda39940d78f4e866733240238049008a145c6ed8f4b008e012466485171e0e0ccc72b43b3851a044402080268667011c02480451bb606dc735819d01fa07cc02e805f008602b400f80e7066610941d98e6f085239a42948e670ade0c041b94429866a15a41b8433383e6010c0238049008a376c07e80ad003e039c0088079036e39ac0ce828d196e32d402e805f0666399c21483ad06f639bc2948e5f1cd110a61f3842902090cce146830108e60ccc15a837b07cd145e0f980430226050c6648f07009201140d78deb033a011402481b10a2e37ca6fac05d00be012402280411ba61c946e64517822607cc02e805f009201140218dcd1bce052421e8447095612846fa8def0a5237c419a85690a2e06446e9872583b6001c000848708c61c9272fc479066a0ada664cf0703e602f40238045008633247908e5f1e96377272fc1f31e423d2c6ec8c4f189a397617d828f1e720b2c21e844707620eac19983e7065a0c6400882b2866710a4199836c99933c240ce8f07017a017402f8047008a332472c8ddd1c12393c07e81b71cea32ec65c828f03e6010c05680790022007c07383a307620ed41d58e7907ce37846f18e730a52396e7388de585fa1a3a6f1c479067a0ada6f0c387072a1cf40ef8e769993067402e805f008e01146648dd905f6017402f8047008a010c7a38f391bbe12942548de31bca14a46f083350ad20dba664c19d051e07cc02180fd036e02b403c8f471e06004400f80e707620ed41d58e5b05f63ce421e82b3066a0ccc1f38cc7197e33242948cc29cb7397c6598e5b1cc60f9c29484291cba15a419c83709e1307cc633c0431e6d1cf600280011e1119ce3a586728ca3194439e4c6598ce31941f347258972047c383cf510e2919162408041056514a62478009000e11742a284d909721c4c32287070e4a10ec2de85289e0f3c1c0f98f33017a011c02480431ea63d3c7324f53817a017c023804500863c846ee8e0901fa02ac00f80e707463c3a799cf0703e63cca7a7c11302853cce7a78f4b1e653c260678f0907813d463a586889e67017402f8047009201140218ddb1b9a044c0a5838d094e12846f98f331bdd3d3e0218f21051e017402f8047008a010c00480011e8e3d2c6e58ddf071a1184799829d1bc61b2c252864905a21bac7a6c3a307813d2e07e80b09e93107c1e14f4785fe1a3e24f8f388ca7194c3474f4580ba017c02480450086044c0d881af1be637341c68f331bde12840a4407d81da01f27a1cde31e830e347994f3b835a06a411c4f338012000423084871e753c1e0f98f07017a017402f8047009201147998f411bda06bc7324f41808600240008f39090a12b424f8e091ce20e3479fc4611e7712e4782829c9e670a5405e805f008e010c1868305093e0a3c16883a31e663824787c38d010e3c3a785c3c11e160a72783cf07085a15c41b84f358e561bb203cc07901593c1e14a81f3017a011c024804500863cd478380fd01b63cec6f68f3d851e0b2a79dc0fd1e663772783c10300ba017c7838373037a02144c54f0786360a5402e805f008e0124022804301fa036c7998ddb051e0bfc1688ddf090a3c1a79cc28f05993cd60f980bd00fe04141fe829500ba017c0238049008a010c79a8345062a02b46f68ddd1e6f044c78b4f3586c626e2799c1131e653cae1478f2a9e67052425084ad06113cc600f80e69e5f137c29b4f2d8bfa052c25384ab0c413cae25682cc9e5312ac0a44f2788020e62792c28f05a13c4e78984209e470a3c25682d09e43044c256814a9e3f1b2c3a586ac9e3b0ff41b183448cd71d0433546758e5619d238fc7410e3d3c6e1fe83449e133c243394f198e961b2a78bc4ad02913c5633c86fe8d471d443514f138e9e1bfa788c6d10df61a32787c00900020a64786c3c11e171b2c784c74b0dd53c1e004800108c20a6c25c8f058d961d2c38a4f0381d203b40564ecd88763b3438d44d789be145226ac4d5087a135a780c43d087e14da77fc2810ea91cc615683a08cab19543984eeb84923baa77ec22d03753bee08a811704713be618a83e69def17ec12985110c1d3b862fb8ee09deb014405641fd84b207f2779c6bf0cf31d4433c469b8c8a1a6c0b34ef185220a4c1f3472f8122048c0cd454f8e5e153a777c58507353bb602c82cc9dd70fe427986089dd30734773c169049e08e2772c3f901e13b8e3a786be83fb072c0fe4ee187f2181a76fc47d05691a1e343853f8e921a4229ec53d088e14fa058c0b1002e02ca362c76104f709ec32cc6590d893b76322870708753b6e13a86389db30dec1cd4ed78a9a1824397c72f0e9f1d443a74ed584ba09fc769c0fb1da31af4340c75b0d011a163af87030d091d663ad87589d9f1c4c766c7490e0d3b2e13f867d8eb21d6c35e465784b60a0e11f827f010a1b0c07982818cae19f210ac283042a0a02764c3ef047e03c2763c40f04ba03e2762c31306853b0e5e0835317193b06273823307cd) (q (ReplayFast.packedGroup 6 0xc47e18e23008e15b426784711f8239027e1cf77093e3f0a7e2c66100c9134e24f82fd08e6134a7e1c113028e06bc6ea80451f4211cc2388e371c8200c47e0cf791ce739cc0324fbf9c46054c71742bf80920a1c0a98e2302260afa7bbcf771c5d3ef62b684d49f6301cc0574f779c72012414381531c46044c25082bf828e3e440d7819d1c7e375424882bf0daa1b643a487410cbe19c4051800300c93d3624f8f4d05fa38dc14280311eed3d3614782cf1f623d327ddc5f31c813c7e23784ce80db042c023806b892e3c7a000c06b000201b27dcc2fd09993ede142803105393ed634a8f9e9f67157c2674f99840e17a22e3ce3b0b8e3e627d6c1f3076a3eb27d8c38f1c013ebe0b882389f5b127c14782cf0bd20bf42bb8e371f4e39022e3c49f051e171c7d5ce371f530bf416645c78062171c0368e739ce61b2a2e5c0e1059d171e1428031053a0e3470044378b9610dc2e34c99993217cc72085750b92171c2478dcc9f4f00c47bc4f4580620a747bc83871c8211c47a24f999f3238ea7d0c4a10ada133a7cfc10b093204f2348c13d1f421a422b9c49d0932042c14386610cce19947cf874b0d761bec2ac87090dbe1a5471f8fa509b215cc21d4fa5850e042c24c813d058207cc1d185e89f3f126408582870cc2199c332874b0d761bec38486df0d2a0b0409d83a3033a3e7c2f44fa39c723c860248e431e4212527d0c7490cbe01aa7cec6dd1f0e04ea7ccce391f323e727cfc44f0ae614ec21d84d91c7d3e76711804900d63e6e33386bb0dbe3c3a7ccce39009201ac3338f978d761b7c7cac4951c863e4e2508113040e052224ac287092a0e9c1604f91836237627c7c1d704253e367ba80689f17197c034418b8326062c11c4f899e321b5a7c3c6fb0d293e0e36e8f8309693e1622e84b89eff3dfc25c4f838df61c5a7c0c4b91e163dfe70487129efb00b47004f7b8a2a113c2d64f79850a11a47bbc38b05393dd633386bb0dbe3c2a795c05b1e553dce2bb847d08b13dc61c6829c9dbf0a3476f4f6f805e00ac6db4f6d9eb601247b5c71700d23da637d86649bdf04246f74f678b5a074428e4f65821607dc0aa813d1cd612ea7b1c7410ce13d86085815302763d7e767806885930a3c16441f180aa0b320f6c1f1043e07b278bc68501f116de02d8f168b6316c4558824b13f916c6120823b047a281a28ec5b7088216c228cc51d087e14627aec36307fa0d323a9c5f707ea02246f384f9030a1d4c352c7330d493d6e24584b89eb312040974f5780e6024a7aac5770b5d3a462bb847d0b5d3a3e22b8026868311e41a0851c9d1b3a3474885451d1d3d4e35d87189e9f11e426b4f4780e602aa04bc073012d3d162bb85b29e8702bc0b5807303351ae610d86c70d713d0610385e69e7f03b404a4f3b86fa160a39bc6d70e961cda79bc07301593cce08a816b004d3c86626806a9cd301247344f1f83ee04f2787c4991e170a1c15f4f09850e0134160468b8d161cee395873a9e0f073411c4ed78226129c22c4ecf8a7e197a73bc11108b139d603386898d1239ce3a586609cd714fc3894e69850e0afc0338c4d8daa1d2432f40198032313216ec2f705ba301a447c35f111d399e67181db1905398e2fb8ed69cbf11642ff857d07cd397624d84ce9cb70a1414d4e59850e0af2704c7490da937d61e983e506890476084811c8c0b17dc3024df18bfe37c26f9c28508c20ba414d4df18af20f9a6f7c1db08c600dc08f46ab88c20bb425c409b84261a443a486aa81330264008809a9bd7100414f8344996b096c65a45938b4a164c22c4de7849613e43044de384820fb42058de18842377613f87010e061b0a6edc5fb0806166c3074dd387ea13c476b4649871e03c2323c00d0c92191a168c05905a13736210861b1b971d6437e40098012000478542d1851e0ed425482d098b309d428b472588e60aba376c47509a114a6231811c885312b402fc113028d001e05e804700920114021800700be37b40598e6480bf001c0238049008a017c72f8dda86670e4c1ca83e68287107c082405f800e012402280430226377402f8df30362129c0a3405f800e01240228ddd0226010c1998dd91bde051c0a1843d040607fc6f38049008a316462b805d00be37347a086ed0e4a37ac11c8dd31bea062409543338092001c0228ddd18b2315c0898333035a10a40ff8de71e7601240228c5918ae017402f8dcd0dda37bc2b781c71dd206346e9852903b6372c6f546ed80ba017c02480451e821c946f58dd31bea12043764429800e3774199805d00be01240228f451bd6269c1808def085a15c421489ad0a8a37c26eec043016703f40594dd9822612840a34dcb86022662059c1af0165319e2e484310971313600f80ac835700240008f3e800f319c05e805d00be011c0228c4d1bba382400381aa997310041a441ab81fa393c14780431e960b4405681b3036e10f422684a9093e004400f8e751ce2039c39282091c46073409640079c9e38241d18f0f1cb20eac1d883a301fa32ec65c828f00863d2c0568079035606dc008802107ce39d46f08de31ce6139c72d828f0e4a001c71185730902116416182b4989b319c02280471cbe372c7318c4c989f168c2fa4c4d808a011c6268c4f051e017402f80431e8e39741688ddf1bb212947a14e6398ce01140238e5f1b96) (ReplayFast.packedGroup 6 0x1ca60aa806b1cd612e20a5c113040e3ca202ec05d1ad2052c0af8e2e8dab0674051414b9ad2017417c814a8d63016c79c4691850a11847b84665806201a20a5c6b1074635a402e86910cca010c02380451c46375408984ad076a06bc721814b03e6039436a86bb0cce00040038f471b6d1c7607a81048ccb38bc3488d6900ba1ac41d18e010da2199c33286bb0df61a541da8e4300d61b5471181f307411b6677982788d6335a436c8e23008e017424686911c5e380436886650df61a540358e4309521ac238ccdf107ce030c1c246d98d961a42358c6650df61ac433386bb0e32017425c8f8508b6117c71e8e410aee17b430585e90db216ba348cd691c720124348805d09163dd236ac4890da90a76142829c827b042c09e46eb8216171c0d28f9c8dd302dc03346d983e63e3a36ac7190e8e319a368c02d00d1138627083e68d97016c79145b78cce3d4c25b405d8b6e01741698e3b0d67127c1478eec875f0ebc36842cd851e0b32338c28f00b20ed4167466d88020e6a166c2d3059918562068dcc8b971d2c38e45b79c7201741718d688ae711a41c8858c8137054c0fb809b00d514ee3a4866c886b1d0439441478eb61acc10d405d80ba016402e81471c7507be12781ee87530ea42e341479ad238bc71c804300ae014406b80df01ba388c0a981471c8617c47178d6902a637540a38e43093a17a42bb8e41093238bc0a98e0103da00b40ef89431ec2027c734405d80ba35a2218c28508610e8608985b6873b0e741e683a088630e3401c83c10dd61bbc3a586fb0d961d1414e84310b91051e0268146856b0a3415a43a981463d8c36c42bf887e14ea0a4c49d099d02961ee83d7076d017671d82bf014a379402e8435085e38bc0a48db7000e02dc7d98dd51c46054c7b08069033a199437d8695027a07cc7a280fd035b3cc405541499c5e0ea4052849f051e326c64b814902a619c47114149875202946f2849f051e017421a842f0292388c02380690cca1bec34a806b027a390c7a285ef059e390417e84691c6d05261d480a51bca01740a4857300d105262e58e430226127c1478431085e326c64b86670d761d1c6ec8149035a07cc0ff818b0b920e8c16784cb038d172e08982070b6d15ce02285731ba90ea602e80a5093e116c79040a59c5e172c71c8049014a054c1d48e228c271b747e185c88b9702947df8e3900921cb2052ce391efa012403480a50cce3e5c7114147892a3e1c03540a580923e6c034405d814a01740a38c9b192e38bc0a98e23022612847d98dd9029236dc0d683a91c720a3c2e543a98942044c0a481f31f2238fc7ca86dd0daa1bec3a487450dd2081c72183a707820f0c21b83e90c26185464c40a58752029471743a9808e01147d68e22814b029471c8de5028e01a433286fb0d2a0ea4721806b1c463ecc7a48db680d7042c0354f49828e029471c849f051e326c64b8671822605246ec826d0b9707fc0c581c70996172a1d4c6670d761bc4330874b0d9617bc7a68e40814b051c02485f11c8602941d48e22814b051c2f88e43009237647d4819d1f2a375436a86d90e921d0432f86e90ce201240348003014a03d41d38f4902093d160fb83b51c850ea60fb8f9f1e8a1a5a0a3c3a9028e36dc7d98fbe8353136427d414787523efc64d8c97022612840a3814904da06a40ff8239032615b40e3472d9f2238fc2508113028e067471c8f771f2a12443968e3c87530ea402280071baa15cc6db43a98752390c7d58e231f263dbc7af8497021604f40fb8e2e9f273eac7118f931c720ea47218de50ae637547af8497021604ec0ce81a51c7e3ed62ac81c49f573e4c71c8fab1bcb127c1478de49f573ecc7d58db69f6702dc7d6cfa91ba93eae7c98e3900d2134c71b82851bb2127c330874b0d963de414d8e41063611c426781bd01313ea60d78dd89f4b112c22680269f273df41d480491f2601a27c3cf870db93e4e72186671e8b1aec36f8fa28e5b1b7426c86fb0e5a14ac2a184cf09aa11cc182457381fa3cda1d4c49d1eee0ea221cc6cb0e96198403443a99f26388c2b98e3908720a3c24e8c9b192e00a40188f6f1c6e11cc17e82cf05660ea41d7833f867e0cc41f344399c5e011c03486610cca1d2c37d86cb0d2a1ac47d680470216127409e82130872124c0eb8e3f1e8a156471b84731f7137960188faa8da30ea41f345739f26388c0238e3d0ae6011c348cf7d00d115ce33285730df607cc7da45c789223c2a15fce3b0b8e1b443488e2f02a6388c2508de5057e38e2790c4d3099e38dc2b184671c791b467e08691886a10bc7d48e430da2388c717804703ee1a42368cfa51c7a1b447908e390abe128422d84d105fa38dc2f984691c813c867908fa98be21b422e6c5cd08b13e9636884651f753e8e02484949f33182c31c46d19f32127c368845b1f653e6671c8049085e3dd400046d19c7a119c71b828d0da2127c7d446d19c721b4424e8fa28da3012471e84651c82000433386bb0dbe12547218577086610bc33386650d761bec36f869505823e941d18f991c45171e71d86d10b8d3f2617e84d09f8f06740e247098e961c2421d4fc38df61d127bbc46f1f651b467bb8fbe8ca319443684f779eee3f046f2c49f0226051c0d78dd5008a3f0c6f28e369f8700c403286610e961b2c7bc8fba9f833ddc24f84d31c6e))) (q (ReplayFast.packedGroup 6 0x3ad424f81f109a237ec23a81a51c923dfc09d46ed9d7a124c001856f1f821b5429f813b033a06940e08dfb031e064c0288f428d5b3a74001856f1f821b5475e8dad094237546fd86ad00d2197c3318e09084a171c75a82ff07421bb426881f31c9211c410981dd1d7d1ab625082d30d261bb42688eb51c92116c23883a11d7e07cc0ee811f0d5a084a7e0cdad008e011473f8dd51bf53e067b982ef1f513dfe6d6802f0d2a3da403482d31bb30bbc756803f1efd1a4e6d68f8105b200fc75640039d721b5475e8dad0d2639fc2508dd51bf6011405d8fc10002198432f8f191c1214ec2e38eb500b637640ce80a300063f2c75f8f791d5a0bf44454fcb8ada11c47b1c5f3099d1a4e36a8ebd1b5a011c2498fcb1bf602ec0d2813b0d261a547b18f690146000c0314fcb81fa014479b4743833a1d0a7e1c0550d1d3f0617a8dac9f5736b4014802f025639227d4c4731d593e76249804701763e6e0d280671d9e04ea36acdad0daa3e6c75d8fab1f52372401e8f9c9f533e6c75d8029001e36b47d48fb39b5a37546ec8dfb033a011403780b700ca197c29d80a29f373ecc6d646d59d7a36b47cd8dc90daa3ee47d5cfab1c923eb623a8f7385a636b417182f51d6a3ae424f8f729f5736b4169815d029e3aec73f8fab1d6a016c3474fab85c636b27bec0571ef91b566d6802b1f5a3ad47d58dfb008a02dc03286610cbe19a429d8fb91b5a02dc03780451f8239240a78e7f00b61b546ec4fc1893e36b40158475025605dc046831b1f7e3ab41918eb905fe3dca7dfc2fd05653eae6d68fbf1f563aea7dfc0551b5a055c73f8fbb835e10a27d6cdad1f4637ec7d68fb99d763ece0af8e9c9f5b36b47d5cdd51f5339fc0a98e9c9f4700ac05b8f949f3f1244024802b017a31347854f9b9b5a3e6c7cece4902b23a727c0cdad05a60b7c16c8f809f2b01147ca4f9b9d3a36b40af8ebb1f2f063c7c34f958b8e313662680649f270c8c4db470780760b5c08f87071eb53e3e21e8f389f0f11d40954f85807611b47c181db0da6194c08f4f83871a0a727c0ceb91d5a3dfe2398336899b126c2664f7d894211d47bdc62100be04b4633812a9eeb12040964f738ade13427b8c48102553dbe0c7812a9edb193436d4f658a86071a7b0c54303893d7e0c780929e7706dc7d8491f891a055c09d434d808e055c3684347868e0f3c1a6491d80723cea48bc91d123e1cce1dc8916837306e43994f2d9e5a3962367c5751ef2172437a86ce9eb307340f34f5383a6388a7a6c17108b13d267c18f0a9e8f122c2308f809e8b111c289407580ea05d27a0cf05096937ce1af8bb08dcf0c846f943619be61b9c1b04f3b871a0a62798c49d0bde133a796cf350db53c8624a83a71e413ca622e854b09693c8636d8f3507853c3e2528f249def0fec1cc4eed87fa0d0a775c45f09711d2e01a874a9dd311cc1594ee180723de2760c38d1bcd13362aa84cc9cd71004721c39907ba0d12373c6e70d9912f625e842f0975390618a807c9927324c64a83e69c7f3c6414c4e3d8646396a6f3c75b08c200e438a8f190539374e2458f0a8eb7118425b47539c021d467c38e388e970c8c6f947438e8638023a4c49b0aaa1354268862b1e011d0e36f869702751d060d88733894e017a167c49f059d19261f786488e333bc438c473189563d02395c48d1ec91ca60238f608e230b947b6470f8bee374a044c28501111c3624687288dd71244375409b808e026a385c24b0ea51c0e0898f2c8e0318047604337851a0cda37dc28d1ee514a608485288df317dc6f346f788021cc2090c1090241046e084811a823f042408f4297850a0a5a14cc285053107f610581fc827f042c09f42c1850e0b0209dc10b0275185e2fc86168c3317e430c46c78bee3baa303c5f70c0d18262fb86088c3717e430d469185da1a4233fc6c70cfd1ad638186b48c971c0c32546bb8e061c0232dc6bb0cb5199e35d86668d3b1bec34e464f8df6193a377c6fb0ddd1b7637d86dc8dcb1ccc37246998e661a6234fc7510d3d19763a8865c8d6f1d6c35b404f8eb6013a354c75b0d511bd6395874282cf1d040b346e78e821b9a334c74b0cd10c463a483108c871d24321443b8e2210ea379c70f08751b8e386843a8dc31c2c21d43c98df20f2235bc6f307911ad637b83c88d3f1bd41e443118dc20c4234ec6e30621086e35b821a8cbb1ad410d41678d3a059a32dc69f02cd013e32d804e8c971974027400d8c960032321c6430019193e327800c9c77182c23b8f7a8b8f012c2e34e39809a3e7a71bc2e31f4507c614781f09c5f04447ac4e238bfe3cea700c04d1e1d37be0ad8dee8e4b0a3439246ed89421bb22c1c5ff0b0505d608a8174828b044c0a2431985220c62097c111025d04b6088812c82530444094412b822204aa158c28d05610ade14682b689cf180427342cf851e0b3a0eac11703a90e1614983848c1f17ec3074de5849a3b82159c28d05650abe14682ae8297015c0a54671895219c26eac0531f51191614686449b9b101477b4337866e0aca15ec48b050e3dfc15e4db786f60eda6b4c0d1004d1cb6176872c993718fc2cd863c9933151425a42cb851e0e8c165469180721a4264bc4a51e71319e1368ee88e8f03f405546978d761a5a14dc3150691022601a808905351d1673584b68e5b00e43558f050d21) (q (ReplayFast.packedGroup 6 0x76c08d42cd8cca086c22d800105a61a3475d849b09a1086e70e8dad1d3a000c73f8153005a37ec02284391d76086c17c80688437000c73f84391d76123425d8eb91c3a19946d68e9d02a637ec02280010a3e34c4330865f1ed23d4429f87171bde247c09e8e49033a067c0d181f50386063c6e480ef043619541668eb505ca153425b42cd8002129402c82cd097110e625d8eb91c3a19946d68e9d000639fc0a9802d1bf610e432f853f038a067434444399b5a011421c8069016e0b4c6ec8dc88d13000c73f8dad02a637ec022813b09323ad417f86b28ccb157400044bb9c3a36b474e80031cfe054c0168dfb008a000405d80631ed21c5c25d85430ab23aec24682f7096d12ee6d682f51d3a000c73f8dad02a638740168dfb008a02ec031865f0cc212ec75d80010936382478c8e011d6a3e0c756853d88e63f2225dcdad1c3a00b40018e7f1d3a054c6fd80450176018c32f853f1f8e247a16ccf891c010afe1c3827189023d920a2c5571d71038e344811e811312040208f7a80bf120402082b6800700046d6800300be15647dc405f800206c425382bf000206c4253805f001e05146d680011a6634bc74e81591c9204ac096818d0312073411c82710a79000e00080031d76015c7c840439b5a0b4c16c8fa909a1000e00084a71bf636b4001804305a60b943588eb4808736b402280b31b92010c724802f00d1010e6d6818f007a04ac24086651d59000e00081b1094e36b46fd80450cbe382402f805b1d6a0b946e9400181c6000c75d8ebd0daa3afc0448e4908c6121c00084b7008637242a18dad00563dac3308f511ead038e00080e31cfe015c6d68045009237ec7dd8eb480033afc0218dc90daa36b438b8f69000236b436a80431b923afc7a540e39b5a3af436a80471d7e010c6e480031d76022472484630056121c25b85431ed6198432f8f510a7e14a40bb80e2859706bc0e040b38056011437440899b5a3af436a80b31cfe011c75f80431b9202246fd8f7f0cbe14fc0018ebb1116247a059cf7f0cbe382475f80031d763af402b84bb0a923ae405982cb1bf6171c75a44bb9efe3da438b8ebf1d7a000c75d84870daa12ea059c05701653dfe75f80431b921b546d68f6b0003001c0004f6b9d7e36b40218dc900561b5403442cb9ed63ab417d82ca9ed7198478c8ebf1b5a010c6e4802b00063aec2308f831c390b2e3318f350902010415a83871d7e0b2c1e04f6580820ad27a5c02b1ed516de0158487017a15242db80669d7f000c75d868d85f236b2057c0110631010e0018ebb1b5a0be46d680af008a37ec0238e7f008606bc7d840af80063aec0578e4908c63dfc75e84870daa36b403486611ed23d4438b8529096e05dc7b240e380063aec6d6891f033a070a057cf7f0daa36b40578dfb008a3d2c03440af807a04447bf868d1d6a0a3c0018ebb0daa36b40398055004e3cdc75f80690cbe14fc07180ae9d7f36b40238e7f01c63c8a057c0551b5a02bc792819d095a3afa7a5c03d1ed21c5c7a541a5834a247a7bfcdad005e00c47248ead0902063c7d546ed85f60cda346cdad00923af40018ebb090e1b543768029007e00f47568e491c3a11843468f6b096d1a3636a8dad00921a347b486d08d1b000c75d85430daa1a347abc52902ee071a75fc91f1cfd1bb66d680491d7a1b543768dfb0b8e1b7c3338ebf00d13d2e75e80031d76121c36a818f0256116c25c4ebf9b5a00b470e46ed9b5a1bb40178e49031e3d5a376c0031d7636b40248ebd090e1b547c64337807e0cda375cf971d591a4e2398fbe86030774180443980c636b20f8c46d1cb50226249802b016e3e6a001c6d5000637246d680891d723dfc17a81f108e63af47cf8eb5093e15b4268430188d6047a0f8ceb91b9236b4756834705d63e4a044cdad1f0236b40018dc900563f0436a8ebd01123ab42398301090a127c2508eb51cfe1bac7a58dfa811336b40018dc900563f0436a84390d2639242368f7f0ade36b40018dc900563f0436a8f7903e23afc33084711ea2134408e849f01121bb475a4f7f8d2639247bf8f8b1d713dfe1698dad000637240158fc10daa3af405e80670cc23c647cb8f7f1d593e5e2368e3c9f170b4c7c546939b5a000c6e4802b1f821b5475e8fad0d26121424f84a11d6a39fc3758dfb1f823d2c6d6469388ea1a4c75c856f09a21a4c75c8fad1f1736b40018dc900563f0436a8ebd05fe3ad424886ed016e37ec6ea8e7f1e973e2c29f813b111706747a546ed9d7a12446d680031b9200ac36a8e688d271a4c7568dad0006372436a834f0dd91a4e7d684750006372436a8ebd1b5a1a4c1808eb9017a222c7bfc2fd1d6a3dce2488f7e860315bc18084d08d2711d4020812d1f5a1a4c0c680031b923f0436a8ebd1b5a121424f84a11d6a39fc3758dfb1efe3ae41808645056a10047b94f7f805602f47344f738ade13542d1805101fa07ac0e681cf1db2039a7a1c31309cd223624f84d08d2711d46d680031b9200ac095800f0d2639fc7b98fb28d2711d409580411d7a124c75680031b923f0436a8dad03e2197c29f813b033a1a4c75c86ed868e02f4356c32311191a4e2b781c083e336b4015806900c60b4c16c80b71d6a3f0c6fd40039b5a000c014802f1f2e3922001c0030ade3f0436a8ebd1b5a1ab473f84930dda197c03482d30d26) (ReplayFast.packedGroup 6 0x1ac0bb805300aa02d40558cf3033a06dc0d7803b08da34a466084931822053c02386870239014e0168ca11e0630440298cc1029e032209ec1b7016103266828499009a304416f80e90e8602c205ac003187600fc146834f00d600b465080eb01da03a402a80ab004e1be40db81af037a34a4660853d1a3e05442a487ac80d70f941e980ed0132024c01f8342805b000c61d803d01da3d7a001c06b18c2000c0518cc0800730446fd8003182202f40358c61069e0f941e9807f069203ac076805107661ab46794003982200ac05e806b17d232840168d1f05ee057423180b51982011c2db800300cd02d60358c61014706bc05a402d80d631840168dd5198100b665080a319e60324119807f0446066c608814f0059032617a8c10805b3044023802b017a01ac630834f07ca0f4c03f834900ce197c29f8e09113e03a417e8d05093238e4160813b03e60e8c0ce802c8147304401580bd00d631841758f970da637543338cc1008e053c033406b982201ac0158045017201bc1a783e507a601fc1a48cdb027a34a40518429085e057c68f866f19e60a1419182eb1026032463f466f8c8a0b4c17e8f951a0910be1a783e507a601fc1a480eb01da271c1918cf30c8a0ecc169805b1ee63412214c07f0466088c0cd8ca102b2271c045898e827b01ac059c0570e81028e36b866f008a028c0ce84291a0a0b7c2e3406b998200ac0228e1d05ea02cc330865f1e3238247008d05085e14fc09e81f300d510be217848d092e347c697867105fa38f4679406b8cbe382402280eb01d23804682805901ce0ed4000806b19b538766608dfb82a6336a6ecc2eb1ce6396a6e4c41501f512de22e8157096d02d607680e900a602d262dc3f9049a1822214c05b085130866108c5b016e02e46044c5b97d602ec6194c2197de308405e8c5a9b5b03a4082467f8cfe1d5c3044cc985be3dca622c0e9199130c623784d0985b17541db489f91e2022c44f46479f8a032678c864701920a62611cc2d1862311461180491a670e343584d31844608bc0f5817a994f088c11784a1099e05ec626c59d03d51a1e343813a932b00bc0158c248ef3126c29b42f18ef20ee43ba42e985d20bc417b8cea85d330241748c009133022c44c488f80920b02244c4890971222e07580ed08aa3a3a3a3c04902b201a2394c15300d11be607580ed1f491bae6268e368877194c21d46e983ee2652372c049017a019236ac5f3194d1ae6600804117e91ac61d38f6d09290226256805b01111a9e04580f289fb13f428184588d4311e423b83968d1b180427283e68d130d94151830c8cd310342fc83ef0d3d169e1468291068516562ca85a708b116ce224843d0b6519961868305093e3c92331c3ef0ca9085e1f78655030f3c542104183830e085c0c1465584920214079464f86e60d1a326cd6d1c8a055c71345578cfa18622aac26b082a186a2a6c47b025514ee1fa86088a530fd437c44198832145a25dc64f0de510e62c28de48867097c30c43c9848e162c30343c38a46186a1dfc1cd03d50cae1eb8348864b3b8c304431d87360b361ee8348843711f415941f58b0a07aa0dcc13103f506b625482c8834f170430c41a386561b9433d417b88ea04a20bcc0591e7905161c680391e1a0a72077c4710345010e01d83011e223de2016c0510359000e231802f0cc2197c7a8853f0a52047c48f824302c61234023891f034e04f2000c0ef00060274000851f1b5a34c408d8e7f008e00b4724802f008606e402a81f500ce198432f8f510a7e086c7d88dc9028a3aec24684630a52247c09e811f02f605e40d3c1cb04c2069a0a2c001000606e410d80551f6237240218dad023639fc02380ef005a392401781f500ce198478c814505fe0bf43758eb8843700040db800283eb000400181b7037207d475c8665038907d60018055000236b405e8f3b1b91069e32e86a7034d06e675a80010006010c6d6802d1c9200bc0dc41a3893615547b14043800600046d682d3028a3ad417280431d75051602a8c968087000424d8dad05be0514021402d800236b40d1802d05a6325c75a82e505be3aec75c849b08ea155c268402d9c3a068c0fa8eb5000212940018f25074636b408d8e7f008e03bc016821b1d5a01a41c6864d0cc5086e0d181f51d6a000425280031e4a0e8c64b8dad023639fc02380ef05fa0bec75d8eb90da2198c7b48f350e2e12f444783c283eb36b470e802d0002000c0dcc11b1cfe12640d18e9d0e5206740dc801f0e8d06e60008003023639fc24c8dad008e387401680ef00d2197c70482c1074614fc71c81f3034603f407341a380a2000a077c0030002046c0778e7e8237014c0dc40ef800600046d681571d7606dc7da40bf891a1aaa050c463005e123402286610cbe3d4429f8529023e247c09e81cb0486067c0d181470d420612031c03d0255000e70e8dad1d3a000c73f8153005a37ec022821b085e10cc1668eb90176018c330865f1ea214fc09d813d033a067c0d181f5017e070c0bb80a10236392205fc55b000102866d68e1d005a000c73f8e9d02a637ec02280bb00c6198c79a865f0a761984334810b1a6205dc0c78dc900de0234323831b06460c7419280ef017e032475686b90c8a0f2416980a10826103c1df42cd843610bc70e8dad1d3a000c73f802d0cca0b347e387288237)))) (q (q (ReplayFast.packedGroup 6 0xcbe12583f509f218243aa8281065d177e2f185de932b003c792830a931f0c4c18a8174911b1afc33c888c929305bc0dd491f9df63d3411c491d84ba09644a4489f807a3e1a446c69d14811eb612d87ac90273bcc10a47ad84b2293a3a3c1d1047103ee04f80fa8e8b088c5c94703888210f42f4416d84723bec0b6845880af015c38147438afa1162394c29f06851c4620e82770a2d1c2e29a84588bbf177c22c46058c0a16142fa470782da3d0a37ccde50b0a0e72375c5331e8514a612085290e161d5c10c86d58cb209fa367c03d1edd1ae620980f88a9f13c41ab854f0a751abe1ee83428a7713c429d46ad84b209fc35f86790d391a9e521869d87f21952241c2a109051a6e14f839c8d231b1c1fc8eff0ca9050622c85d902820822343c22d033519be0cd81690389060e08c81828bb317442ec84588a5f07240f5452d8a5a14bc22c46158bf21852094c2f9025112de24684b68cb7011c394465185c61d1a323c46d0e0d176e16b8f46878709a41e1411d890e047205fc155017d0d3617c834c8b9b0b7c7cf41a5808e06922e4c10d0cb5171e086869a82cf04340b345b785121a72188c289062115ce124832e834f09940d34233849a08ca0f8c03b03e10f261f883c88a7b127c29e456385de3e9a2a6c4a11eed02d614780b4885301047b843a9808238ba1b0c26b067b1a0420a80f886770fac1a98420865f0fdc35341f58e9e07d46f241a78822069a17fc3f30ca9088e1fb822285f7083c10a42eb9b961862174c5a3073508ce1fc80f28447021c07941c18ba617320dbc32f067a0f9a0cbc03108c21c42080c10104ea02c209dc047123d04a62308f411f4d047622e8c988193003c79c40b38e8a04ea055c0ab19fe0b9c67340ab85aa0b6c67540a3807611b408e404585f60112037cf130c11011619a8644805b00f40554029800606dc014842f008a147c014819100a6003c2b1823304523c0c016404580520114217849b09be158c2378223045e04440298191002a04a428a859503d5011601481c1198a054c66f402983820f941e98199005202cc0378045051e0bf417f80b519be0564652803d068a1532037c0b3005211bc2b184a1099e07042f782eb032234c2022c029016634240cc80c907ca028c1e983db07c2319416981c100de26540228c3f1a6a02dc375406f83320b4c05183e507b60f4c1f080530596003c7c88c651a1234d46408cf7008a34ca014c2e908de158c25084cf03320b4c05181c100de014c0c8803d059600a42a6831b1bea34c417f85ef1846065c6348c5718a6312424783a70861065e02280b71f46019463a8ce70cc20e3471f406f88de158c25084cf0332028c0e0806f032e016c1d085db1e49065e16983e507b60f4c1f080c9085101be28f82e908de158c25084cf03320b4c05181c107ca0f6c11483d307c2145c0cb8c4b1956011419d83b70192324c61283a7016e01bc5d88bb70a460ea219dccab091e0b4c250828f00b60bf479280b5191e0e8c01486cf0da9065e250819700b61abc1d04197833203240e0815905a6028c1b040c9832e032404c803f06760c1224bc5f1099d10a61b081591896324c7d18c2486c331446678fa318510bae652815919bd0ba625081f300ae18820e0c46f0ac6070425084cf03320b4c05183db07c2015c0a58f910c42307460a81f3091e0ba41d183b7051e0bf405a8c0100521b3c2f98c1885d32fbc2508f25180a0e9c7c88c15091e301402584950db61bd42e485f30aea30620e0c1c1085e0b2e020805283832fc42b1846f18020704165842f00a6003c7988bfd17f203ac114822f01d2082460e80e703ee125c1d184308597088c117842f03d606440bd41c185a60b540508c04836f000c16581c1036e10a20e0cbfd03823032165c2c1023211ec0298191007a003c014804102521d04174856905960bac35c8bef17e2305460684610d220bb40a286c9074638242e38f2318090bae1b080450ae630dc6778c7b05de02dc03286670da6247418d82eb0a3115ce02282f902be31bc6148ccb0d2202dc73942eb844608bc30581ea85d30b0400787410052028c17442c1858230345fc815517f90ba617482eb19a6057c68842eb85d60d8662e815f18a10bae61083e507a60d140228361186e33bc63d806f06460a1417588130c8d0d86610815f1852332c19184611bb10ba6610802918121ae45f58c15064630342a482e906c115360c8847b0ac6329c28c442f885e2fd45fc814d17f9124e2b381c6819303b406442f78ca215ca160c2c105ed10be217815902a6321a217ccaf029e322a214ccd702ba322a0dbc15f036d0bde66b8157195d0b060af8153197907060ad815f17e906de6068159193906662b184a1186103260cb8092815711ec0cc812a8143158c237888c80d703ac076845108a6009a029c1910a99000e0018c451a2900b60dd81c08007304417a806b051a000c61d803f019202d46608c110156014c6308045017600b4650802f17d2019c7ce80a11a52347c25285590a79032666d8c111a0a0b7c0298c61017600b4650802f02b239a424884991a5202cc66040b581d603b4089805b004d02ae01680b5194101ae1a78cf300a631840168ca1000630ec0358177182202ec1758045015602d60ac8cda815711b401d8e750239014e0168ca1000630ec1a780ed01d2) (q (ReplayFast.packedGroup 6 0x7aa446c98f047112ee20285050c1d06164468184826f097c13f4135826e04d425d49ef9dc637924f6cd731ac2056c6bc49e987be0f441cc49d7817a352a356c49b0d59185e11f861692f7112c2288536926b128426746a7893a1a9c2f3486f849a088a391c24d1dc91c3e1c085cf0b220f6a006c16700191abe0a58710850301fc14040ef849a0fe407746ad893a145a342c41304d63c5c0d3426784ce1a12353c441099d0a061408232815302a459e46858a4603ec34285548d1709cc773468787ea0c9c304431d88020c7228fc68b0b1910e612086068153147c0e3851f015221bc21c823f04be09fc35386be887308fc128825f080a1414307862f0b5209fc35f867908721954518451f90de2eec2ce8dcd015208fc12f86ae88730fcc5e94161826205820fdc5a303d9060e127868703cd02a621c886f0152188c128859d03060efc58b41838b3a188c52181830d7e08f41e94183810a094433c86a30e46060a054c4390e1e21bc31180a90d5a147c0fd8b168a3f16746e68b99047e147c111491d89960c2a438c53518b121be0548bbc88730ce421c47e9847e096c3d6c67f044518462098ed48873184421c81c68d4f19e4391823f04461a8c12886a7144e16a404281828e8b09d420e8ef108b2029c29a81ba887302a435686110e1e18fc13a8641049e21c46d68ee7087216a420185d303da014c3074439842a1afc33c823f02d2093c21c8bd31b9a14441f981e301e601fc0cd4723880a100c35341838c1e07b427481828e1f18440e246af84fe1afc33c886e8d5b17f42fd8be28d4f08fc3a2822305fe289a327c23f0445184605486108c2f0fcc0794611977e18945de443984462e5a054c3390872090430880a9146118463568691162517561e683dd069510e621c80a904be275a28fc2590cfd10e63918bbe8343045c52740a98152184430185d50c7902a62ea80a9024b180c31e40ef8c123bfc11940a98baa180c0eb80ef034210e419c825904ea17f40e78169049e0904301891d16261f9c3f48af501d20fe4054835d1dce147c29a853303a21c3c731845915f613a4092819b0122023c5c94439834217f40fd824104fe1afc21c810486570f2c19544398e9e10e430181a10baa09d42fe80e90c82075c07783d703da063c0c886170a6a14cc35746178bfa093c13a80e91df6180c054828d0c9e25ea2eac1bd034107ee6d68c668343071454781a103f609042ea825f04fe1afc33c89f504be090413f86bd0d0203ec35f867901b224d22eaca91196a1afc33c86a683f7150c54782410baa2a4412f81fa8bab068412d824f039a290207dc41501f506860d089ec8b93132c2fa41a183420412241c0d71ad106863d68543048206840fdc27f07f2093c0bb86bf0baa19e43a7823304463794304807108ca17220d0ccb50d821a6435f874f0d7a1d6454781a1087207b408c848301b62c1c0d389e902622de44f4820f03f5120e58b8b7f13de083c09881fb80c205820d0ccb50d7e1d3c35e8759049e1eb454782410c0617dc0eb80ef162a132c21c81eb0bea07242dc8617028e068458386a9090607ea58ac6030c7529061208a4104fd2a3e39181c487af04941eb4a4183ea1afa49ac69d126927d634e89f493db1eb44ebc24104fe1afc33c869d1461265613c895f9da203e2391c6291775172626e85c90e4613ea2eac6bf0d7a17dc0fa81c9028d073e07581cf1dcd06e61fc824d037203c2054c0e904ee17f477381cf02d21c4432085ed0ba61754053c0a9014d174e09181ec83733bfc6f240ef958a2efc07785d3067206e4082488d8d4a19ea0dcc62903721eb4120888d04fd06e6314855b037221c64f6820f162906e638885b90f5a090413f86bf0d7a1aa41278a8f03ea07244f681b9162921be1118b888eaf16b40f545d38672174c07781bd148209043568b148cff3bcc13f460588520e722e9c0ef0c522efa077c0ef0389120e583820f13ad029e053802687b707442c142f785ee3b82077cbbf01de2b121e9c25904fd0ce606c8104838321bc438845881df071c07783d30c82093c24181c10a1e140427482410bfa19fc26185d318b20f6c633891d04fe1afc3a786048383143c28082750bfa03a420e87111df617c40e0828d1de20ce41864483890609043ab81690dd617f433f84c30ba631641ed8c67123a09fc35f874f087217d233fc83b04ea17f44af8c590bda093c13a85fd0cfe0704117811103d1257e1ed86ae8eaf05a4375824f04ea17f407487111df620ec0e047018c121b5636a875687a703bc1e98641020a1c442f6819103d917560a581ba87a70f4c092864107af16840f643d381de093c32083d707c208bc1e983db07ca1c0462c85d70bda25ec0f4811103810f5e2fe827502d2093c1208c671dce3bec4bd81cf17d2247413f86bd0d7e1a043a7895f07ae070462c840901f10f5e0b4844709ce0f741e783d718b20dc42f885d50bda0c344ca839b056d2fa638885f10ba617540e084e7062e0dc44ca8b9381ae009a4bdc24110e21fa441087ab0a763b8c17d495f92f614ec4af4a4f839e009a241c1250992168424146af907619fa077c5330a6a09d42fe86410c3a093c41d86af01de132433f83e1045e160c73b81e88d5f36b433f85a10be919fe1278ee71df6074422c45e388020a7c35783968497092c1fc867f0d39) (ReplayFast.packedGroup 6 0xb940228c0f05c6340a172c04505f20b8460342dd85ba302c1728d00884b084c322408d811a0b9c16a8d00811b33a416d8cec808b0234022421387c60f441658d850691023617c8c491a2a33c41ec828f02220f4430083e3046e120463f8d270ea232fc60e81d701363362005c7350e723b74335800b0119011668a8c4905a6303c6018429183a191413880450966117422f84b11826306c28485a313e101160888d15180612043a88bfb07b20a3c1e8860107c608dc63f8c1f183a075c1698c49181e0bcc60580450e4210945ff815503ee084a022ce2f094a305c322831b085205dc6248c0f008a304c71f81a89a2b0bb462482ef181d312608884750e190bde2ba82f695eb00c437347518c0217fc1478d14840f17fc2fe84ab040e17aa395c2f3181512e678284b88bcf17fc2fe85e50bce0e8c0f987511af11c3630085ff051e3122376c03d031e025a2b4c56915e91a56230845d19ea159c57a465b99861cac00042959c5e1204146860107c608dc1ec83d1022231fc25282951a6e151400042959c5e129414a8d2b198e117402382f90e190a5624082950a8a15247248d1700da1bb434a8c3d1ed200ac17c865a92f717f44bd4e518652396a724ccbb196632dc0228cc29c8b156c663472b808e0be43954af58c0217ec57a4e3f8c0217ec2a1854518262bd60c88af49c7b38f460182e319d138f616a82ef180d38c665d804d1a0138be30085ff02220a342408458852f11941c58321052d389e21686369c4b09c41b1805e9c3b11f43504e1386a613c40374dfb88c20b5c7ad4df5871611a42c644b9891a12e26f4c5ef1ea90bde0ef82f6816712340594dd98a4618526e4c25d081e37826ddc6bf0f3b19e43a786491bc91e6e18983488f331e6c3ce820b0f3136160c78428913f063c44f4d7989323c226b5c05d1d2635a60f08e12824300ec0904d658cfe3b222abc25f0822155c667475f881a1d7c2194d61829a35da6a5cd6505aa359a480c3dd079e0e5a47acd4b11ea0d444804d4b86b60d545af42eb881a0baa69ac401072d23c61ac835f11e11a861fd8ed889c31a84289860109c10c9612084f3064a28c2699c59d194934c624f82c89a5f130c18145a58a1616943074bcf8cb20852328c02f0ca11bae11f8bce82e305c4375406f87da01ba694c23f1a51295612f825b04b2295266fc24901e518162d1860503f52f3e1248cde96eb251c0d38958901f203c5be83b916e9203e1dd83bd179d2036697880f07722032697c3bb077a2142694c6d901e5336e2398cda9a3f11f415b4093802e003c0494d15895a1162684c03f056534160a583b689cf05740a78e7082e705cc27349df93be26ec1dc89bc93bf0ef41dd89de99ff08fc6f04cf787ba0f3c1cd4ca584a2183a3afcca50ebd0bae175842099e710342194cef808e1caa673c40d04be378266fc24d14390dfe1bf80e68a0f141c5fc4cdb807e0ad266bc40d0841334e11f80f2999f090409b4ccb88f6146a662c931042933061778042997b11cc15a4b4f8b822d3a657ced1146132ae59b808711dd2f7e12f86d497b32f7c1dc8bd88b2b09442ca860e994f097413f4a5994b2088c4584957849e07aa4a5c1ed03d6093c095416d849e05b2498c957129624c24f6cca7195e32ac0a8815d13d932be653815f02aa27b2655cd6302ae387a653cca7195605340ac89ec995739440a78d84994f38c471281531ad51d5e3ab8b4e949f3bec5278238994b1aec2104ca19dc6085264ec40f08412a6e224843d0b591b5612086d50871252e107894a8eaf0ee45a4457783d615dc4c78756936b08f412088a89357097c12e897c88df03a44d5434d88de135a09dc13b1d9e0d324d5c57f0471267e54d89ab133e082c4da457f840215fa64cc011001e02b23a1cef10e860f9a647c30906e515fe060857f03a9322e2018396990f168c0f54c8182a2367a07dc26901f5173e2e78381076d31fe2548e5e8a771d3c29d4c7b84a608e263ac66d07ba3192637cc190d0530de61b8ee498cb10041a58c65069131a623d851298cb0a7c1b94c29849a30a2362c25f0d89314e629861a803f007c009809498c308fc13f47ad847e1eb262ec59b1b9931166228de498af03c477f83c898a709343ae876104f7306413d4c5184b2097c58b4c4b8aee179a624c49f08b131162c28ed89833093460c4c3f86fe0df40ea41d383a6163c7114c3b96f20f746f5459f8b3e163c3854c3783c23792078c24507e603340784c2990de3bfc29d426384c61ae2612c43d0b5d308e0f08e02983b01047ba4c198cf21d3c77281df1bc92bae12089ef93de09e254dcc19153608445754c19841a083c5554c1585260a341cb4c11807a079a602cdbb1b0602dc6f44181847a0602385c5330e153006253853697fb105413580f897f309442d484030c1d2fd61358dc897e30ab47934bef88020d2c1ee839e97d7112426749498896128c4a4802697d30b0c1854b9984b209e25cbc58503d92e4e23a847103d917a622784470bd12dfe1bd8b79853e3c9a58ac4770a29049e09381ec8d8b1b1430d4b138836145a57dc1e7131e04aa57ac47b0a292a460e685a10b220502547c6011f5d290e22385148e8f17fc3a34a41807a07b21c1c38307cd28c611e827e9043207c4108026944f19f40d34063931e018c0f349f58d0203e24c7c1e708fe))) (q (ReplayFast.packedGroup 6 0x31a201ec03d028a0a66258811a83e7051425882b9008a025a01ec1450962012c0d5804b028a12c415c8045007a0c8404b403d8096051425882b9008a348401e8c3d0646025e1838b5a807b05142588045007a063c2a18491012e20920d5c6010bfe044423a81ab08b2205419083230ada18042fd85130ad106ae23a80450c0217fc2fd84a10356144c0d78cc31c021b5c78c86cf187a00d4191829916b6396c261838708d216b469641af8642151c5c541ab88ea011430085ff0222150c05f83210646157c2b4404b828a12c430085fb009633c423a81ab0d5633d20d5c04b19e2051467686010bfa06ac2a185470ef233e20d5c04b19e211d40a28ced0962011430085ff022207cc05fcb8b16b6205426084588097051467684b1008a122c05f8c5500961b7438b811b1e5233d208dc6010bf606aa05fc48b095e00e40a282b9008a17f460183070092055c6e98cb30dba046c0d7871719f2298c5b785230d2a12d2025c04b1ba500e60a28039096218042fd80bf19ea06ae23d81910a3502fe0a2803919da12c402285fb017e270c4db84f9064e262c0c78c2e817f126402289b908ea051401c8ced0c0217fc08880bf0356151c67c849b12f611620f9c3270d9e30ba05fc6010bfe02fa0d5c0bf0f5e0b944f840bf899613043d884588073051425880450c0217fc08881ab007211d405f832103e626da05fc03908ea06ac05f81450962011408884b313d217fc2fd85ad0b6a17bc0eb8d1d071a1cf2259c6010bfe0f442fd83df073e346c2f3839103e627943d384f108b213044f04039835602fc01c8145096201141e885fb07be12cc23f839f0ade122c2de8d1b072227944e484f11bcd16f63738f050f5115be6898d2506420e444e444b38356119c05f8039028a12c414380450c0217fc2fd85fd022212cc2b78d130642273c3d187a113a2396c4e584eb08b21b242a384850a7e348c76e8ed7094632fc69385bd1c7115be25981ab028a12c42b783210a96272a2b7c1ab08ce051402286cf186a176c78c87151bf512ce05f80450a8612cc39a41ab817e051425880450c0217ec0d58d1708f6144c2a1855f1a2612ce2458ec0835702fc0a282b9008a18042ff811113d215bc23f84b3071a26ec3d381aa8adf02fc4f48145057201142b784af06060e344dd456f817e27a40a284b1057201144c7879f072226ec3d383030ade18042ff85fb022200b423d8c3908b21304289498f8646271a3d4c48b0a961d6a3cfcd2d005a310a3a9c4750da318042fd86ab8abe144a0f9c7a303e5179e1c589ba8bb700d4728456f88ea15a63678c3c8933051415c830283e7116426189cc817f31c40a282b9008a08942fd8231022227a405f847f08ea263c6418303180102fe15c86010bfe0f641ef80bf076e32141d387a9137a27ac0d5cd2f08b102fe05f81ab0932052c63640bf93d2052c63681f31af231f436e8717017d07ce30085ff093a11642f387a70bde0e2c64141ab8bfe17f41d1814b18da013478587530dba07cc38b85eb017e127463e4145808a15a45b9848b035612cc0a286ab0e5a1c4c704856f0bda32122b7c48b1c4d05160d5847f022201140a2856918e60ae41848c0300921b4432f8e090f3e38dc67e41ab8ad2051415c81ab19f615bc1c78c728adf0f7c1e88397008a15ba0d5cb730ad2065c0d5838b183506ae5b98569008a122c0d585da96e7051467885690e6b0ae402289e918fa0e342b7c309137515a60a280450ad233c4607804918fa0e343588cd91a4e054c0a58cbe896711fc2594569808a15bc6018157196615742b48cf919ea04743898e091c6e052c67e456f8ade122c0a282b906122ffc2b481570ac232c45b98ce30252150c2a2873519c12dce02283e307a211fc36789e918e20d2c71f8c2a8adf051415c8309008a0f8c1e8815f02aa300c5fd856f0ad22dcc23f86cf13d22fcc1a58bed1c7f0e341948b5c96e7300c15c830907a20f7c1cb8c1b07162dcc71ec14b0be9389e1d38e588e7b0e9c39e86b080130e9c00486b08abb157439a4d15831e02623cfce090c0217fc3cf84590956380465942d985b23b82600c9c31376162c4cc4bcd8bf617f45b8c42d0c7926b665f85b9045608c466c820902a607dc4d6482598c633d402584611e911cd630085fd180115be2b48c128ac333740af8c12828b05142b7856080db054c03645618bf617f471344b38bfe17ec4f485ac828b12cc2b785690ac2051423a80450c0217fc08884c308b20054095818f0e6a0ae41ec83df104a17c41db8863074e33f40008329188d1cd62f8856f009217ec1b88815108e107c2788f21000119ae5b7852316d105162b48145182515862b784b306dd051623a82b907b20f441ef8c0308ce15ac0a28c1b0ac2133c24e8397076e307c1c583a7179915862b085f1183d158660d8c0308ea0ae402286010bfe0f641e883df022216e41cb83b707160e9c5b8885105cb130c22c4145980611d402285ff0bf62fcc4f485ad0bde307c1d38144808b0b4c02282e50c8a38f2259c4b107c60f442b4889f06950b9602282d305ca09c471e44b187c60f441a2802d0685117e2598c0705ea3402172c2e505a612c426a889f08bd12ce17182db1815117e1f183d108be10a41a28561069512c602284b1183a38f2258c3d107be0ba222fc3e307a214242b7834885cb) (q (ReplayFast.packedGroup 6 0xe446f2406d851a0a4c77b406785220a342d3834509d2019603f80ee80970e2c1c681b8808b0a3c14682f505c63a8a01ec39904360e6a01ac33508ee0abc1ca83930aca182c270842306d500c601d829c800b00c40258005070e00f2002c04b006a00c47178045000a344c624849d09420192002c04b006a00c47178045000a346425284a7094601966808e310d623472002c035009631e40188c1d03ae10a40bb80451b0a0b2c61a8d17006611742a2811d0e2a1c5c2e586731ed206a40678087000a0194605404b885a00c42fd85fd009609c402f83650c79012e0188c1d0096168c21685fb0bfa15c431b404b80623074112823103d500f6109805e807315d424a87370b1900d601c803500621204146860107c608dc1ec83d102220b2c6838c1319ba31243a88c7f1a42196c0af8294807300d41a780311c5e0ae42128d850596304c61e8cdd007234ac664856102a634842508cc28073126c1854035806a0d3c0188e2f0902011430085ff02223614109803909362fb460b83270a8e02fa01cc03100720d3c1858424807300c41a7821300be361401a8c1d09020a3430083e3046e0f641e881110ea231fc5fd8bed181e2ffc627832702aa273201ac34f006238bc240828d008a18041f1823707b20f4408880350a8610946c2821309820c2c3a88c7f00720c9c05e88fc807330e46138c4719de30aa01ac34f006230740eb8e2f084a00e42a3803d0616129401a403d893612742508d3719c2026c663403980620d3c21280391c5e120414685fb0bfa044401e84c30c7100f630083e3046e0f641e8830b0ea231fc4d68d2680730d3c0188c1d09020a3430083e3046e0f641e885fb0bfa04442578039061631fc109805f189e18e201cc425006100d62a585471a4500c601a8031189200e41a7830d1e5500c601e80351892012c01c804500da33c465f803108ce0c840238e5b0da6199c04b806702a6336204bc0351892012c01c834f096202ec05e8c5f0dda30e2036c03d009600e41a784b1008a18042fe854b08ba01b46598157096e025c389819d0a7e02cc1938c2f0d9e1bb421e8c55034a150467c40b3806a312401c834f09620114059406d807200f42a5804b008a2bd478c8715096e01b40af8cb080db0114025803d0072152c57a8f190e2a12dc190834f0962272c3ad84871c8900f601a8c49051e012c01c834f0962011430085ff022200f40d58cf51a4200c41918c3d00da34ac252845908fe34b408d8cc3091a055c02386ed18c602ec0338f690e2e3baa08dc1ab006a01b40a28d2a80db06ac67a803518923484025803902221524243806d19861d4423f81291a5901b60d58039007a33d41918c3d006a3124690804b00620d3c258804502ae3e743768c62807b00d46248039069e0c3401a8c49009600e41a784b1008a26dc08d8d2102ae3cac661403580720d3c2588035007a046c683403d806a33a40368d0300720d3c02583070962011430085fd06422bd44db8f1902ae1c5465b803d023a342a036c04b006a33a40188039069e12c402286010bfe044423a81af1a0e119c1908e5b0d9a1c7c036817703e6342c24d8459060a201a0f9c547035101b601a8ce9007206bc6838321009600c402284671cb61b2429f84750c0217fc0888f87002a116424e84a11a1e32dc0368cd0835f00e41a784b10ea5012e02580351892301a025c035180e00e41a784b10096046c60941ab80720d3c14c404b80960a3c01c80450c0217fc0888c0f182e300c252845908fe306c0d58f290e2a3c6414b41ab981e12345fd814580b61d02059c30d136d012e01c8045181e300c243804b17da1d2c78c80b2809700e460180450d9e11fc60d804b052d02ce38a8f28807300e42b88bcc812f055c02380b280973c6438a811c807312c401c811b1a2d00e601c8ced006a34046248d1308c201140258d19028a0472025ccd5006a34046248d13007233b423080450c0217f425280970096150c29c818f036230d465d84b90bb5012e01a8d011892344c66a80970096346c6768045097a1c5478c8ee118f1051638a8f190bb606ba025c0351a023124689828f19da18042ff811108fe1d4422c8c79090a32ec66a81550e5900e667680351a0231246898461096201142fd8111009630d40a28d170652176c78c87150072346c23f81ab0ea2273c4c68cbb09e612dc60540398b0a335404b8038828b18042fd8cca809712c404c40399a3633b41e885fb07be0e5c1c589c9132213e44f24035828a00e401a804b0356344a0d7c18f186906ae66a809782be302a025c145096211d43688475006a012c0a282b9008a18042ff81111a2e025c22c849d0942347471881ab113e30d20d5c4670bb61b247048494812f00d40a28d17009611d425886cf186a0ca440a40358c0217f401a80970936156429b4097806a012c0f983210646156c0a284b10bfa0b9461e8f010d9d00f60d884a70a8100d60a284b1007a00d408d8d2a806b012c1908035057205142588045012e150c02286010bfe044423a80be806b00f40a2804b096206ac691847505ca34ac23380450d9e310401a85db0da6199c3728c168357012c01e814509620b94695832105720114257854b06062d7a01ec145009612c40d5803d035e0b94690854917160514258804b007a06bc17283231a2a30f2172c6010bf6) (ReplayFast.packedGroup 6 0xa3417a8005046208940f483e307a20f7c180853d01420e5c1a1830702b2053c7958cb0860f17ec4df89c3180226dc2788d2c86030f7c1ec83b7000a08c411281e9060205644cc89bd03ba34e41d38d0c86030f7c1ec83b70602339466880490d610c060028231044a07a41c3830119c60e3c63843018bf6056460089df1a720b74686428d800a08c411281e907c60f641e885fb07be32a465682f5051a0edc6498049074e1ac455c858b16f90a361a7800507c60f441ef853d01420e5c648828d0686328c1908b5c85e300142fd85fd05e20b7c02e42f18ada0bc4239853d09a2128418089b902b2053c65843018bf617f416f845e85e30bc42fd85fd02b20b7c66a42f18ada13542f98005046208940f485fb0bfa0bc416f8d1b198233b2178c3df07a20e5c2fd8ce3180233341778bfe85cb00141728c8d1952077c63542e59cce07740f08c70852f001465681db190904260028c9f19b208ac1188c0f02b2042465f82e5052e19c4693820903ee26a2172ccd9000a327c6078159137104260898005193e303c0178cd902b20424112823105ca19c43a88d2708b60bc417782f519e2344c23e84790aba07a469285f51a42348c0ee83010aea1f5424784d908750bc666c8005193e089411882f119e211f40f48d250bea077455e42f1800a327c0ac8f8518f90b960028c9f181e00bc66c81590bf6340c024829700d2198432f8f191ea238241808d2505ca33c42368fb7023e0e1c0eb851d0bda125469342e5802a044c0028c9f19b218042ff82250bf608c423e81e718fa11642da81db09560e1c39e8d26852f17ec2fe829705bf15c45b842dd80920b8c79042d78a421c2215cc2f90e550a761d38b64852f0b746898c0f05be340a147c66b14c504862ba846b1bea2b4c39f84c50ca62b442798120823b097411f83ef01f719fc07940ef996a3b4407d406d86be3782012c22d0442079a00ec5f109a9005600e8105002a211c08e87f5020620ec1f7806d01b60a3c14b825f01de0094382865918c10a6612f8c60852f20ec43683b910c101b606d8103107601b407742958a0e18fa149c40d07850a461af82691bb1012e206804a81df03bc42d428f881a102c436428d800a32441c58ca884270974630412987de084a046c53b0d7d01b6094808d00da0ee4418406d80da20d210dc23b07d63722109c23f1b9106be47a835311e106ae12c8de2834b096c13f41a38cf2198a094c015108d0476146829308060e6208dc21104290096210880d051e0a341a780250235012e1aa84208047168c1ce401d804618cc00e40238896007401184430c62133a00ec01d0096211a011c28d051e008c2168302817f105c1db402390160076146828f0046019c169844b08861344146828f004600742b5806785c60be41778ea480470074011856b051e0a3403380ab85aa0b846c8408d8b360a341498c8a80db106c0d2402385a60074011837280cf3634022c2ed1b2d00962658302802b019c00a8023851e0a34011811d085a02aa011c28f051a10b4046401d803a0a3c1468024802b0054033828f051a008c012c0251b1a0b6c6c7402585ce0b546ca4023802a019c00ec2ef0089005605f87ab00da00540128023003a2084033828f051a1df40948095010e018469f8d3d05ae15ac6a1406d817e01b40d58854817f01b41a7828d017e068c37f86790e9e08cc6f28c5b00fe16142748bef0f4e0d3c03680bf03461bfc33c823300fe1d3c62d84e9051a37942c28bef0eea1c1432c806700c2005403386790eea1a743db874f1bca1c8c221828f051a0a543e6812d03c2352a0d1c06707f210841dd8409081a06ac42d8851034a218205fc06705a60db204dc1a310dd025e086810f0cb901b603383bd1075019e04b883b009710ac04d804b002a008c4058067012a01b405f88170eea06bc0438369186630d42138ef0835f1dd4614885683570a341498f26834b0a3c1498c2c80db025c036883a812f02fc1fc81ab035e069404d828d0dfe19e43a780970466379462d807f0b0a13a45f78830835f026c0d786ff0cf21d3c119832918b506be05f83f903571084207840b0355069605f83f9035e209c2108409034906be04d828d0dfe025c0d741a5851e0a4c210840b081a2074616882c8137210405f81a507f20a34148821301361bfc14c883a8347021c0d14213852e086c1488841017e069412683f910aa205c10984210dfe19e41118774852f086c1488841017e069440583f905260a5c6f287550d762de442a82998426108214bc21b0b0a20c42008c14852b093c0fa87a7039a1fe417d87e084370a4442080bf07f2086c10984210dfe19e43a78723071e3792148c0bf07f217dc148828d0796102410d84210dfa1bfc33c874f0e4608cc6f28c5b00fe13a41a5829507121adc18f8814852b0a441468409017e0fe41e5821b08421bfc3a78c5b09d219e4119807f0696026c40b80870ee9086e05f81a51075084e14782930816103441a8c2d109906be04d881683571e2c06d8834834b10b41468ced19d60472033c36300cd02fe05f880a828b097c13e406787fa019a094c4510896110c22a877d1852070208ec42708563bc208dc11d0236218a08ec3b910ae046e1af82f081df0ee443340bf869e0a3414783048167093433c874f0d0e08ca04dc74f0df1025e33c874f0e46))))) (q (q (q (ReplayFast.packedGroup 6 0x118e2558948828309b40a04461848a30da0cbc26d032d117e2fd8c7a88bb09d411c4129847e0974207812904fe02e4769445187de109611f8ce6819b08fc0668d6484fb09f42fd845104a610946d68efa88b708fc6b24425884a09cc0e2862f1079116611d806c88ab103410b4451838e09f441b86250fe2212412f83ef08970a0c3da442584fa0412211c24504450e261c487c5041e1f0a204c25f04b61f0213ec6311079067e12e87ac82670fb4183411187961f12038c24d008f083c13e400d84821d3c33c8c37026601c4083811101fa358c6e88047016e067c3b1800c879704c40fd87d10fae10241e584250df90f2e20483cb0b0a112c21143cb88120fbc11f83cb01e6109433b43cb881208fc22583cb18b5112e3a684258d020364763878288130fbc11f87c304b21b5413f83070b0a1afc36186790e9e1aec11983cb87961f3c1f7840b077610843e386870d361f221e5c3ef188a100406d87c90f060c9c64e4131888a115c2da823f07a204c442e87d701e219e435f83b910d20f2c13e820b01c21fb2098c7cb18ae1e9410881330262204c76441318422315c3b385f7047e041c08880cb018e102471981d9042a1af435f86790e9e08cc62d842501b21dcc3ee8663010209640a384dd026110963c6825d0849102610881e11942108a099c1130222387c6118e52826304c4099800c87a307ec43987d118ae214a1e5c25d04b21e4c07287ec843b161435041fb83f60f4410e810310860f2c070840887970fe422284570b5e1b5435083ca87a30874070810308120444421826f87f22e5c36a41fb820608741ca80e1022207ec20486350c560f44127826f10ba1ee43bf83f387e60a0a137c111087209ba10ec21d1079110e12783d0887709741c8c41312be084a0f7c117022207ba10ec62b043a0e54421843b02060e4431a826f87f221dc192826f07a110ee10e8843072a044421ccb9707f22f7a137c24f0f75087622684570bca10e443d825f10ca104410e841104be08fc08189950f21087643c8113022e082410e826f07a21e443e98c6f01f110e643d887910ca1fac2e08556884b103c4ca442387da10e2204c25d04b21e121f8c3ed0da9068e0d186be87b30d9439443d1822e04440f343cb90f21f4c2c58858877b382c1c58e04872f082c10a43958c62210c3e581030f0e1fc412e82470c5609fc35e868117fa21221c8c25d04be1e521c4c20d04221f621b5c59b1db10da62988516868b23cc19bc35b06b2243201cc46500710cd60558d8c8653005c00780948047008c32281fa864717dc1f8869e8643097411f8eca863f17842ee8034830b02140c28662860f090438043018e9e3112178c74f1dde181a172c8130ca90af626f84a500690ae66f883330b690a761208ca6852f08c42fd8225000a079c2da416d882e36da00ac01502d90a3600a8594834300540d04207802a293a0f8c0150905065e00a8a9082fb0054385415f802a167a053c015014d056e00a891e82ab00542ef4141802a0502090c0150a59042600a85d88147005427e4043802a3cca01dc0150b2500d600a8458804f005401340319e72111c18c400b8016163200ec03b0062042401a801d095e028c71e811307b20f7c23e85ed0ea20edc021800519a2056c64a404380860a74672404382b6010c5b240a382122daa01dc0351e5600c408480350226007425780050c020f8c1ec83d107be00ec649848b0146075c09084ab0df60b92090c3df07c600141ec83d11926010c2ff85fb076e2dec2fa847d0b6a0e1c79683c0814700d401d83df07c600141ec83d11926010c08482250462028c2dc83b703ce2ae2051c015006a00ec1ef83e3000a0f641e88c930086007408481130c0217fc65684ab08b2116c15e4043800a0e8c1d38207195900ee0848005044a08c40f38999002a00742318035021217fc3008113006200ec23e84590956010c05183a70579028e66881db18ed010e14b8ce480770b940028231044a07a408489988063042401a801d024205542318031199a33a40ad8f5b0e2a3d446f78c72806300c4668803b02ba2ffa01dc19717fd00c623185ff0bfa056c021817d032e34340af803b08c617fc2fd8f191ea200c40f880a3023e0e1c0eb85b508ee341c37384f509f234042b88b8082fb118c2ff83d90bf60f7c6038c1b0c8e3d6c0eb87151e323d4401881f101460e1c2da851d08ee17b460983b7183e13e41d38b7c82bf1c542448d0f0bda1cc20aac00507c60f641e883df191a32446498bf702be065a090cf2b0069042600e803505f20b847958c06806b00740028235046e0894118810902420ae4146815505f22fdc60d82ed180611f401a833703ce2fcc6098bed0336076c0be8988851b0be45ff4155800a08c4112858503d20be45fb81dd05c20bc43388c068243007400285fd021227142fd89c3044a08ac1e8823107be079c4cc82e50b0a048410489a704ca26c41058aea821300140aa810919190556002815b02aa32220ccc5ff07a217ec1ef85af0a3a11f41cc41218bda147474883988213056c0a88cb0803b04242b68005044a0f442fd823107be0a345ff8bf709aa00742f98c1f03d2306c0ee82f1094206642688c1308e60e5c601838b02422b52178cc1f000a2fdc5ff822b04622fec104814d0dd10a36084856d09aa00742f982f1069e) (q (ReplayFast.packedGroup 6 0x88c1dec6231089088e11186bf0e9e19e46f28723071e20ba111c6bd03f60b641f7828b0512036c31182230bee1adc1ccc40b1065088e36186bb0d7e19e416c83ef100a21ac11f8cd308160eec03f842110220d3c61d882904461e0204dc2d907de0d5404d439588fa0aba0fdc1fb02090a663f982d905160a2433486bf05310e361c083da8717143430743899e9e0d2218fc4110d89042e14f810a85ef1fec1dc87f685b307ec41c428586d219020fdc1fb0fe5026e142828901350b5e1898034843b1d3c10e8de48593009c1568398857f16a46e642bd803a0f9a0fdc103107e0af40fd86bc857b084c3c441fb8f120a2c144862b109607ec2fc86b707f218c4422428785923cf421e800f0565045615882af001e3e3a032c29f022a16142f1890109d201946f5428180fe30ea106c5850c1213a42f141fb882a212a0fbc4f118b507c62cb8034837f01240bdcf15084504fe126806e822b10046f287550502390a085c4cb06ca0c32026cadb17a6162c5f0404b84b63782024c3eb009500e611e8ce6805f30742d1827080130bdc14385f303f6130c24e84a1093612140048039005e394c750804d074e125436b86db0dea01240858e32809301343588387071a09c4741402f801217cc0fd849d094200bc74081531b5d00be0fd85f3001200e417b84c30942126c2428049005e38a40ac8d7c805f0e9c01c84c3094200bc106873d070e0e341388e60805f128424281f10862398460e802f085101261d3804d029a07dc6bc86b108621b6c36f83870dea1a5c21b813f0a46392c1388eae8073128470b8e0b02a63572017c18d077d002617b81fb098612742508485005e00240248e031c323554026814f1bfe3074165827103ae38541c380388093012470681531abd012608a8d53009205646fe82bf0d61045602683a70aea07dc18f4009805e0bdc2f981fb093a128408a83bd1c1a00247024115809a04541c5817b1c32355424a8f890ac505ee02681530d62357a08acd5702a6383a017c2f70be607ec261838f005e05ec0a68153072a077c0df839d156e07b45948115041e07c20dfc5f3098612746b8889f0c8a307421482cb04e206346e68cf70cda10040f5834907aa089c35682de82f70bdc017804d071e12740bd86b1093a07ec15e82d682f701341c786b105b23a12017c2f7005e128424e8e55074e0e3c7b684a1090a223c6b9402f85ee0e3c0fd839503be17cc261849d0942126c1c4820f03e200bc08ac4c3022a06341df8c1d073a2ada08ac4bf088e10f4224817b022a06fa1c4c389073a2ca21c4c3d1071209c21e8c1ed15450e2667b8aa303da227c3228429059619b46e68401031a0e221e5c1cd12ad0e561c781df0e790c7e3098494801311a400442d79b16053c71a410b8216053c6c38d890aea11ac16b85c4805f35fc7158e55005e3a0217bc5f303f6130c24e84a10936127c18f8e4d1aea39b47378e0702b20bdc7108e57113e191460e827108520b2c6e684010cda33dc127838986920f540f582270a2e0b7a18fc5f303f6127424f831f029a054c6cd8d9d1ab2359c17b82bd1b190c7e24f84c303f617cc6c08e891c22053c1c78e2d057a0e745b142bd913e17cc26184bf0c8a09c4165840119ee0d242168c64822b073408a428d82d206ea13ec2271df907ee26189b8803713c400d41f189862bca0f0c35f042d047e0f0851f023d003600682bc83df003418f41c1801a1c320cbc00d05190656006874282fb00340f8415f801a118a0adc00d032d0556006817c828300340af40a7801a029a090c00d02a9045e0068466822b00340a04113801a0482084c00d0211028e00680a28223003437d403b801a00ea01ac00d0069009e0068026820f0f641ee8b78815b08ec67340218c9a008473d814f1b4d00860ae81511af5006e1fa8306801b1dc43f8801b0222041c00681bd07f2212412f844a8037041c0068275022a044c29881bb0042006c07e80ac801b0034088c27d1085005620f863c801b1fc40e3827d02b6107c31e810702ee056c20f810504e636b413e844d088a115c08b85fd002a03640888241001a09643ed415b820e09f4229844d088a115c08b81ef0c7a36b43fe81c10ef621cc05485fd04ea09040ad810507a2095406c8c29031606541c487e7103e09642008c6513de0f7477741ef84fa07bc0fd827d0c72110c1ca41fb8c5609f40fd880083df07ec3d987ff0ed61a44401400d9aca032c063827f0d7e1af41f785f702661b540ec858503be051c69484dd0019041e0e281070c5220f2083c107109104c61aa8de2820f1fc413e884304fa07ec66786c30d761afc3a786790d7a1d64120827d093210243b885f90a8605dc1fc87ad0e46379462d858508ca07bc1e581310b0e07640a384dd09f61c6c083869b101220dc1ad8cd6820f041c40f876519e6121c2478edc89331fc43b887bf09320fbc32b87b4893309f40fd88368923072c32e427d84fa1dc2246c27308bd122e1d08d048407101430741ff82460682071c20303fe08e2017c46b005e19440ee815901c5122638f8738890f097c2068c5287b310041ec42978bfe0a5a044c0050111120e074868a81570b8c055438987121e6223fc0051ef90d362a8834c86d7100c1b5436984ea0da223dc4050b4911e62388de888db1404383446781d21d1209ac10b0269) (ReplayFast.packedGroup 6 0x142c28040fb87ee03ea0fcc23f0a19077e1918682813709342fb81cb018e161c0ef85890cba07e40b2809a821f07bc1c6410d821a043c0a343778246009a191c3770645179e1fd839a808f096c02342f1849a0bc22f2c3f90505143607882110db111c6129850d08e2183a2efcea705de367a19ac06706691776186849f06091246123849088d7234c1af8afc823f11ac08f45db8a7e22ca2ecc35f1105172e2b98a148b8f15cc45145c5831200922dec16f0b3116de0e6824f189916ce116822103d516ae2b9889c8b4f2d3c57745a584be09744b2459f847a08ec44d44f9926e13e44bf459984da3c1a045c08b10fd16561c180268b270d4c1aa88b686a30d441aa88f28b1b0d5448841278b56049a27ac4f109ea24ea2c1c3550a75130604388988897021c04588aa868b112c4724337866e0d1224ac4950981145e12e85168afb13dc16c41178bfa045a15cc47d0571092612e899480e30964038418584920612242c485122515be2b98a1e8ad3096c2b4452994e614a44fd456989f204ca2b2c25b1461088e1f6822282e70c5c0b94563848a16c22b0c6eb01e5157606f80428a7724941a9890483ff14ec53d419b80fa07fc0cd455983ba35a22aac5b3099d1546185830508e639720acc05d02b2360c0a78e4e82b305646b045458d660eda2a0c43d1e8914fe1af835514dd14ee04f896c85db0be41768d8e8a5b0934296453986b62c9a296c79d0eb9148e1af8b3e8a43093c397451f84b2096c45744fd8c3a13f228dc37b00b20eda28bc25f04b2253a289c25f04b629fa280c405032d13f623681ee89ef107c276c0db0209137e57180f117b512360b4848c866f0cdc1af8b68898b131448d44cb854e0c22262c8cd18ae24aa1c1c0eb07050e2e12985990715010e021808f004d1306486835311f912fe11d804a88bb17f40b4845c897b10f415b44b98ab61c4225bcdc51b4a02dc6fc44b59b3e368c2a28da08887110c4b944b3955e2d542c58b4889630d7c1aa8b328957154c38844a78bea132c31e44a38a1e140401a40438086009a24cc59d1b9912561af83551715122626184c9006912161aa8b9088d300c41f344678d1a11b2021c0431c81118e2918b8a88af0d6c1aa8b5a88ab0e042c1442581be1092229c35f158111361aa8b8e88970d54598444586aa2e32221c58b1285109606a802685b30b6400d863117650f4e1b1829f06090b6616c801b0c5e2eca07dc23f01f50f0e78a804885b32ebc484844305b22d346f983ef047e0f0a16cc443003624241af8b3b05b20f4c22a8bb685b30d7c1298425080a144431f8ddb1a66114456c83ef05b21112212c35f07de10941f7835f172a193c16cc6790dfe0b62222c0f117a1110e5d9862300350fae12f83ef05050f4e2288a3e87a315f4061838483e7143427f80348353119409a4161848a03ca00dcbb50036058459d82410206110c13f86bd0d022edc5fe896882c318ac5d9401b975e041459d8161121206a400d81bd03e6097c5db41a98352006e59d801b04b20364582401b848204cc1f8827f09d2161435f86791762006c6b28233088a2e1a0b0c161175d0f0603f8c7482c32cec1e9890902c2112c0f9c3ed050628ba0b0c90902c2097c12d8a8d0c522a2a0b0c1770f5a05840d481f3048209fc35f8679046601fc09984e907e216141f683c1080233dc1e8834f06910f06120827f1b76359435e875902660fc4232844d15022f444278acf06b6103430d85870782149c29286ef07d511361f6824119ce0e3c5e8416182ee1eb4099824104fe1afc0d483f10b0a093c1df86790466020436086990d7a11942a183ed0bee07d413781c90232051c26e84fb0e36171c1e88b0513aa02f4107816083e70fb412081f3089906a63148bb2826b04d40d443d387a62cea226cce717290f4e1e9844b84b629da1e9c90907a609041f881331aca09fc2c284e90d7e19e4119844580fe0e3c63a8ba287a70f4c3f48b86886b16dc1f5443388661082204c4330091059e0b3840888671bfc33c886e87eb105412e801b07ea090418386d504fe13dc27686bd0eb210cc2aa848f0aea14ac21a840887b3163439d83d88887097c12e8978886f13ec09ac71f0811004e00982b48137026c09a44318136190a204c09b0dc10fae04d86f287b7026c38443d981361b8a1eac09b1db90f4e5448c2914d907ce04d835507da29b45ca881904b632d42068bdf02661af423287590c361864293852503e615d476643d199ce2eda1e1cce717b90ef637f870518322f3a1ccc07f18c90c761a7806485ef091c70942d9884210345db420d835212242c64129841a181a08ec129023901d603a82388027004c1c2429984be3b2c1e1428b99363732144c3ef1bc1088e1268ce683f70a8c332409b907e0a6442581fb01b6088c04d82d905120ee4311885e8513088c311886a84470c7404d822305b20934144840b0ff60f4c3f14289849a17dc16c83ef05160a2435b82f70cee1d346f2864907a61f7a18ec0d903f5026e1de82d907de0a2c14485f7049a0f4418e83d50136102c35b86770dfa1d3411986870841026e04d8776863b0b641cc824d0bee0b641f7828b05121adc33b86fd0e9a08cc2108de50c1201fc1a7858509d20c721eac5f705b20fbc14582891036102c35b86fd084218a4411835f0ed90f4606d81fa8447))) (q (ReplayFast.packedGroup 6 0x28e0e68599000a07a2033c4011a6a24041a1837d0145011619a806701560112166c3cd059907c62d085910bda1262093c1eb024e07c2277c67907de08cc66f88a889330554388432780b20c9a247c37b17e111ae5e2835f1225114e220843d0bd5113658d835f11b90cee210833b0bb1112e2e58b24886f164c2ed43e3877229d21edc3b90af904a60a1800b8252002c52d43d9889230920eac58103a90efe1aa8452871f0d7c5634379918a0d6c55a432785a23c3c388412982520712149c3b9167104a600581290c522d02094c00b02522d02144c3b9120d04a60058129168a23941f782888253002c5a2800b09ee0b6406c862f11ca09a41f78ae7168617040d3824d08120bac3ae852d16620eec1a7874f167204a4593428985222cfa101c5c111b5074e1f1888c8393119421b41a3880a144428040fb847e0fbc07d8307064e37820b1c1870c9d011e1af8a788017011c0058a7a8267198c4fc4047808e002c5644047808e002c487404782c615f4023825b0016068c0c085a91b9a04ca0d1c50703030ee45d441338afa102c761813282c7002c1f786571469039649388a70ad2240a023c00b121e096c005857d178e0fc46f1858506b60d541dc8b6b171a1a6c5d4400b801603942be8163008e22b431784990b6e188c1f788b30a3e22bc45e85930345011e00580e502c6231431784990b6e188c1f7823f0afa102c023804b053214ea023c57d11b224940d387610cb2011c448416381ca15f4005816303020fbc11f862f14960d7c673862314990606205862f093216dc311853f07de29540418a5514a2068c54a41638afa102c12d808302c618bc56341638afa18bc24c85b70c46058c3f48b9c82c708fc1f78ce70fd20694513846a81cb002c07281c9116a058c44d85650d7a1d6414986231199058e1f7859d04a2096c11f827f0d7a1afc0f687590cf21a8c08c829319a6188c455844b02c6241410181808393039400581c903a5092e205821683a70d7c31183ef047e339c1f789fb0a260a0a0e4c25b07de0a0c14886231471039600580e5039218bc45b41c981ca002c462859d04a2096c31788a502c6188c11f8925146217e435e852f028d068e2e082ea81cb002c072862f13ee0fbc141825f0c462a52099c23f0511039600583ef0cae18bc519400b9ec2002a067c25901070fbc11f806c8067097c1f6822307720d54067400b8016292404180d9006622dc45d83ef0a3e18a40d188bc8067020c06c857d006618a45498a5104b209041f6840b0f5a378436a813314de0eec1dc834f0b0a13a453285e3150500ce20f863d14aa0394019824107da102c3d68de10daa04cc53983bb07720d3c2c284e914d2178c54340e5952e097c11f83ef0f5a339c538835b0772142453381071509020e04188b7152627dc1f6828304b203645284083916a18a453e80830036039429489fb04960eec1dc84e914d2041c54340e584be00ca041c3ed01ca2954019828313f500ce20683ed0daa04cc66782230b0a119435e835b0eb2186c67984d90b72123c2ba852b0b921c9c3de83da8017002c2be803301062312059c5d103a5020e12d808315ba0fb46f186d502660d3c1ad83550b0a13a41dc8abb1582178c56840838c5205dc12d8acb07da378c36a8133069e0d6c1aa858509d20ee40678ad71586178c55f4033838a00cc00583ef0afa18a404181c9016609be1dc891a81670904127857d0816096c2d183bf11be225c03886bf1bc202cc1dd834f120a083603288fa83930fbc12d81a38afa1b542ab83bb0b0a16e42e083cb0b922342067c241081609fc36a813303461af2041c57d04b624ac11f80831d9633ca041c5c101b22372019c00b049e15f40bb80330c52020c5e14033849e05dc06780830065068e3ac820c8067096c5f380330f5a168c5cd83bb0d362e02067c24f02ee068c041ccb50d7e19e41f6825b081609041dc86d5026611946f183550d861af42fb845b03ea334c0e480830102051c0b284fb0e361c8418886750d6a0de4067420d88ca155c30d85bb0419068e12d81a304de1eb45d0426f87de00cc2d180230b9216e4226875e834714240d183bb07722e140838bda834700cc2d1869b07762db2019c3b9047e069435e8759034e0364587400b8346243431483ef136a096c13f86bd0d7e1d6433c874f04de22a43b488ab0daa04cc22d8cd3081a186c679822308ca00cc1c785270a4a15d4343800a84df244412d813309de0fbc36a8465136a09fc48986bf0cf21af43ac825b081a186c679876f0a4e15d432483d88347068c2d881a50d7e19e43318a028347068c314823f034a1afc33c86631465068e0d183ef0cae28e20d1c0db0036068c206825b047e0fbc0d28de10d7a1afc1aa87590cf2069c06c8b010d3a28320d1c25b047e069435e8759034e33cc1dc85b901b2068c5098a1104de168c37b8f87189d068e0d181a4826b136409a42c988020b220abc1571b9d0b5e1a38cb905560b5a286c50d1ade391c0ab8e288bdf1c442f886408bbf06c4357450d8a1a05440ae8d7c8a1b39f40a78da885db143417685de8a1b0b9c17982f51b210b866cf82e11b29080e27482028a17199402c83048a0334cc31f43f7868e0d241568315004d0e7e65780f8871b11ec20285fb0a6614d430e815500760df4711861f04060e7c11781b68647) (q (ReplayFast.packedGroup 6 0x17f40f041dd869e107c19b829f061a17bc23c834d0bc5061608d8085007212e40c24075880203a406c80d701a205141fb8c3f00e90616066834f0646019419b411b87de0b64205811b03ba061210bc5d51e4d061601c84210e0a196447281850bae0d920eec03902360b44012808504aa033413b85fd03ba078631480e901b215fc38182391eaa05bc37b817c83bb009412a803904ee10742fe80cd083e06e620080e901ae03442bf8145151e08e41ee816f02fa0ab41ce8479162a323c1a1411b810a00e416c840b019a1c440dc81c30c52154c083811a837300e438883ef019a100420e841f01fe0da40a084210dfe13bc03f869b073a33dc1b98388810b00e40668625010a0d3c19b829f02bf035c332408580720b6404282d1019a188c1f7840b01b217a4381815f08421c1432c81b882bf034406b8623080209dc20e85fd01d203f40a283dd032a046c35684cb02bd06e61b288e4810b00e438880cd0c460fbc20580d9010a23ac0c2c0250b3e147c6f0414588020f9c18a82c8810b14d4299838d0076087c1ce8e230556055201cc03901b60b6201cc0850072051445083551449051601c8085028a06141aa83eb1661061601c808503c223f4487832f0c5e16320a2c039010a121201cc039010a07842058025030a051450288a7037e28a20a2c3ef081600940dc8245028a339c1a84145848a0fbc44e84210dfe1c1431781448373280444d84090c5e281a0c2c3ef004a22ac5158a0902f705ec21040398816085c1f7808508421bfc33c83350ae600e4482408583c203341bc8085030a0d3c1ad81b9146e18bc2828107144506e60328a20830b0fbc0428025030a28141228a4519ce286a0c2c3ef08160de421086ff0e9e19e437e8085019a100418d81e10a86009431785630ac202040c285f718b6181c178846506ea1adc26d84fb06221c6a0c2c025148e281c0568a1c810b0de40f080cd04960d3c1ad808507d60614596810700ca14145aa4185869e03343178b4302ff019429c4085804a07841bc824b071e0d6c1a780cd010a18bc282810717050216066808516b2019459740858cc619ec352808507de090c066828305ca08640bf818503b6077427481b9020e2e121c7cacd07d62a9a125c24b06f30de445041458cb222a460c814486f307840668913080e0de406c83e9071e236a1f4c34f0c5e0fa403288d5064a0eec47043e991da0c9446e4379819a00941bc81070a0a0fa2203c91307de00e447243e9869e232c0328378841b10841dd834f04190d460128a17037e27f20f0c40b06a203640f043cd86be11420f0c8d516120784507438f92520c94475435188160d441c783cd08d60c9429143cd87de085c21087050cb20e5c50c438f86a20fbc205838f084211ac19288e4871f1bf438287590cb2069c1cb88ee86a30fbc012835104ca1704175823d871e231208dc3bb11ed033608d8b3901b60b6420581810236033406c8629047a0f3450880cf14750f361f7828303c20964586423d8c520fbc45188d7122a0964311823c86cb22e417fc565114d046e06d811a826708ec37f87050cf219640d28132819b0bfc0668b3885ff033424c8907019b0fa40668b45081a0bfc0788c570cf21bfc21088e50a462d0c3178b4085ff0094553411b87720b62066c0cd004a0bfc1a886790d7e046c4ee40cd84be033412f83e9004a0d941418a0286cb00944624351804a2b3217fc0f1119a0bfc5044325834e19f41cb432383d2248a184cb590d0a2bc2012c1d7004a04a216fc74f0cf20c8c33186c711b10a164a68987034e25da11ec23d064a01b448c42518d0a2ba2110c4890be9079628b827e829710d4334412786be2f02057c087010a24ca038c0ed0b7900960a18025015e18a40e3406386a2115c4814025815e0094022c625038d009605780fd01b60b64205841f01fe03642f4841d04e6052c0f2822d044200942d98afb0aee018c2148585024e1ab42548045061219042b883ef1cd6270412886790d7e1bfc038845708410946225811307e2096457b41e5837614c40e34113889623e43278b6081ff107414240af81b202bc2268251083e18f413980fd0b66156c2b68e3d037502be22685a10b22107c128863d022617cc1b2860501b60b642c2840707de09cc07480fd052e03fc38c80af004a06ec16f83a1061610e41dc83cc815f09cc07481e503c604ac54780ae887312141a2845717be24421b2c251089a181425d80db05b2107c28383bb0772144c4e98365101e2ca421c8b7686cb144c253863d0be20d944f683a11239144e0958f8708a7114c2fa4507897629040f68429038e15c42b3834680e32384468807111f112ee128844d0b460fbc2c280db05b20ee425d891912362f7c47344bb967212665d683eb14591136128841f0c75094606c8250879b102c1f784210dfe19e424c83cc84a3113430280db05b2094414443cd8b8e23fa128c25107de12ec242834504be0f3225dc251089a181406d82d90772126620583ef08421bf437f87050eb219e432c8499034e279c17d850684a311342ce82510976071a226c0db089a16a41ce842903d9141e2b78b3689332be43278ae8889b0b6420f8bd90eae0ee412f83ef122e0a0c51e43cd86aa0a0c51243358b56238a191c8dd089a085c50941e986be24420e6c43d087e0c8a055cec50a6d) (ReplayFast.packedGroup 6 0x18bc08d4117809615f420581430016041e477804b19562cdc1f7810702c1025e13485f7196a155c01986bf0b7616fc1d284870cd214943a78679049a08cc6f28c5b012e045a08dc04b1251045e0408465086903ce12683ed04d21034210861505d61bfc29385250b7619e43a782f101e637941ba80810b12052a089c42312c903a611d81a4802b012c00a40cf80960f6c5eb40758096244a038c04b04dd019e02588cd0a7612fa025c04b01ca06f4033404b8bfa107c0338275009600940e7824f02d2033c03a85fd00ce012c0128275039e01bc2be86230226045c03886ff0e0a19e432c80d1167e0bec4f840d191b22bb43278afc80eb17f4033804b004a09d40e78169049e107c03a80cf828603a43a380d080eb01d42fe80670096009413a81cf00de15f420586230226045c0678070822f05a4127827501d21d1c2fe81cf080a14440e681710a42177c08b40cf892a046c06786ff0cf2193c57f411b87de236c12c8cfe8227012c012862300ea019c2be8113077201c415f8ba88227009431185fd04ea073c037857d0dfa1c1434086591616098c66240758bfa019c025802504ea073c0b4824f083e050c074874700ea034632081f10ba6029c1eb81550bbe06ea03ac623168101c61f781d280df093c0388f5901ba0dda025c04b01a215f403a8add00de08f408981ab1539044e02580d1119201bc08e80d912810346068806f009615f411e81431bc6096406c8a9881a3050c02580750afa102c03788cb0106096406c8a9e80eb012c3118ac880df012c55340678252012e09086290afa102c0a18121083e01d411d862307de012c06c806f1786034408d817b00ce044c21086ff02ea19e43a7825902c2182457e807f045903462be83b907de102c48a88d904b20852037c121009603641f78623047615f4205841f01a20bdc0ea828900ce044c037842109d21bfc0ba867904b205841e088d281a3048406c83ef01ca15f420581e908421bfc38286790cb203c41cb88dd161e03440dc404b87de0484311857d0816012c5e1818102f508b62748c7482f7075c0bd4215822607760ba842080970fbc2be840b00960ee40ea890703030774089c113066d012e1f781210c4608ec2be840b03d2012c45d808304b2036452940758242188c10a824507de2cfc116857d0816107c121840100ea01bc0c08420848715f420582f7166108b6149857c842b04843118b4281a3019c37b80d701a2029c02141d587da0d7c0ee41818dfe13a433c82f102c20f741cc4127862607ba090c0e503aa18945e08143030208b45a083ef03aa18942888253121e049c2be840b0476107c210806d00961bfc38282590cf2196410a821102c201fc6328313135e11ec0908711071a29ea116c0cd09ee0b641f781d50c4a074c37f87050cf2196448782150422193c4e640cd89ee0b6420583ef11d6033459a418189ee060416c421f87b62d2210cc64f14dd085e52b83ef02c20a7c03f821683c3091452c41d5978e13dc16c840b1682075448783ed088a07761de842083ab2d0427b82d907722ea45e384f705b20ef420583ed0776108418e8b6a8263096c098840b048e0fb42fb825b196a01b435e86bf0d860c1c36a8de30cf216242c3845b01e6043406580c703b2020405e80b90cba059427d871b07aa10c415d81390c95074e2058ec30841026e130809a8373108c580419b9bf20e9c6f64195813e29ea0c3c58d171d057e0af8b56830b2d1c1dc8b4c82fb1a14572417b974e315c5634175848a1bfc13d870482df0d4c175406380c60b220afc3a30b4d051618d8582821f1104087414181d21232099c17701c904be06281d4823f08b40cd4037806e047a08dc3550865044e1a780650929041e1aa818681ff0d7c0c3408595920f245d44075869e021403a40fd825203c452e40e58072050a066c35502f502160328b4280eb0d64593406381da051202bc20b0491011612f89708073036c03180570072011403a8495068a18a422280e5117101d602b803905b201141f7840b00c6002c03a86290842021437f867908461954514408588160fbc21087050cb21bfc33c8903066a0bfc260856080eb070c031c0fd00c5019e2f681410e21018e02b8045004a095401c8277083a17f406680db05b2036403a83690c5211bc3818f5502de0e740be83a9054e018c20f836d08160fbc012842100ba1bfc33c874f0776044c230806680eb00e420f80db05b2102c19380d900ae01141f7802504aa026413b85fd019a03a41b8849508421bfc38286590776021403a82a7054a0c2c0be85ef02de055403e82390af633da042c679004a019c225839705be282a03ac0db02bd019e460866313fd015e06d803904ee1074066802500ea011402b834f06b603fc3148b6b053e041c28184ab061a3d54356806680af00940668039008a095404280ff097218a4005807505b2102c2008277083a17f407480d90afe015c2f4870303a608e40ca81750d5a004409789ed07de26cc099842081ff070c042c025008a095401c82770bfa033420f808503c20214168825504ee10742fe81b8810b100438880ff02820e741cd82ab06fa0552022c045007101d601c80cd004a021412a811b069e06140ee8219004a033401c8277083a17f406c86290bd2159c03a4219804a033401c8085023606140ee825504ee)))) (q (q (ReplayFast.packedGroup 6 0x97c2be8049009f3b2c0d340498286036446a40398096107c0928015028603642be83ef007201245a9805715e1012601c83ef002a0024012814301b215f4205804b083e068c25884210dfa1d640d38ae680730fbc00a8009004a050c06c857d0096107c47488ed119e068c13285c102de238a00ac04b083e04942be840b00960fbc00a823f0092096401c80150092096411f83ef001215f420580250096107c0d1804f00da2e740a28162809f00240258025083e068c00a804904b208fc1f7857d081614ec6f04049802a0fbc0048025028603642be840b0096107c59188df163a068c1af8163160500e6495806d17cd005600480250016050c139824f0096107c5ac85fb0282073c00a859d0ba607b405380d7031e014c08f83cf0a0100560048025009613dc20f829517b10026072809700720024099857d0092013c00a8033155900560248039009e10242be840b07da0054004835f079a108455286ff0e9e37942c2869b07762a8a027c039009209342be840b002a002445f88c90446384c1a783591186019446040498afa102c004804b119a2b7c559811d0106251412c80d9154100e6004803900ce013c2be840b01ca0fbc00a8009022e0efc21080490dfd019e00488c4807315f420580e507de0054004804b119a2b7c07f8038809f2b741e68ab0809319e40728009022e2a9c1e6864f158100e602588cd15c62acc32781171585005600a800907b6231c55483cd15a100560258acd0013002c0728009037a0052004c0090072012400580e50afa0ee4192804f037a019c62e8071037e0f3457e4071864a2352033c8d7079a2c32027c3250016236c1f780c7037a2c62024c04f007200241f7800b01ca15f427b81bd00ce100c2cd8c5d00920504097839a809301c40df817d009101c646786851101019e2be83b915d2019c0c2805784ca17041af82ea80130fbc005803901ca094c02b81bd001201c42018c5d1bb6166c1c584ff02123d4c11081af015901c600580e5037a15f41dc8ba704be103404189068013002c07281bd0afa0eec12980710806376c2cd838b09fe04247a985f5044207cc0048b2a80e3002c07281bd0afa0ee41f7840d11ce2d1c1af84210dfa0d8406c895480af15f407280390016013c02b8075037a097c1f7840d1d8633fa02bc3b907de1ccc06381bd17a9013e072800b043e01d406640398afa03cc1dc80390772102c07983ef0016039402781bd01f6050409780570806166c1cd40578816012c038805716962f5c12c8458809f0fbc0258b2116ae24a412c8459037a2f9201cc40b07de002c07a80e901ca06f40278c5d019e047401c404f809601c40278b4a81e715f4079840b0772046c1f780e501b203ee00581bd0096221c4ba898118ba0cec78a811281e7002c02580f5081e03942be83b9037a03cc08e891b00ea00e2079c00b0096033c03a8b4a81d3012c5ab811d1251025e0de800a80eb06f408b405780960ee45884049809625445ba8dcb0091013e12e840b009608ec22c80571639011e34288ce8073012c47788870a76086c482400b8afa03a401c80970286102c027800b008e097c03a80f307de03ec0ba842107760d3c0328a6281f7013c53e40f3809e18bc53d40758286002c02780f3037e29aa023c04f14b500e60a180e900ea025c205804f0016039408b803904be03cc02383ef03ba29f2079c04f116900e6074804f007222c203ac04f00ea22d2074c04f009629fa04bc04f07c500e604b80750286013c01c81170016103453083ef14be0d7c210813f0dfe13a433c83bb042d01d61f78074812f03a404b857c81d3013c1f7840d0286002c1af84210dfe19e407e80c7881a097c22c4097809e0ee45414075881a013c0a1800b086e108437f867903c2097c22c8218809f01d4027840d0286002c099857d018e08ec14c80e90d861aec024809701ca15f40a1800b01d21b0c35d83bb009e012420682690d7a1d6430c861b0d7e19e411d8299009603cc07d83ef19fe05841d2834f00fe19a461d830f051e142465c40fb971e118c3178b8c81e715f41dc8ba7175218bc5d540c78afa1fbc1f781bf07720a445988b39167e2d04200862f168603cc1a7817e80eb23940a1800b009e09a4206857d07de031c03a83b9120e05d41dd8421069e019447940758286002c02780c701ca15f4206823b0532041c03a83bb121e18bc08588f880eb15f4399862f00e9031e1f78269081a031c2108495121e18bc0c380fb11f9045e025841f0515041e2be892312420ee462e8914818f08ec1348ddc80eb0ee448c40678afa0ee4473404f8afa04cc02781430016019c08b825b026215f420583ed0c06075c02584c502ea0832027c1430016019c12383ed0c0617dc02584f7003604cc20580cf04b601d40d284bf00da1af435f830707e20d5433c85870b1220ac22d82330196031c0ec8081017a02e40a3816509f61c6c21883d502720aec02740cf8096041a033c0670286002c02580e50afa102c08b825b0476033c0d286bf0cf20eec0908b8507de33fc0b0834f0501048662e811a819f08ec12d857d081613dc0eb804b07de01c40d284590d7e19e40678bd90c5e137a08dc04b1791045e0258b4480cf050c00581d700960fbc2be840b022e096c03384bf08b20d545d08b9f0c5e2e72033c04b0afa102c1f780671256) (q (ReplayFast.packedGroup 6 0x1ee07281e1010207342b384770c1618e42fe81f71c7614747b385ad01aa093c1c080df03ce048c02180271116040403d41f781ca07840e685670c1618e42fe80630bc22dfc24784d5009d07860f081cd168107a659888e506ae2cfa0f0c1cd171a07840cf81d683c3073448740ad815a02c20ebc1cd019625b20e6c0cb013607344b781cd02e2026c5e581cd013605545a141cd89d2075c0e68c5b06c21d320e6c1d702e213a45a2825d0399075e0b880cb09d2075c4ac83f9060e038428b41d78196254c274825f039b0fe418341cb963e082c5aa40ef911224b44d189a5132e03bc4cd41c986f6051a0d5c1ed03e506a66fb81851a9905b607283328017075c005416783c2002a098c131001505963a4800a829706a4005403d807a002a0a3cef70015046e0d5800a82233c6c005410d9dda002a083c5e700150416088800a819b0334005410382da002a07fc6a1001503f6712800a81f73d7400540f39e3a002a072c4170015036e1fd800a81b318cc00540d78c5a002a068c6270015033e31a800a8197040c00540bf86ce002a053c3630015026e318800a812f18ac00540858856002a041c427001502061fe800a80eb10b4005406980d2002a038c00b082e17c40b24057817e002a026c2511695011e02388ee80970734005404987a6002e005805680730b3c019c00f1dd1002e03880490e3a051c19c800b0a86052c12080330072041c13c86bf0e9e19e435e86a90c5e012c067804d01e60344072864f18b6379406d84910b0e006c26e81fd0b860722026c1470672002c2a1814b048200cc01c810704f21afc3a786790c5e01d400d83250aae0c7c2df85bb01f6193c34e8c5b009a379203ac3390016150c0a58241006600e40838279012e1afc33c864f06021004041404b8c52002a019c62901fe036407e400b809200e403a810501b200cc00581e905b2029c025823f04162e6435f874f0cf21af435482590bee379462d86910e4608cc08684eb0102032c2c48587039608fc12c85f70cba07f404d85c302cd002e005862300e1002e005811b01ae041406c80fd04fe1afc33c863f00ea00cc078832505b20dac042415b80aa01e2093cc59024e0eba051c601046a08dc112815b014507ce4d089f318ae278a0d7c1a3032a05bc6c6415f837a057a04fc09f035e24ba027c15d009e07c60f88d11030a30220f8c1a3030230320f7c25d073d025e08d80750a86025c0a541e98c8205c431e41e187fa0a6a0eecf3700f20d2a0c3c1871b1e065c751418780ca061c6ca41db875e06b20e7c43d039e005c79c41d9876e17c409941d7885a05720eac2d10d9608220e9c95f03c901ee03d83e6839f10fc1558318839b10b409941c99bca316c34e81c8837f076c70d41b99a8206146e041af97ea27720d5c6a106fe179a0d4c4291dda00b478d40af84da02ba0d3c473099900f61fd803c81d30b4c074406585de0192030c06100c906961ae806483470bd4032419785c601920cac2db00c9061e16a8064830b0be4032418185e601920a2c24f028905fe0ca890e821f113c087415782ae065a0bec3ad07a10476112811c815b106c056417b82ae32920bac00f03f503be07783f482e318ac276416f85ce01920b4c3f90da905961bd854480c70dec28d80d500c5058e24e849682430b44099409f925e027c4c9411f8242047a044c041016a02220b0c3ab076206da0a8cc0502a2275c6d8415f83fe243a0a1c14302bb0bb4186806482af0ffc08d4015802a24220a8c0bb017234ea099c30b02660196593815116de2dac315806482a305444ad815584be08fc13f833d0d7905460818064815f073c037408b815e022c441414f88260974120895f04fd04461598e1d056101a613a8418809f3b7c23e811106660c4c159400980122ea42c58bc6801300240348103009d01a657084b3048201a206bc245047e035a0a5c0a7009618bc0384147807201d203dc07b0471051660881230305033e2fc85f7019d045e20a81168287133c2ee84d482833a340a08e9b0a963a620a0ce8d0282152474b41418a8e3a3209fc13f1a9e377c0a78dd6827f04fc6a481511a8d04fe0ae8156827301742738c811aed04ce09982f505e60b6c6cb408d84820232099c2e105f20b8c758413187fe11c2097c4d300b21992046c08d053904a62d3815f16a1049621e8a4281573cbc055412189ea24cc2798962823f13e44b0411d846200140f3411b8072015a08bc1f713ea1d32089c5411861042e2fd8ca517f21c62026c4d903510026004804c8213002416e41078012267a07fc009135503f60048c5081f700243f240f3801221d2074c009078903960048b1681af002455540d1801225f2067c00917c503361358415043a1a0c07c40c78bea18e2056c5e110e102a62ff86010069029e0048bb8812f315c042c0091749020e0048b8880eb0024562407180122eea036c61d02e607ba034c25d04fe1afc033c74f010a2f1a032c00916cd015e004890a809f110c4c1404b80122ef2024c009167900e600480a880670024583402585a601a200ac2031251002e5df80098016002401281bd001200942be840b02ee075c00a803904be012c1f68241009201b4019404b802a00e412f857d047e013c00a803900920f34004802502860364025841f1636068c57e83c301a1012601c823f002a) (ReplayFast.packedGroup 6 0x33e0c8818f01f500a603a8346801700a40058075013e00a6067802900b2325a014c075010200a406c84810082307409582710d9e0afc16b82cd0952002417481c500d218e206ccf2b13d900a679582cb027213a401481810346303c0b08178819f134c067853c81af0c1407b40c9814e057200dc009003502fe02c80cb01cd02f600486391f32183433740b98b4a09fa055c0ab0f5a271a055c8fd112a21f408b889681171464045811f1b8502962208bea808b0974022403382ba00cc09940a193a6315c4ed409f8d6603da049c1310aaa373203dc25f0b4a13c44c34009819e035c5a080d90011016e0fc89668013016c12e83910011016e06580090142150c4c2841104be1e3c4c1805b07f2333c2ab8177060e1b5435e87ad0b7e16ec2328759026a186a02dc9830bca24e2004c00905b1015602a8dbf032e350202ac1a3032a34fa01ec083067d003e0ca81a31b0235d40a68d668013039400480e1019e02940558081017e035c065801d007a09c4007807b007e0cc40478cbd0706012c013805500b6024c0af813e8127224c0de89b3047e079435e8681013d01ee00780a5001202ac05f80cf007a09c406c800d01c215b402583a1030601ea007c0a5001202ac05f80cf007a09c404080d9001a024c14d8425001e02e43478f391e562a6c4f681aa817302ac05f856d0265024e01f8093197a0ad47c7804a8157029400480ab019e15c401e40ab855e10f4158800f1e72002405287250095029603a80cf00123ef40ae40a1819e243a046c8eb041e236a004c56d0ae20394099815d01c20eac04680090142010424589ed019e2762004c57102660eac0ae80d901ca11f424082a5019e07b4004848b0a1a2762050c571056e033c01e408d8ae204cc1d58be902ba039434482a1084a02a4080407b93da07ca038c4b7017202f46a84065897a3c92028cdb91a8a371c09d8db48037006c028809b171a0d5c487405183d2032c5c5890d033e25aa00dc05103d22e2c47e8b8f0482032c4ae8065194e1afc33c82330172184400d817100f5014602880cb12d624340cf81e880a30d5c0f480cb00a101961ab85a5171e25745c883f9082a0c1c19085470c35014647e890d110a02344884037814a35aa018c081094a02aa010c1c7051a0712000c001032e0082000c00100ea00840d18eb28043000403a8d99032a3682001c05102350006000807502de01946d0400180620004038802101421acc04081a31d6e0cb40bc8003006d028600086b31d5500c600080710042000c0188eab0142068c75440a18ad60dba018c28701ca0414008800f1e7200c421e82af066603fa038cd2119ea11cc0e040218002364c6d384731a621a3c00782b500e2134a000c003030a364c60981811b4200046d580a108fa0e541598011001e0a1c018816c800306046d08c130006008400080c9095206b479c800f02090326040832d03b500860c08da11826000c2ba8021014302041968179006f03941d583e6804312bc3228d6d022a0e1c7958021006e356a033c067009602842af84d48143019c025855f0136044a033c07501420574019c06700661a3a033c0c9050e00741bd80e501b607c41f381cf0566003c03340c98e4a0abc158843d019204ca07bc1af030d02b649789b3029e276a052c559037d01f6214805f011e059a027cb9301c215b402786a7009e15b406580d5007a003407283b701be071c7d0863902f618341f081c50b8a13542a8814300fa089c0d981e7028a010c02f407d82f6117c0dd81e31e6e060a027c56d007a003407280d102920edc1c085ad03da135407283b7060a017c44f82cc807b00f42b6803a807b072407f847d06f604cc06d80e501be03541da804f000a0ecc020806301da00f41f382c3062e00d42cb812c809f0dec09980ff076a037c23e80db001a0394027811d0b2e018c03382a70586109401a80ed00db1a340b9406781b600f40f8801108d1013e1bd80ff01ca038401d8133091627b406f80d907b2013c1538f38809f038407280db019600ec06b80d9112611f42d7819901be1614212888b057226cc03c80770a2e05444d08169039500ee027837b001a03fc0a3847d00ce0a9c01d869302061274070842500da312a01dc0ff06f6051c23e806702660b0c05482a7009e039421280ed06660c5c01d890f00f72e345e38c291781019e1bd814701fe013c072801d09aa00f409981f10022003c0188332809f0dec0728b7f01fe051c00e84d5055a018c09984a9009d003603d80ff0019005e5d48a3507e62d02006c1e1001a1444249400d83c200342878492801b07840e685670c72124c27e8017001a024403380a502220a8c0d3813280cf078400781cd0ace129479c82a3028500360f080e50bfa019c00683810295019e0f080e5010213f42fe80cb014a0edc1c18381015a109200bc49303c207342b3863909fa2c4c12b8069002e075c0bf80f700ce1a0a00bc0e503c207342b386390bfa01ec06580d5021e048c0fd81fd002e02b409284d703fe01f405883ad18b101f62b3851509c6135c1f083dd00fa0d040e180e503c202040e685670c7217f40938edb0376153418141ff839a159c26a8f39026502b600b84a3015a010a0fec56703c201ec091842483f707840fbc0e50297040421241238ba607b428a83130295040604080ed1df1))) (q (q (ReplayFast.packedGroup 6 0x4e007819b00de015c1d38dbe800300140048075009a17c42f980670002027c05b809b0c8a11cc392805d1a1203fc011803705b200e4565800f00aa090427880570023184449e400980ea0014004801d0066025c042804b03e2057400880130ce217d2009c3dd0756004a008c15d03e202dc039802d007a0c4c0ad81b90352015c25a84a500e100260428075009a001418580590012004416c809b00310046042801100120c2c02c830d012e026c013801f01323cfc04a807701ce01940298041072617d4102820103150196118822b03a900d63cb80ee804f0214008800905b20c2c1868097004e02fc07580c3006a0adc68f8452804f021400880090616016418680970136034c01380ed00ca0f741ef8041016604842fa406586160164069802701da0b641868065006b026c08380b10b0a00d2008c00906160164186809701360044153803f05460aa4792844709520c6464c806901460a5c049404182fa0e142bc8068806b00d421d80810122021c03d8dc2806b08fc05c85a50d7e0e443a78de512c500261858059061a025c04d81cd07562fa41da806908fa02a4017808b0012113c2c782b7002200fc18c80a30111002623e80a90116006c2c280e10a2e00d403582a7007e01042da8183047e002404783c7082a1b545e5406b884a01ac036408b854607da041c9dd02aa24ba00ccf25003202b2039c0830579004e041801280130024045401580120052036c08300d9005e00b8072804300240104031801200c205dc08303b102de0d2807280c7020c031406180c201ca037c06f00e502d60a880728167020c19940b18012020c27040af8106173a052c54f00e5028e61080728127020c38c4089810637c2003c00700e5021e043807281030d5c0394071801214da02bc0b700e5014e04183e6805f020c781802e800b0134002807080a3067c03940058102025c04d8057082a097400280f8809b02245a0809b12a62d0c0398c291662024c1338b4114b6014416c8685009a2b9c0298b3880a3033459c8c57154e1c3c028403b801200ea049cb45012e2d02002c0090d021af40028137011102463d68072811b0024272853680e7024c04b890e807701d401d400d814e0234048800d068d010e013804300e6059a049c0cb110a244c0aa88e4811f03d40e94037823200da046c0a702e901f607e807c80730bf401c4081801225aa03cc0811d8901c60048bc080d30024063405780122f12026c68515ce1a4462b8b411432013455340538166014600189b2809f00240e3404d814602ba023cc1d01ad00be03c83e6803311240014005847e0012009cdf108fa0f9c1998012802b0054001844102860a8c05281330102071c00c80d11b9a02f4198808f009a014200cc0030882050c1518081038a000c05281330bfe110431c808313da1b2c05a81b1024d0056001844102860a8c2278449085230740e280530312055c76d84410102033c36782cb031a30741a483e50e8d003e6d283a71b29002e081805719b60b32002c24d16a5000e0058003014e035c00180a7001604cc0078429000a010400c8009001e12042148003000a00bc05380470942126c010800b0012000c05380cb001e12042148005005e011c60e84c3009e01a416c849d0936095c00a81511262104c07c86810d7a036c037c4b700e236cc05d8d44802b023400a8dbd1d16362c74a85cd1d3d01a6250849b01c900be6c2800e8033034c06e8042800b000c14f800f014e032c002807d1de90016165800e8007003c002800b00d2024c60e842901960064058806f009609c4065800909aa00bc001409380ea035a034c00b00ea035c03a800f0012002c60e827108520afc034809709aa012a034cc1d0852093c1388041001218e46438227045e04cc23f81650041012600481c4801f002c0078049018201d400480c50aa2002406b8473126a058c0e281c700d218e46e68093017a013c1988009038e071403486391b9a02f404785110102032c77a80210452020c08540c58182003c24480c5001207140e381b108d90316060800b00ea035c239800f098602a4244800905460124065842f038a071c2368047036a04f40c5803d018a15741c2400f8182002c03a80d708e6002426884a1001e0562060c00b009502260048b3e805b020c0db400b819200b4256800b0112002406089ec8193002c06482a1011200240538047038d0326005808900120324060c49f05fa03cc07d831309123c7a044c009038e002c05380810112036424f84a31d8a122401a80a7021a023c04880f7058a009c09884c707ca18e40c981c50182117207bc0a7025d03960e282750041036604480c900150226040800b014e024404782a105fa0cc4026802d00a31b2c4f6404d81ca2fa416280a90b29011e040803509461e6a016c00b008e029c040849f05fa11d401a83131d8a00b40884047800a002c053808102ba022414f82a10546307421482c10d9e014c1278189059a0a6c195834908ce0c3c01a84a509520b0c16382d9040e068412b8009038a06742418c6700d206cc06c809b009a03dc0238880809b014407b810108260c2435c81df009904064a385c112b103de11f827f0d7a1afc34087590d7207d414240d9838a01a40ce82d901b2054449886b90d021af402880db842604a2028c07100a10366486808d0281) (ReplayFast.packedGroup 4 0x1ae416c4009800a029c000801513b1001e000804d082a07bc51a400580022e340268051000725b4000c075001217c40008003039a035406f8005009e010c151800c800b027c359800a800701340028075010a025c00485f3000217c4003800305b234c40078061013602b2001c2d90992000a003c0b70992001c16c80038d36142c15180450106000c00881d1129500461c8805b127d001e06f84c9098602a403181cd01360384310800700f20c1401881dd091211541138020800f0a8c17e8425015e01f400180a103da2672000c01b00ea0024000800705fa016400880e10cc9004603a80090002001c02c82fd012e17cc26484c30152021404d86650742013428b8059000a0eac055802f0092013c0ac889f031a02d4051820f0422014c046827d03d62a62003c0750012000404b85f30986026c06b800701c2037c05d837b0c42017c0ac805d03da00dc01a400780ea025c00485f30002035c26484c30152026c16c80070652007c04c803f012a039c0b583cb01ae00fc79f804700ba00dc01a81590326038a003c075001217c402680050be6000400780d7095e026c009809d000e017c02e81ed006e2b2c12080a50021001e00c800700560e1c07486f10cce009400e81091d2a37540a98e78803b3a1c6ea81531cc900666df81091b89)) (q (ReplayFast.packedGroup 1 0x344288800717910026026800304261afc33c825d000a0004004800b0076005c5d480f10c2e2b2403f818304e200a2005c04d0006084c35e868104ba) (ReplayFast.packedGroup 0 0x32c0268003000a000410986bf0e9e00242748c5b178e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23820 : (runProg 6 (evenMask 217) (s23820,get4 s23820 0) p23820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h75 h76 h80 h84 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u74 := (R u80 (R u76 (R u75 Z592 75) 76) 80)
  have u68 := (R u80 (R u76 (R u75 Z596 75) 76) 80)
  have u92 := (R u80 (R u76 (R u75 Z597 75) 76) 80)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4542 u60 60) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u75 Z1402 75),Z5434,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u109 Z2360 109),(R Z5990 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7207 u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4773 u72 72) u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5566,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6218 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,Z7630,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z758 80),(R Z4872 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1856,Z5678,Z1856,Z1856⟩,⟨Z2770,Z6572,Z2770,Z2770⟩,Z3762⟩,⟨⟨(R Z1117 u24 24),Z5309,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z6830 u68 68) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4604,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1486 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6030,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z7492,Z3263,Z3263⟩⟩,⟨⟨(R Z322 u39 39),(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3527,(R Z7730 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z908,(R (R Z4898 u60 60) u72 72),Z908,Z908⟩,⟨Z1936,(R Z5706 u60 60),Z1936,Z1936⟩,⟨Z2789,Z6656,Z2789,Z2789⟩,Z3814⟩,⟨⟨Z1161,(R (R Z5349 u60 60) u84 84),Z1161,Z1161⟩,⟨(R (R Z2188 u74 74) u108 108),Z5816,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2987,(R Z6858 u68 68),Z2987,Z2987⟩,(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4640 u39 39) u60 60) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1504 29),(R Z5500 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6088,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R Z3316 u96 96) 128),Z7543,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z4828 u72 72),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1789,Z5621,Z1789,Z1789⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,Z3617⟩,⟨⟨Z980,Z5243,Z980,Z980⟩,⟨Z1969,(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R Z6723 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3854⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5379 u60 60) u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R (R Z5832 u39 39) u60 60) u103 103),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3018,Z7010,Z3018,Z3018⟩,Z4418⟩⟩,⟨⟨⟨Z160,Z4672,Z160,Z160⟩,⟨(R u29 Z1564 29),(R Z5540 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6150,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,Z7594,Z3352,Z3352⟩⟩,⟨⟨(R u76 (R u75 Z548 75) 76),(R (R Z4849 u72 72) u96 96),(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u44 Z1826 44),(R Z5650 u60 60),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),(R Z6520 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3661⟩,⟨⟨(R Z1010 u24 24),Z5281,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z2053 u39 39),Z5759,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2878,(R Z6793 u68 68),Z2878,Z2878⟩,Z3886⟩,⟨⟨Z1327,(R Z5399 u84 84),Z1327,Z1327⟩,⟨(R u109 Z2324 109),(R Z5866 u60 60),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z7102,Z3042,Z3042⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4558 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1408 u92 92),Z5442,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,(R Z5998 u68 68),Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z7219 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z263,(R (R Z4786 u72 72) u84 84),Z263,Z263⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5573,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6352,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,(R Z7702 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5683 u39 39) u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2776,Z6586,Z2776,Z2776⟩,Z3767⟩,⟨⟨(R u88 Z1122 88),(R Z5314 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2146,(R (R Z5791 u39 39) u103 103),Z2146,Z2146⟩,⟨Z2964,(R (R Z6836 u68 68) u92 92),Z2964,Z2964⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨Z35,Z4615,Z35,Z35⟩,⟨(R u93 Z1491 93),(R Z5478 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2476 80),(R Z6058 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3295 128),Z7498,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z343,(R Z4811 u72 72),Z343,Z343⟩,⟨Z1754,(R Z5601 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3572,Z7743,Z3572,Z3572⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4902 u60 60) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1943,(R Z5710 u96 96),Z1943,Z1943⟩,⟨Z2809,Z6674,Z2809,Z2809⟩,Z3821⟩,⟨⟨(R u88 Z1175 88),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2229,(R (R (R Z5820 u39 39) u60 60) u103 103),Z2229,Z2229⟩,⟨Z2991,(R Z6871 u68 68),Z2991,Z2991⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4646 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5513 u39 39) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6102 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,Z7559,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z466 14),(R Z4834 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1812 u103 103),(R (R (R Z5629 u39 39) u60 60) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2668,Z6444,Z2668,Z2668⟩,Z3632⟩,⟨⟨(R Z986 u84 84),Z5253,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1974,(R (R Z5735 u60 60) u96 96),Z1974,Z1974⟩,⟨Z2846,(R Z6735 u68 68),Z2846,Z2846⟩,Z3866⟩,⟨⟨Z1254,(R Z5383 u84 84),Z1254,Z1254⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3023 u60 60),Z7029,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4434⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4686,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1568 29),Z5550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6162,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,Z7600,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4855 u72 72) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1830,(R Z5656 u96 96),Z1830,Z1830⟩,⟨Z2734,Z6536,Z2734,Z2734⟩,Z3725⟩,⟨⟨(R u93 Z1070 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2073,(R (R Z5764 u39 39) u103 103),Z2073,Z2073⟩,⟨(R u88 Z2882 88),(R Z6798 u68 68),(R u88 Z2882 88),(R u88 Z2882 88)⟩,(R Z3989 u72 72)⟩,⟨⟨(R Z1355 u92 92),(R Z5403 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2330 45),Z5935,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,(R Z7120 u92 92),Z3049,Z3049⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1424,Z5447,Z1424,Z1424⟩,⟨(R u45 Z2394 45),(R Z6010 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R (R Z7239 u74 74) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z292,(R (R Z4795 u72 72) u84 84),Z292,Z292⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6364,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R Z7708 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1894 u39 39),Z5692,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2780,Z6606,Z2780,Z2780⟩,Z3774⟩,⟨⟨(R u88 Z1134 88),(R Z5320 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2156,(R (R Z5795 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2976,(R Z6842 u68 68),Z2976,Z2976⟩,(R Z4242 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4624 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1495 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6066,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3302 128),(R Z7516 u92 92),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4815 u72 72) u96 96),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1760,(R Z5606 u96 96),Z1760,Z1760⟩,⟨Z2640,(R Z6408 u92 92),Z2640,Z2640⟩,⟨Z3586,Z7770,Z3586,Z3586⟩⟩,⟨⟨Z941,(R (R Z5205 u60 60) u84 84),Z941,Z941⟩,⟨Z1957,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1957,Z1957⟩,⟨Z2822,Z6683,Z2822,Z2822⟩,Z3829⟩,⟨⟨(R u88 Z1181 88),(R (R Z5363 u84 84) u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u75 Z2233 75),(R (R Z5824 u39 39) u103 103),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2995,(R Z6890 u92 92),Z2995,Z2995⟩,(R (R Z4304 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4652,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u93 Z1533 93),Z5528,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R Z6126 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R Z7582 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u76 (R u75 Z539 75) 76),(R Z4839 u72 72),(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨(R Z1817 u103 103),Z5634,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u84 84),(R Z6500 u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3639⟩,⟨⟨Z993,(R Z5259 u96 96),Z993,Z993⟩,⟨Z2041,(R Z5742 u96 96),Z2041,Z2041⟩,⟨Z2867,(R Z6746 u68 68),Z2867,Z2867⟩,Z3875⟩,⟨⟨(R u93 Z1287 93),(R Z5389 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),Z5842,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R Z7084 u92 92),Z3029,Z3029⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1592 93),Z5557,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4859 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1834,(R Z5661 u96 96),Z1834,Z1834⟩,⟨Z2748,Z6548,Z2748,Z2748⟩,Z3732⟩,⟨⟨(R u93 Z1083 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5768,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z6804 u68 68),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R (R Z5412 u60 60) u84 84),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z5962 u68 68) u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3083 128),Z7140,(R u128 Z3083 128),(R u128 Z3083 128)⟩,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4597,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),(R Z6018 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R (R Z7246 u74 74) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4799 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1734,(R (R Z5590 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2591 49),Z6371,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,(R Z7719 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z883,(R Z4887 u72 72),Z883,Z883⟩,⟨(R Z1920 u103 103),(R Z5702 u60 60),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2784,Z6616,Z2784,Z2784⟩,Z3800⟩,⟨⟨Z1140,(R Z5342 u84 84),Z1140,Z1140⟩,⟨(R (R Z2184 u74 74) u108 108),Z5810,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2983,(R Z6851 u68 68),Z2983,Z2983⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4631 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1499 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z6080,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7531,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨Z357,(R (R Z4823 u60 60) u72 72),Z357,Z357⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R Z2652 u60 60),Z6418,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3596,Z7810,Z3596,Z3596⟩⟩,⟨⟨Z955,(R Z5219 u60 60),Z955,Z955⟩,⟨Z1964,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1964,Z1964⟩,⟨Z2835,Z6704,Z2835,Z2835⟩,Z3845⟩,⟨⟨Z1193,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1193,Z1193⟩,⟨(R u44 Z2243 44),(R (R Z5828 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2999,Z6969,Z2999,Z2999⟩,Z4362⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z4662 u60 60),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u29 Z1554 29),(R Z5533 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6136,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,Z7589,Z3339,Z3339⟩⟩,⟨⟨(R u76 (R u75 Z544 75) 76),(R Z4845 u72 72),(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨Z1822,Z5642,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6512 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩,⟨⟨Z1003,(R Z5267 u96 96),Z1003,Z1003⟩,⟨Z2047,(R Z5752 u96 96),Z2047,Z2047⟩,⟨(R u88 Z2873 88),(R (R Z6755 u68 68) u74 74),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3880⟩,⟨⟨Z1317,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),Z1317,Z1317⟩,⟨(R u109 Z2320 109),(R Z5851 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,Z7097,Z3034,Z3034⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4722 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5562 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),(R Z6204 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,Z7610,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z747 u11 11) u13 13) u16 16),(R Z4866 u72 72),(R (R (R Z747 u11 11) u13 13) u16 16),(R (R (R Z747 u11 11) u13 13) u16 16)⟩,⟨(R u44 Z1838 44),Z5673,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2754,Z6556,Z2754,Z2754⟩,Z3741⟩,⟨⟨Z1101,Z5302,Z1101,Z1101⟩,⟨(R u45 Z2096 45),Z5774,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R Z6812 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4028 u72 72)⟩,⟨⟨(R Z1381 u11 11),(R Z5428 u60 60),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5978 u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7150,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4528 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4546 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u75 Z1403 75),(R (R Z5435 u39 39) u103 103),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u109 Z2361 109),(R Z5992 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z7216 u74 74) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z258 14),(R Z4775 u72 72),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5568,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2574,(R Z6224 u74 74),Z2574,Z2574⟩,⟨Z3462,(R Z7694 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4873 u60 60) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1865 u108 108),Z5679,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2772,Z6580,Z2772,Z2772⟩,Z3763⟩,⟨⟨(R Z1118 u24 24),(R Z5310 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5787 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z6831 u68 68) u92 92),Z2942,Z2942⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4607,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1487 93),(R Z5470 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u128 Z2469 128),(R Z6034 u74 74),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3291 128),Z7493,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4806 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1751,(R Z5598 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3528,Z7733,Z3528,Z3528⟩⟩,⟨⟨Z926,(R Z4899 u72 72),Z926,Z926⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨Z2796,Z6660,Z2796,Z2796⟩,Z3817⟩,⟨⟨Z1165,(R Z5350 u84 84),Z1165,Z1165⟩,⟨Z2189,(R (R Z5817 u39 39) u103 103),Z2189,Z2189⟩,⟨Z2988,(R Z6859 u68 68),Z2988,Z2988⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4642 u39 39) u103 103),Z88,Z88⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z7544,Z3317,Z3317⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4829 u72 72),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1799,Z5624,Z1799,Z1799⟩,⟨Z2662,Z6432,Z2662,Z2662⟩,Z3618⟩,⟨⟨(R Z983 u84 84),(R Z5244 u60 60),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1971,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1971,Z1971⟩,⟨Z2840,(R Z6725 u68 68),Z2840,Z2840⟩,Z3855⟩,⟨⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z5380 u84 84),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z5833 u39 39) u103 103),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3019,Z7011,Z3019,Z3019⟩,Z4422⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4680,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6152,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3355,Z7595,Z3355,Z3355⟩⟩,⟨⟨(R u75 Z551 75),(R (R Z4850 u72 72) u96 96),(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u44 Z1827 44),Z5652,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2714 113),(R Z6524 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3668⟩,⟨⟨(R u29 Z1044 29),Z5283,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2067,(R (R Z5761 u39 39) u103 103),Z2067,Z2067⟩,⟨(R u88 Z2879 88),(R (R Z6795 u68 68) u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R Z3895 u72 72)⟩,⟨⟨Z1342,(R (R Z5400 u60 60) u84 84),Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z7103,Z3043,Z3043⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4560 u39 39) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1414,Z5444,Z1414,Z1414⟩,⟨(R u45 Z2383 45),(R Z6000 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3195 128),(R Z7224 u74 74),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4789 u72 72) u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5574 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6358 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7703 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5684 u39 39) u60 60) u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2777,Z6588,Z2777,Z2777⟩,Z3769⟩,⟨⟨(R u88 Z1124 88),(R Z5317 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z2150 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2965,(R (R Z6837 u68 68) u92 92),Z2965,Z2965⟩,(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1492 93),Z5480,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6060 u92 92),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3296 128),Z7499,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4812 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1755,(R Z5603 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z6394,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3581,Z7754,Z3581,Z3581⟩⟩,⟨⟨(R Z932 u84 84),(R Z4903 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1946,(R Z5713 u96 96),Z1946,Z1946⟩,⟨(R Z2810 u39 39),Z6676,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3823⟩,⟨⟨(R u88 Z1177 88),(R Z5358 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u75 Z2230 75),(R (R Z5821 u39 39) u103 103),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2992,(R Z6875 u68 68),Z2992,Z2992⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4647 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1509 29),Z5517,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z476 14),(R Z4836 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1813 u103 103),(R (R Z5630 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2671,(R Z6494 u92 92),Z2671,Z2671⟩,Z3633⟩,⟨⟨Z988,(R Z5255 u60 60),Z988,Z988⟩,⟨Z1975,(R Z5737 u96 96),Z1975,Z1975⟩,⟨Z2852,(R (R Z6737 u68 68) u92 92),Z2852,Z2852⟩,Z3868⟩,⟨⟨(R u29 Z1255 29),(R Z5386 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3024 u60 60),(R Z7040 u74 74),(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R (R Z4438 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4687,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1569 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R Z6180 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,Z7601,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1831,(R Z5658 u96 96),Z1831,Z1831⟩,⟨Z2736,Z6538,Z2736,Z2736⟩,Z3726⟩,⟨⟨(R u93 Z1076 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2077 u103 103),(R (R (R Z5765 u39 39) u60 60) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2883 128),(R Z6800 u68 68),(R u128 Z2883 128),(R u128 Z2883 128)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R (R Z5405 u60 60) u84 84),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2331 45),(R Z5954 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z7128,Z3051,Z3051⟩,(R Z4502 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4589 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5452,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2395 45),(R Z6012 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3228,(R (R Z7240 u74 74) u92 92),Z3228,Z3228⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4796 u60 60) u72 72) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z7709 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),Z5698,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z6608,Z2781,Z2781⟩,Z3793⟩,⟨⟨(R u88 Z1135 88),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2170,Z5797,Z2170,Z2170⟩,⟨Z2978,(R Z6843 u68 68),Z2978,Z2978⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4627 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1496 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),Z6070,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3304 128),(R Z7519 u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4817 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1761,(R Z5607 u96 96),Z1761,Z1761⟩,⟨Z2644,Z6412,Z2644,Z2644⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩,⟨⟨Z944,Z5213,Z944,Z944⟩,⟨Z1961,(R Z5721 u96 96),Z1961,Z1961⟩,⟨Z2828,Z6684,Z2828,Z2828⟩,Z3830⟩,⟨⟨(R u88 Z1182 88),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u75 Z2234 75),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2996,Z6899,Z2996,Z2996⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z7585 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u76 (R u75 Z541 75) 76),(R Z4840 u72 72),(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨Z1818,(R Z5635 u60 60),Z1818,Z1818⟩,⟨(R Z2678 u84 84),(R Z6502 u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3641⟩,⟨⟨Z997,(R (R (R Z5260 u39 39) u96 96) u103 103),Z997,Z997⟩,⟨Z2044,(R Z5748 u96 96),Z2044,Z2044⟩,⟨(R u128 Z2868 128),(R (R Z6751 u68 68) u74 74),(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z3877⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),(R Z5844 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3030,Z7086,Z3030,Z3030⟩,(R Z4458 u60 60)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4702,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1593 93),Z5558,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z6196 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3413,Z7607,Z3413,Z3413⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z4860 u39 39) u72 72) u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u44 Z1835 44),(R (R Z5664 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2749,Z6550,Z2749,Z2749⟩,Z3733⟩,⟨⟨(R u93 Z1088 93),(R Z5295 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5771 u60 60),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2893,(R (R Z6807 u68 68) u92 92),Z2893,Z2893⟩,(R Z4022 u72 72)⟩,⟨⟨Z1360,(R (R Z5415 u60 60) u84 84),Z1360,Z1360⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5964 u68 68) u74 74),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3089 128),Z7141,(R u128 Z3089 128),(R u128 Z3089 128)⟩,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5461 u60 60) u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),(R Z6020 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R Z7269 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4800 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6372,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R Z7723 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z904,(R Z4888 u72 72),Z904,Z904⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨Z2785,Z6620,Z2785,Z2785⟩,Z3810⟩,⟨⟨Z1146,(R Z5343 u84 84),Z1146,Z1146⟩,⟨(R (R Z2185 u74 74) u108 108),Z5812,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2984,(R Z6853 u68 68),Z2984,Z2984⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4632 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1501 29),Z5490,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7540,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨Z360,(R Z4824 u72 72),Z360,Z360⟩,⟨Z1785,Z5613,Z1785,Z1785⟩,⟨(R Z2653 u60 60),Z6420,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3613,Z7835,Z3613,Z3613⟩⟩,⟨⟨Z959,Z5220,Z959,Z959⟩,⟨Z1966,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1966,Z1966⟩,⟨(R Z2836 u103 103),(R (R Z6720 u68 68) u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3847⟩,⟨⟨Z1200,(R Z5375 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2247 44),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3011,(R Z6984 u92 92),Z3011,Z3011⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4664 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1555 29),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6138,Z2522,Z2522⟩,⟨Z3340,Z7591,Z3340,Z3340⟩⟩,⟨⟨(R u76 (R u75 Z545 75) 76),(R (R Z4846 u60 60) u72 72),(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R u44 Z1823 44),(R Z5644 u60 60),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2687 49),(R Z6514 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3647⟩,⟨⟨Z1004,(R (R Z5269 u39 39) u103 103),Z1004,Z1004⟩,⟨Z2048,(R (R Z5753 u39 39) u103 103),Z2048,Z2048⟩,⟨(R u128 (R u88 Z2875 88) 128),(R (R Z6759 u68 68) u74 74),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩,Z3881⟩,⟨⟨Z1321,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2321 109),Z5852,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,Z7098,Z3035,Z3035⟩,(R (R Z4482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4726 u60 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5563 u39 39) u60 60) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6210 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3455,Z7618,Z3455,Z3455⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4867 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨Z2757,Z6560,Z2757,Z2757⟩,Z3756⟩,⟨⟨Z1112,Z5303,Z1112,Z1112⟩,⟨(R u109 Z2110 109),(R Z5776 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z6813 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4030 u72 72)⟩,⟨⟨Z1382,Z5430,Z1382,Z1382⟩,⟨(R u109 Z2356 109),(R Z5980 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7165,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4531 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4547 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u75 Z1405 75),(R Z5440 u60 60),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u109 Z2363 109),(R Z5994 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3180 u64 64),(R Z7217 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5570,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6228 u74 74),Z2575,Z2575⟩,⟨Z3465,(R Z7695 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4875 u72 72),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5681 u39 39) u103 103),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2774,Z6582,Z2774,Z2774⟩,Z3764⟩,⟨⟨(R Z1119 u24 24),(R Z5311 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2133,Z5788,Z2133,Z2133⟩,⟨Z2946,(R (R Z6833 u68 68) u92 92),Z2946,Z2946⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1488 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2470 80),Z6046,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3292 128),Z7495,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4809 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1752,(R Z5599 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,Z7735,Z3531,Z3531⟩⟩,⟨⟨Z927,(R Z4900 u72 72),Z927,Z927⟩,⟨Z1939,(R Z5708 u96 96),Z1939,Z1939⟩,⟨Z2802,Z6664,Z2802,Z2802⟩,Z3818⟩,⟨⟨Z1167,(R Z5351 u84 84),Z1167,Z1167⟩,⟨(R u44 Z2192 44),(R (R Z5818 u39 39) u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2989,(R Z6861 u68 68),Z2989,Z2989⟩,(R Z4286 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4643 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5507 u60 60),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6094,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z7552,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1800,(R (R Z5627 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2665,Z6434,Z2665,Z2665⟩,Z3619⟩,⟨⟨(R Z984 u84 84),Z5246,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1972,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1972,Z1972⟩,⟨Z2841,(R Z6729 u68 68),Z2841,Z2841⟩,Z3856⟩,⟨⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R Z5381 u84 84),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R Z5834 u39 39) u103 103),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R Z3020 u60 60),Z7014,(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4682 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1566 29),Z5547,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6154,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,Z7597,Z3357,Z3357⟩⟩,⟨⟨(R u75 Z557 75),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1828,(R Z5654 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z6528 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3675⟩,⟨⟨(R u29 Z1057 29),Z5284,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2068,(R (R Z5762 u39 39) u103 103),Z2068,Z2068⟩,⟨(R u128 Z2880 128),(R Z6796 u68 68),(R u128 Z2880 128),(R u128 Z2880 128)⟩,Z3939⟩,⟨⟨Z1351,(R Z5401 u84 84),Z1351,Z1351⟩,⟨(R u109 Z2326 109),(R Z5870 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3046,Z7105,Z3046,Z3046⟩,Z4493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1415,Z5445,Z1415,Z1415⟩,⟨(R u45 Z2385 45),(R Z6006 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3197 128),(R Z7225 u74 74),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z270,(R (R Z4790 u72 72) u84 84),Z270,Z270⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6360 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7706 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5689,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2778,Z6592,Z2778,Z2778⟩,Z3771⟩,⟨⟨(R u88 Z1132 88),(R Z5318 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2151 44),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2970 u60 60),(R Z6839 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1493 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6062,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3298 128),(R Z7513 u92 92),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4813 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1756,(R Z5604 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3582,Z7761,Z3582,Z3582⟩⟩,⟨⟨(R Z933 u84 84),(R Z5195 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1951,(R (R Z5714 u60 60) u96 96),Z1951,Z1951⟩,⟨Z2817,Z6680,Z2817,Z2817⟩,Z3824⟩,⟨⟨(R u88 Z1179 88),(R Z5359 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u75 Z2231 75),(R (R Z5822 u39 39) u103 103),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2993,(R Z6876 u68 68),Z2993,Z2993⟩,(R Z4298 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4648 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5520,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,(R Z7579 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u14 Z478 14),(R Z4837 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1814 u103 103),(R (R Z5631 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,(R Z6496 u92 92),Z2675,Z2675⟩,Z3635⟩,⟨⟨Z991,Z5256,Z991,Z991⟩,⟨Z1976,(R Z5739 u96 96),Z1976,Z1976⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6740 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3873⟩,⟨⟨(R u93 Z1281 93),(R (R Z5387 u60 60) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),(R Z5840 u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,(R Z7044 u74 74),Z3026,Z3026⟩,Z4444⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4692,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1590 93),Z5553,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6184 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,Z7602,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4857 u72 72) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1832 44),(R Z5659 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2742,Z6540,Z2742,Z2742⟩,Z3729⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5766 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z6801 u68 68),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩,(R Z4015 u72 72)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5409 u60 60) u84 84),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2332 45),(R Z5956 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3079 128),Z7137,(R u128 Z3079 128),(R u128 Z3079 128)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4592 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1468 29),(R Z5454 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),(R Z6014 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3229,(R (R Z7243 u74 74) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4797 u72 72) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1712,Z5583,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R Z7710 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4885 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5699 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,Z6610,Z2782,Z2782⟩,Z3794⟩,⟨⟨(R u88 Z1136 88),(R Z5340 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2179,Z5806,Z2179,Z2179⟩,⟨Z2979,(R Z6848 u68 68),Z2979,Z2979⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4628 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1497 93),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6072,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3307 128),(R Z7520 u92 92),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4818 u39 39) u72 72) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1762,(R (R Z5609 u39 39) u103 103),Z1762,Z1762⟩,⟨(R Z2649 u60 60),Z6414,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3591,Z7789,Z3591,Z3591⟩⟩,⟨⟨Z953,Z5217,Z953,Z953⟩,⟨Z1962,(R (R Z5722 u60 60) u96 96),Z1962,Z1962⟩,⟨Z2831,Z6694,Z2831,Z2831⟩,Z3842⟩,⟨⟨(R u88 Z1183 88),(R (R Z5368 u84 84) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u75 Z2235 75),(R (R Z5826 u39 39) u103 103),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2997,(R Z6915 u74 74),Z2997,Z2997⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5531,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2518 113),Z6132,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,(R Z7586 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u76 (R u75 Z542 75) 76),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R u44 Z1820 44),Z5636,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2679 u84 84),(R Z6504 u92 92),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3642⟩,⟨⟨Z998,(R Z5261 u96 96),Z998,Z998⟩,⟨Z2045,(R (R Z5750 u60 60) u96 96),Z2045,Z2045⟩,⟨(R u128 Z2871 128),(R (R (R Z6753 u68 68) u74 74) u92 92),(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z3878⟩,⟨⟨Z1304,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2318 109),(R Z5847 u60 60),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,Z7087,Z3031,Z3031⟩,(R Z4459 u60 60)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4705,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1594 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R Z6198 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩,⟨⟨Z724,(R Z4864 u72 72),Z724,Z724⟩,⟨(R u44 Z1836 44),Z5667,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2750,Z6552,Z2750,Z2750⟩,Z3735⟩,⟨⟨Z1091,Z5297,Z1091,Z1091⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z6809 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4024 u72 72)⟩,⟨⟨Z1362,Z5426,Z1362,Z1362⟩,⟨(R u45 Z2337 45),(R Z5974 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7143,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩,(R (R (R Z4524 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4600,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1484 93),(R Z5462 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R Z6022 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3242 128),(R Z7285 u74 74),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z300,(R (R Z4802 u72 72) u96 96),Z300,Z300⟩,⟨Z1736,Z5594,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,(R Z7725 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z906,(R (R Z4891 u60 60) u72 72),Z906,Z906⟩,⟨Z1928,Z5704,Z1928,Z1928⟩,⟨Z2786,Z6624,Z2786,Z2786⟩,Z3811⟩,⟨⟨Z1148,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨(R (R Z2186 u74 74) u108 108),Z5813,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2985,(R Z6854 u68 68),Z2985,Z2985⟩,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4638 u39 39) u60 60) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1502 29),(R Z5491 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7541,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨Z366,(R Z4825 u72 72),Z366,Z366⟩,⟨(R Z1786 u39 39),(R Z5614 u60 60),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2654 u60 60),Z6426,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3614,Z7844,Z3614,Z3614⟩⟩,⟨⟨Z960,Z5238,Z960,Z960⟩,⟨Z1967,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1967,Z1967⟩,⟨(R Z2837 u103 103),(R Z6721 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3848⟩,⟨⟨(R u88 Z1231 88),(R Z5376 u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 Z2253 44),(R (R Z5830 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3012,(R Z6990 u92 92),Z3012,Z3012⟩,Z4381⟩⟩,⟨⟨⟨Z147,Z4666,Z147,Z147⟩,⟨(R u29 Z1556 29),(R Z5535 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3347,Z7592,Z3347,Z3347⟩⟩,⟨⟨(R u76 (R u75 Z546 75) 76),(R Z4847 u72 72),(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,⟨Z1824,Z5648,Z1824,Z1824⟩,⟨(R u49 Z2688 49),(R Z6516 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3649⟩,⟨⟨Z1005,(R (R Z5277 u39 39) u103 103),Z1005,Z1005⟩,⟨Z2049,Z5754,Z2049,Z2049⟩,⟨(R u88 Z2876 88),(R (R Z6761 u68 68) u74 74),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3882⟩,⟨⟨Z1322,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2322 109),Z5859,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z7099,Z3037,Z3037⟩,Z4486⟩⟩,⟨⟨⟨Z244,(R (R Z4768 u72 72) u84 84),Z244,Z244⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5564 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6212 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3456,Z7620,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u75 Z755 75) 80),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u80 (R u75 Z755 75) 80),(R u80 (R u75 Z755 75) 80)⟩,⟨Z1847,Z5676,Z1847,Z1847⟩,⟨Z2763,Z6564,Z2763,Z2763⟩,Z3758⟩,⟨⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z6815 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z1383 u11 11),(R Z5432 u96 96),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u109 Z2357 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7202 u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4556,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u75 Z1406 75),Z5441,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2381 u78 78),(R Z5996 u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3181 u64 64),(R Z7218 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4783 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5571,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z7697 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z830,(R (R (R Z4876 u39 39) u72 72) u103 103),Z830,Z830⟩,⟨(R Z1867 u68 68),(R (R Z5682 u39 39) u103 103),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2775,Z6584,Z2775,Z2775⟩,Z3765⟩,⟨⟨(R Z1121 u24 24),Z5312,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2136,(R (R Z5790 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2953,(R (R Z6835 u68 68) u92 92),Z2953,Z2953⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4612 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6052,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3293 128),Z7496,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z340,(R (R Z4810 u60 60) u72 72),Z340,Z340⟩,⟨Z1753,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6390,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3538,Z7742,Z3538,Z3538⟩⟩,⟨⟨Z929,(R (R Z4901 u60 60) u72 72),Z929,Z929⟩,⟨Z1940,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1940,Z1940⟩,⟨Z2805,Z6668,Z2805,Z2805⟩,Z3820⟩,⟨⟨(R Z1172 u24 24),(R Z5353 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2197 44),(R (R Z5819 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2990,(R Z6869 u68 68),Z2990,Z2990⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4644 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1507 29),Z5508,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6096,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z465 14),(R Z4831 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1801,(R (R Z5628 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2666,Z6436,Z2666,Z2666⟩,Z3620⟩,⟨⟨(R Z985 u84 84),(R Z5247 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1973,(R Z5734 u96 96),Z1973,Z1973⟩,⟨Z2843,(R Z6734 u68 68),Z2843,Z2843⟩,Z3857⟩,⟨⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R (R Z5382 u39 39) u84 84) u103 103),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨(R u45 Z2297 45),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3022 u60 60),Z7025,(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4430⟩⟩,⟨⟨⟨Z164,(R Z4684 u60 60),Z164,Z164⟩,⟨(R u29 Z1567 29),Z5549,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6156,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨(R u75 Z564 75),(R (R Z4852 u72 72) u96 96),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u44 Z1829 44),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,Z6534,Z2731,Z2731⟩,Z3691⟩,⟨⟨Z1065,(R (R Z5285 u39 39) u103 103),Z1065,Z1065⟩,⟨Z2070,(R (R Z5763 u39 39) u103 103),Z2070,Z2070⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z6797 u68 68),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩,Z3947⟩,⟨⟨(R (R Z1354 u74 74) u92 92),(R Z5402 u84 84),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2328 109),Z5871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,(R Z7119 u92 92),Z3047,Z3047⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1418,(R (R Z5446 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2386 45),(R Z6008 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R (R Z7238 u74 74) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z283,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z283,Z283⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5578 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R Z7707 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨Z2779,Z6596,Z2779,Z2779⟩,Z3773⟩,⟨⟨(R u88 Z1133 88),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2152 44),(R (R Z5794 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2975,(R Z6840 u68 68),Z2975,Z2975⟩,(R Z4241 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4623 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1494 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6064,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3301 128),(R Z7514 u92 92),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4814 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1759,(R (R Z5605 u60 60) u96 96),Z1759,Z1759⟩,⟨Z2628,(R Z6406 u92 92),Z2628,Z2628⟩,⟨Z3585,Z7763,Z3585,Z3585⟩⟩,⟨⟨Z934,(R (R (R Z5200 u39 39) u84 84) u103 103),Z934,Z934⟩,⟨Z1956,(R Z5716 u96 96),Z1956,Z1956⟩,⟨Z2820,Z6682,Z2820,Z2820⟩,Z3827⟩,⟨⟨(R u88 Z1180 88),(R (R Z5360 u60 60) u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2232,(R (R Z5823 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2994,(R Z6881 u68 68),Z2994,Z2994⟩,(R Z4300 u84 84)⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4649,(R Z113 u11 11),(R Z113 u11 11)⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6120,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z7580 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4838 u72 72) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1815,Z5632,Z1815,Z1815⟩,⟨(R Z2676 u84 84),(R Z6498 u92 92),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3637⟩,⟨⟨Z992,Z5257,Z992,Z992⟩,⟨Z2030,(R (R Z5740 u60 60) u96 96),Z2030,Z2030⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6742 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3874⟩,⟨⟨(R u93 Z1286 93),(R Z5388 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),Z5841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,Z7082,Z3028,Z3028⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4694,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1591 93),Z5555,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R Z6190 u74 74) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,Z7603,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4858 u72 72) u96 96),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u44 Z1833 44),(R (R Z5660 u60 60) u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2743,Z6546,Z2743,Z2743⟩,Z3730⟩,⟨⟨(R u93 Z1082 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5767 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2885 88),(R Z6803 u68 68),(R u88 Z2885 88),(R u88 Z2885 88)⟩,(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z1358 u74 74),(R Z5411 u84 84),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5958 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,Z7139,Z3080,Z3080⟩,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1470 29),(R Z5455 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),(R Z6016 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),(R (R Z7245 u74 74) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4798 u72 72) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1733,Z5586,Z1733,Z1733⟩,⟨(R u49 Z2590 49),Z6370,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z7718 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4886 u60 60) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1917 109),Z5701,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2783,Z6612,Z2783,Z2783⟩,Z3799⟩,⟨⟨(R u88 Z1137 88),(R (R Z5341 u84 84) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2183 u108 108),(R Z5808 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2982,(R Z6850 u68 68),Z2982,Z2982⟩,(R Z4261 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4630 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1498 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),Z6078,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3311 128),Z7523,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z354,(R Z4822 u72 72),Z354,Z354⟩,⟨Z1763,Z5610,Z1763,Z1763⟩,⟨Z2651,Z6416,Z2651,Z2651⟩,⟨Z3594,Z7803,Z3594,Z3594⟩⟩,⟨⟨Z954,Z5218,Z954,Z954⟩,⟨Z1963,(R Z5724 u96 96),Z1963,Z1963⟩,⟨(R Z2834 u103 103),Z6696,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3843⟩,⟨⟨(R u88 Z1184 88),(R Z5373 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2236 u108 108),(R (R Z5827 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,Z6951,Z2998,Z2998⟩,Z4344⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4660,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1553,(R Z5532 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6134,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩,⟨⟨(R u76 (R u75 Z543 75) 76),(R Z4842 u72 72),(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,⟨Z1821,Z5637,Z1821,Z1821⟩,⟨(R Z2680 u84 84),(R Z6510 u92 92),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3644⟩,⟨⟨Z999,(R (R Z5265 u60 60) u96 96),Z999,Z999⟩,⟨Z2046,(R (R Z5751 u60 60) u96 96),Z2046,Z2046⟩,⟨Z2872,(R (R Z6754 u68 68) u74 74),Z2872,Z2872⟩,Z3879⟩,⟨⟨Z1307,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2319 109),Z5849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3032,Z7089,Z3032,Z3032⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4718,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1595 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z6200 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7609,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z745 u11 11) u13 13) u16 16),(R (R Z4865 u60 60) u72 72),(R (R (R Z745 u11 11) u13 13) u16 16),(R (R (R Z745 u11 11) u13 13) u16 16)⟩,⟨Z1837,(R Z5669 u60 60),Z1837,Z1837⟩,⟨Z2751,Z6554,Z2751,Z2751⟩,Z3739⟩,⟨⟨Z1095,Z5301,Z1095,Z1095⟩,⟨(R u45 Z2084 45),Z5773,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6810 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1369,Z5427,Z1369,Z1369⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5976 u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7146,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4527 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4602,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1485 93),(R Z5463 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z6024 u68 68),Z2435,Z2435⟩,⟨(R u128 Z3245 128),(R Z7490 u92 92),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z308,(R Z4803 u72 72),Z308,Z308⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3525,(R Z7728 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z907,(R (R Z4895 u60 60) u72 72),Z907,Z907⟩,⟨Z1934,(R Z5705 u60 60),Z1934,Z1934⟩,⟨Z2787,Z6654,Z2787,Z2787⟩,Z3813⟩,⟨⟨Z1160,(R Z5347 u84 84),Z1160,Z1160⟩,⟨(R Z2187 u74 74),(R Z5815 u60 60),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2986,(R Z6857 u68 68),Z2986,Z2986⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5498,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),Z6086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7542,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4827 u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1788 u39 39),Z5616,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,Z6428,Z2659,Z2659⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩,⟨⟨Z962,(R (R Z5239 u39 39) u103 103),Z962,Z962⟩,⟨Z1968,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1968,Z1968⟩,⟨(R Z2838 u103 103),(R Z6722 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3849⟩,⟨⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R Z5378 u84 84),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5831 u39 39) u103 103),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3016,Z7001,Z3016,Z3016⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨Z148,Z4667,Z148,Z148⟩,⟨(R u29 Z1557 29),(R Z5538 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7593,Z3351,Z3351⟩⟩,⟨⟨(R u76 (R u75 Z547 75) 76),(R Z4848 u72 72),(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,⟨Z1825,Z5649,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z6518 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3651⟩,⟨⟨Z1009,Z5280,Z1009,Z1009⟩,⟨Z2050,Z5757,Z2050,Z2050⟩,⟨(R u128 Z2877 128),(R (R Z6762 u68 68) u74 74),(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z3885⟩,⟨⟨Z1323,(R Z5397 u84 84),Z1323,Z1323⟩,⟨(R u109 Z2323 109),(R Z5861 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z7101,Z3038,Z3038⟩,Z4487⟩⟩,⟨⟨⟨Z247,(R Z4769 u72 72),Z247,Z247⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5565 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6214 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3458,Z7625,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u75 Z757 75) 80),(R Z4869 u72 72),(R u80 (R u75 Z757 75) 80),(R u80 (R u75 Z757 75) 80)⟩,⟨Z1850,(R Z5677 u60 60),Z1850,Z1850⟩,⟨Z2769,Z6570,Z2769,Z2769⟩,Z3759⟩,⟨⟨(R Z1116 u24 24),Z5308,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2116 109),Z5782,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z6816 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u75 Z1400 75),Z5433,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u109 Z2358 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7204 u74 74) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4538 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23820 ok23820)
