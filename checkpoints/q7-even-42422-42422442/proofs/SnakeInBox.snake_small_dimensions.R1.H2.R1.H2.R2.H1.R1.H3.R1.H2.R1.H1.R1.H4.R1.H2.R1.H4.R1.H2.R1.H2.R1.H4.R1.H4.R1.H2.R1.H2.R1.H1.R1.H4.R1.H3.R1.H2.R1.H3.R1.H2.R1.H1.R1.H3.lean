import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s40728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 1153040261929697302) (lf 57349)) (node (lf 972878684850667656) (lf 117653516124227) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 972868789379727398) (lf 7852597349) (lf 7852597349))) (node (node (lf 13355901063) (lf 3416479) (lf 17181802604) (lf 13355901063)) (node (lf 92919941079177) (lf 7527082309176361648144) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 828747552714588168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 1130533262130511942) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911367) (lf 107212584845336) (lf 1153052360986968152) (lf 96217938911367)) (node (lf 64325255864371) (lf 954846689523990552) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 882790748645785614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 101164197019656) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108257235077) (lf 11275624520) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548443) (lf 7527055295275178770462) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 140754333909014) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 6789068429939049660430) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3391829) (lf 114360350015526) (lf 1335431)) (node (lf 990878240020267148) (lf 1008923977362178134) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 963869282075738164) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 138001997414448) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001391241) (lf 684626312694005776) (lf 1044942872669356080) (lf 92919001391241)) (node (lf 15772016811) (lf 7896161305839299887120) (lf 15772016811) (lf 15772016811)) (node (lf 5436448785) (lf 1130537656016338952) (lf 5436448785) (lf 5436448785)) (node (lf 17248936145) (lf 1130538760359821392) (lf 17248936145) (lf 17248936145))) (node (node (lf 44533509398541) (lf 783715955829489692) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322458773) (lf 7895918118056491204636) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788950) (lf 9932333076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 15638143161) (lf 140746615554056) (lf 15638143161) (lf 15638143161))) (node (node (lf 47830836371475) (lf 864786790463569966) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565801316508) (lf 954849988058873886) (lf 105565801316508) (lf 105565801316508)) (node (lf 1008927826794610844) (lf 16845946950) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178789) (lf 7969876223440722624526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 118759604551736) (lf 2483200005)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 99135754491495030974873608) (lf 8265096213702441074752) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 1130522266074546232) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946296333) (lf 864780748316999696) (lf 1153030368606601272) (lf 1946296333)) (node (lf 61026184060967) (lf 7084261376612771282968) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 1130494775330652172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941221000) (lf 963856087936163868) (lf 114358941221000) (lf 114358941221000)) (node (lf 1107989973884518550) (lf 8264925057125391384604) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 972862741596012564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552766) (lf 8560262102494514708488) (lf 25636552766) (lf 25636552766))) (node (node (lf 14429708439) (lf 98960878886964) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047669808) (lf 98967321378868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 16846323828) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 107762072190996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 129755660517446) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 810740301567524880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 138001863180315) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1908967) (lf 1130533261996294212) (lf 1908967) (lf 1908967))) (node (node (lf 918820095354028164) (lf 1008913528579162128) (lf 8560226107782356140102) (lf 918820095354028164)) (node (lf 4362477615) (lf 783709902878392344) (lf 4362477615) (lf 4362477615)) (node (lf 12544182333624451366932) (lf 1071941932861472780) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 7969633025762309292040) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973658265) (lf 7822338307344378200092) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441764505) (lf 882790749182656534) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560988168) (lf 954868685058244672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 1008918477992099916) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 9002983966861419020308) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3440973) (lf 101166076067876) (lf 155655)) (node (lf 253979) (lf 954875282128011340) (lf 253979) (lf 253979)) (node (lf 98531217821732469624815622) (lf 7896125293534955274286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1130533259983028262) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133852274697) (lf 3539325) (lf 17181884534) (lf 40133852274697)) (node (lf 101716168319113) (lf 864770298124697616) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436399631) (lf 891797947497889800) (lf 5436399631) (lf 5436399631)) (node (lf 909419) (lf 1130537660177088582) (lf 909419) (lf 909419))) (node (node (lf 783713206245908618) (lf 954852741401444376) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 7896125281440327368728) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130517865209397262) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 118756383326216) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136348821) (lf 116559508168788) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 7084360459103108497438) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 11141341222) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 9529851918) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3408215) (lf 12348489776) (lf 1597579)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 8265060178308352278580) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 138003205521456) (lf 7449944167) (lf 7449944167))) (node (node (lf 756688309476966532) (lf 878287698908119056) (lf 1044943972181000240) (lf 756688309476966532)) (node (lf 2885984269) (lf 756690509505986584) (lf 2885984269) (lf 2885984269)) (node (lf 53331750395977) (lf 140754333794312) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886993) (lf 1130531064315183192) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035389090457605750796) (lf 810733699330375708) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002839869819446395028) (lf 864783497901375516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1130493676355878932) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019664322756792) (lf 7674728314962298044424) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118207768879251) (lf 918829992434565166) (lf 118207768879251) (lf 118207768879251)) (node (lf 532543) (lf 7896125284738862252062) (lf 532543) (lf 532543)) (node (lf 123160269340830) (lf 14496235547) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326245) (lf 7969930266636251168782) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 17181376568) (lf 10000343173)) (node (lf 1368227) (lf 7895909104260166680592) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 1008918473160097864) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1130538758749208632) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167620109) (lf 79169669586960) (lf 7674737355146901635140) (lf 5167620109)) (node (lf 91277957943850287122169870) (lf 7895918115857467949080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1108016360619688046) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 92369916772382) (lf 3422740499) (lf 3422740499)) (node (lf 12953526453) (lf 7822230220953321111580) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603545) (lf 1130533258775068692) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105537) (lf 1153052355618258952) (lf 2105537) (lf 2105537))) (node (node (lf 13745439023113) (lf 918841538447507508) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304824) (lf 1008905283852566580) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 2097403) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195187) (lf 129752305074196) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 118761215164496) (lf 4764852231)) (node (lf 1324114368627269666) (lf 954855489643642896) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908905) (lf 1130537660042870852) (lf 1908905) (lf 1908905))) (node (node (lf 25840603766799) (lf 711652308504789016) (lf 1153040265150922822) (lf 25840603766799)) (node (lf 1369129474381430800) (lf 8264925054926368129048) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 119311307530389) (lf 1107970729880502284) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896983) (lf 81372987424776) (lf 7986896983) (lf 7986896983))) (node (node (lf 46732801187861) (lf 954870333990141982) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 8265096193911231774748) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 1130512368188047382) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 963875879145463872) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412161093) (lf 7084360467899201519662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1071946881670430756) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 108861718052886) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 1008918473160097859) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 8265105211006091182126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1130537658029604902) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277830) (lf 3441023) (lf 1153030367264423972) (lf 9740205143287027277830)) (node (lf 828755251310133384) (lf 8265006115321614434320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449665551) (lf 972862740790706184) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 972891879123910736) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 1008889885857701912) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716797751741530132) (lf 8265105198911463276568) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106488855) (lf 1130531059349127182) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985305) (lf 17180983304) (lf 17248985305) (lf 17248985305))) (node (node (lf 7822230220957885309074) (lf 123156577386531) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056371) (lf 7896017198347805163550) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 2056240) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 114358739402766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3277145) (lf 14496235568) (lf 1089541)) (node (lf 10551816850382935736334) (lf 7526956208386795044880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166948361) (lf 918839882200711232) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 130852286480432) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 92369916657680) (lf 140751447654448) (lf 9597722763)) (node (lf 7315267597) (lf 702645109585575960) (lf 7315267597) (lf 7315267597)) (node (lf 15101206733) (lf 1130484879725854732) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 1130538760896692312) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114908697059469) (lf 878307490923020316) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577405095) (lf 963862689703706652) (lf 16577405095) (lf 16577405095)) (node (lf 135804116164759) (lf 828747553519894548) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 1153029265873731592) (lf 2056427) (lf 2056427))) (node (node (lf 10268893319) (lf 1008901980485435427) (lf 10268893319) (lf 10268893319)) (node (lf 1581247) (lf 8265105202209998159902) (lf 1581247) (lf 1581247)) (node (lf 23623114840) (lf 16846225512) (lf 23623114840) (lf 23623114840)) (node (lf 3309863) (lf 1153040261392826382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 127556503011396) (lf 11074117765)) (node (lf 6778429477) (lf 6641539514444890226704) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 7896161338824648720460) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 1130512371275055172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 954852740864573456) (lf 7969930296323065118788) (lf 86321394720901)) (node (lf 131403384971407) (lf 864783497632940056) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 76974940848136) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 810737553727979550) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 7527136358968959959068) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 1130538756333289492) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 90169349013516) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 1008905279020367907) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922744) (lf 963875884648546368) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 137999715532836) (lf 843877) (lf 843877)) (node (lf 3211577) (lf 7969822183543728963604) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 17181573200) (lf 9597689991)) (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323533) (lf 698140414741495816) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 140750642962500) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497671) (lf 783709902542848024) (lf 8560262142076933308496) (lf 2080497671)) (node (lf 12148170899) (lf 7896017195049270280216) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1130485979371716622) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023667) (lf 7674512142180183867400) (lf 2023667) (lf 2023667))) (node (node (lf 117108257235091) (lf 1008893184392585246) (lf 117108257235091) (lf 117108257235091)) (node (lf 516139) (lf 864783498035593246) (lf 516139) (lf 516139)) (node (lf 1008925627905638552) (lf 1130522263792844822) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375377) (lf 1153030365653811212) (lf 3375377) (lf 3375377))) (node (node (lf 101715094446217) (lf 1008913531800387648) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926090784102505085681668) (lf 7896017207143898185774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 91269867372582) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 17181098006) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 11140464678) (lf 1335429)) (node (lf 156132597514252) (lf 1008922871206674499) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 138001057775664) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 107212047671312) (lf 1153035864956862502) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 1008885487811231760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1504262753647902734) (lf 1130533257969762312) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 17248936173) (lf 1130533262801600592) (lf 17248936173) (lf 17248936173))) (node (node (lf 44531361898505) (lf 878288799225069596) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 7084261378811794538524) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1107970730014720014) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443449529) (lf 891787497708060680) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 810743593928343587) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 7822284265248361283614) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 13154607172) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 134149948997646) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 2097200) (lf 4630585349)) (node (lf 999903581552459926) (lf 5829873768000938803216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130511270958104632) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 783705504496336912) (lf 140753058463792) (lf 1155085)) (node (lf 1351139265060618252) (lf 8264843990133075312664) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 123159329734800) (lf 16845471756) (lf 123159329734800) (lf 123159329734800)) (node (lf 7852679251) (lf 1130537662458789992) (lf 7852679251) (lf 7852679251))) (node (node (lf 936828446616682632) (lf 918841536836894748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974287270054) (lf 783712101901647900) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 891797948303196180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25502318700) (lf 1153030365385375752) (lf 25502318700) (lf 25502318700))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 918829992770109486) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 15973179502) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 17181474884) (lf 13221798021)) (node (lf 125906229436549) (lf 7822131135164449013776) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 137997836312584) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 972885282054144068) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 702640716170477700) (lf 963859940119330832) (lf 1153040265016705092) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 963862689435271192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 1130522263121756172) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 8559919828922833928200) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944596496403) (lf 86866250981406) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515689) (lf 918820090991411228) (lf 1515689) (lf 1515689)) (node (lf 12691760790363645214744) (lf 1130493676490096662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846101) (lf 107215269199936) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 117659019165768) (lf 581699) (lf 581699)) (node (lf 942147) (lf 1130511269615927332) (lf 942147) (lf 942147)) (node (lf 3506491) (lf 7674737328758622568468) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 134155988795496) (lf 10134610055)) (node (lf 11745419399) (lf 7895990169053459496976) (lf 11745419399) (lf 11745419399)) (node (lf 8117504253868195217548) (lf 1130493675550572552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893035) (lf 972886381565771846) (lf 893035) (lf 893035))) (node (node (lf 87420906365063) (lf 864774695835664408) (lf 1153052360450097232) (lf 87420906365063)) (node (lf 16308920467) (lf 7822284261949826400280) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 1130493675953225742) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 6789077433839769534472) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 98967322124340) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414164371210584090) (lf 1008898686111711262) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 8707836057283482812428) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 112163272884296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 7822284274044454305838) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 891803996086911014) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 7969822184643240591382) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 1153052356557783062) (lf 155653)) (node (lf 972878684850651272) (lf 117660831105096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172895966150788) (lf 963865983540854830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130522264866586662) (lf 7047258181) (lf 7047258181))) (node (node (lf 13356032135) (lf 3441021) (lf 17181818990) (lf 13356032135)) (node (lf 128104447402149) (lf 7822230214356251344912) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436432455) (lf 1130504670667014152) (lf 5436432455) (lf 5436432455)) (node (lf 15906676941) (lf 1071965573368102982) (lf 15906676941) (lf 15906676941))) (node (node (lf 6420178585566483398790) (lf 918823944382414872) (lf 1153055659521900632) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 963853888912949272) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 891797947900542990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 107761266884616) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136316053) (lf 13087604808) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 7822203200455068467230) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 11006148635) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 1153003977508569102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3424597) (lf 129753513033766) (lf 1597575)) (node (lf 990895282651873428) (lf 5756068777307456864272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745223) (lf 1008905279020531764) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 114359611818032) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 878285499884830736) (lf 140750642249776) (lf 6198790635083801870468)) (node (lf 1053937981793255562) (lf 8265096187314162008080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510223433) (lf 1107970729612066824) (lf 6510223433) (lf 6510223433)) (node (lf 17248919785) (lf 140751448268880) (lf 17248919785) (lf 17248919785))) (node (node (lf 44533509398537) (lf 783712101566103580) (lf 44533509398537) (lf 44533509398537)) (node (lf 6936804533563976614036) (lf 8264852999531353325596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 10403086356) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913527000) (lf 7305739390291907379208) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10256777027746147745798) (lf 878307492130979886) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 963857187447832606) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 13959299099) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 8560172033800502018062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 127555697705016) (lf 4630683653)) (node (lf 352291) (lf 702640711539064848) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 8265105220901695832128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 1130533261190987832) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 864770297789153296) (lf 1153035866164822072) (lf 42333143965709)) (node (lf 61026184060943) (lf 711652308840333336) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 85221546786828) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 140754334613612) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1130522263658627092) (lf 1777753) (lf 1777753)) (node (lf 25636487230) (lf 1153040260990173192) (lf 25636487230) (lf 25636487230))) (node (node (lf 14429642887) (lf 107214463893556) (lf 14429642887) (lf 14429642887)) (node (lf 175926223028280) (lf 918833291304992820) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345441489) (lf 16846340214) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506479) (lf 108861583835156) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 134153707094086) (lf 4764803079)) (node (lf 1026919682161262724) (lf 864783497096069136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531337228) (lf 138001997414427) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638257833) (lf 1071964473856475204) (lf 15638257833) (lf 15638257833))) (node (node (lf 918820095555379332) (lf 734172511369134104) (lf 1153035867104346182) (lf 918820095555379332)) (node (lf 3288719377) (lf 7527055291976643887128) (lf 3288719377) (lf 3288719377)) (node (lf 12544308436063486623764) (lf 1130534357749841932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 134705544077493) (lf 8559928836122088685576) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 954849988058570782) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 7896125283639350624284) (lf 12416622761) (lf 12416622761)) (node (lf 15101272279) (lf 1130511268676403222) (lf 15101272279) (lf 15101272279)) (node (lf 3482023) (lf 129751768203276) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028832560971784) (lf 954868679756505152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 963886879764824148) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 1153040261795479572) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 107763145932836) (lf 548871)) (node (lf 1286299) (lf 954875276826345539) (lf 1286299) (lf 1286299)) (node (lf 126458200121538) (lf 8265060175009817395246) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3359103) (lf 972867685371478052) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 7527136352371890192400) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449747471) (lf 1130512367248523272) (lf 7449747471) (lf 7449747471)) (node (lf 7449960495) (lf 1130538759688732742) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206245908614) (lf 954846689523949592) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 972862741193359374) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577798329) (lf 127552476479496) (lf 16577798329) (lf 16577798329))) (node (node (lf 117110136283269) (lf 116561320149076) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 810734799177547806) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 16845684774) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 101164599672846) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3424599) (lf 13153894448) (lf 1335443)) (node (lf 1288046537603203086) (lf 6641512492847125954576) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 57729796874309) (lf 7896161325630509187124) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 127553751547952) (lf 7986815079) (lf 7986815079))) (node (node (lf 756688309946753158) (lf 734173610343907344) (lf 140750776483888) (lf 756688309946753158)) (node (lf 7315218445) (lf 6420169582758764707864) (lf 7315218445) (lf 7315218445)) (node (lf 44535388905489) (lf 698136016963354636) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153052362330144976) (lf 1130533263338471512) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10035389090457605750792) (lf 878300893853155356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857884217955877012) (lf 92369446305820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 747682760227078164) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760108089528) (lf 7969876220142187741192) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 87421443301511) (lf 918829986596020270) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 8265060166213724373022) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 14496784472) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1153035863346249742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 108864805060676) (lf 11074084997)) (node (lf 1400995) (lf 8264843985735028801552) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 963886874261880904) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 140754334187576) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 107212047974416) (lf 7969885260326791331908) (lf 86321394720907)) (node (lf 91277957943849737030778894) (lf 8264852997332330070040) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 1130538762373087342) (lf 7852679253) (lf 7852679253))) (node (node (lf 5570224147) (lf 783713199668355102) (lf 5570224147) (lf 5570224147)) (node (lf 12416622761) (lf 7896017197248293535772) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 1071941933398343700) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 78074720927756) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620231151800) (lf 105564391145536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 747687708499165220) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277107) (lf 134150351650836) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 127557308317776) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 963862688898400272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 698136016694919176) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080514063) (lf 92369916723224) (lf 1153049061244076102) (lf 2080514063)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 140754333827084) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 6789068426640514777096) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 963859941058854942) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526425) (lf 8265105201110486532124) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493337) (lf 936833944711200790) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 936825693676109836) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 963877535526600768) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 810743595270570030) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1130534359360454692) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 118757322850326) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 129753378816036) (lf 1106053)) (node (lf 1286173) (lf 1008918479804039244) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 864790089333997620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1107976778201088038) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143287027277828) (lf 3473791) (lf 8707836070477622345764) (lf 9740205143287027277828)) (node (lf 1044936279962468516) (lf 918813493921644560) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1504262754050588742) (lf 1130522262853320712) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16040911023) (lf 1130522267685158992) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 756691609286066204) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1130533258372415502) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985273) (lf 1153011673687425032) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822230218758660702340) (lf 123156577935456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1400987) (lf 8264952079822667284510) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 12349300792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 118756785979406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3293529) (lf 15570108464) (lf 872488965)) (node (lf 105014031999119) (lf 7822104113566684741648) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 954868679756546112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 138005084799024) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 107213659176976) (lf 1062968266563715120) (lf 13624254603)) (node (lf 7315169293) (lf 7526974227183351070744) (lf 7315169293) (lf 7315169293)) (node (lf 123709085556881) (lf 698140415009931276) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753462165712) (lf 1130533264412213352) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114908697059465) (lf 85766739353628) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577405079) (lf 1008898685977493532) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068487) (lf 1130504671472320532) (lf 135804653068487) (lf 135804653068487)) (node (lf 25502318700) (lf 7674737322161552801800) (lf 25502318700) (lf 25502318700))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575599) (lf 810743601713020974) (lf 12953575599) (lf 12953575599)) (node (lf 23623114832) (lf 15838576667) (lf 23623114832) (lf 23623114832)) (node (lf 3326247) (lf 82473304375316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 129755526299716) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 7084261372214724771856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 936856480001851419) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 954842291477438480) (lf 8560226106682844512324) (lf 112709673787525)) (node (lf 131403384938639) (lf 92369177870360) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 936833944040112140) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852433461) (lf 7231754255613330292744) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 810734798842003486) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 7822284264148849655836) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 10403102742) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846103) (lf 1008905279020490804) (lf 48932092846103) (lf 48932092846103)) (node (lf 140750441906360) (lf 1008911880922333248) (lf 140750441906360) (lf 140750441906360)) (node (lf 827459) (lf 828752501791981604) (lf 827459) (lf 827459)) (node (lf 3277113) (lf 7305793440084505690132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3309943) (lf 127557845188696) (lf 10134560903)) (node (lf 127005338443943) (lf 783705504831881232) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629957) (lf 10402988040) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 810737553325326360) (lf 8781623070961850581072) (lf 3154370575)) (node (lf 16308936883) (lf 8264952076524132401176) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 10403037198) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 7969660047360073564168) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1008913529518686238) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 92369580523550) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1044920335768289302) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 7969930265536739541004) (lf 3408145) (lf 3408145))) (node (node (lf 119307280490633) (lf 112155286896675) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 972859988790083606) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 101166210285606) (lf 1597573)) (node (lf 103914386137229) (lf 1008922877850550356) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 107762541953072) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 107214061027363) (lf 1153040263003439142) (lf 84122371432581)) (node (lf 1044936279962452104) (lf 7822338300747308433424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 16040960209) (lf 1071971070926241872) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398543) (lf 92369916755996) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025317) (lf 711654507863588892) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 140754333843470) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248887001) (lf 936823494652854280) (lf 17248887001) (lf 17248887001))) (node (node (lf 17044108140563) (lf 810743601377476654) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559221) (lf 7896071241543333707806) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 17181032462) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 107764488110136) (lf 1409392645)) (node (lf 999903581552459918) (lf 756690508969115664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745161) (lf 7896125303430559924288) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 891813891691561016) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263563) (lf 810737552788455440) (lf 8560172056890246201400) (lf 1946263563)) (node (lf 1351139264657915916) (lf 756691609017630744) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1728595) (lf 738675560435449868) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1108013062084804712) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 954852741669879836) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974287270038) (lf 7527055294175667142684) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 1130512368053829652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986864191) (lf 7969930263337716285448) (lf 7986864191) (lf 7986864191))) (node (node (lf 14429642899) (lf 864790088998453300) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 963865989043896366) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 16846274670) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 91269397528596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3178857) (lf 114362497499206) (lf 1105927)) (node (lf 810740302977712260) (lf 7895918111459421437968) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 137998641618964) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621353597059760200) (lf 1130522266879852612) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7526974222789667537028) (lf 963849490866397200) (lf 1153049061109858372) (lf 7526974222789667537028)) (node (lf 1071961176664260750) (lf 1008898685709058072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 1152998479547695112) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465171) (lf 107212987498526) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515673) (lf 954848888547246108) (lf 1515673) (lf 1515673)) (node (lf 12691792317210438467608) (lf 747682760361295894) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 918839882200645667) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 123156577386568) (lf 614467) (lf 614467)) (node (lf 942115) (lf 891802896575283236) (lf 942115) (lf 942115)) (node (lf 3522875) (lf 7969885233938512265236) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 17181769832) (lf 11208351879)) (node (lf 15503581351) (lf 8264925050528321617936) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 747682759421771784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1130522267014070342) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387271) (lf 878307490654584856) (lf 1153055658985029712) (lf 96216999387271)) (node (lf 1482805) (lf 7896071238244798824472) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 7969669054559328321544) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516339658901) (lf 105564391079971) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 6641611579735509680158) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130534358420930582) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 1153040261258608652) (lf 3195157) (lf 3195157))) (node (node (lf 972861642219094152) (lf 116559171977288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276964839618) (lf 7896071250339426730030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 8560117995003019984918) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 91270471270436) (lf 286725)) (node (lf 1269787) (lf 123151745351747) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1008901980485648430) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149))) (node (node (lf 7305658333200028598407) (lf 3473789) (lf 135256305746036) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7896017190651223769104) (lf 101716168335497) (lf 101716168335497)) (node (lf 7449747531) (lf 882790748243132424) (lf 7449747531) (lf 7449747531)) (node (lf 130307833233612) (lf 1130534361642156102) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 711647915559436422) (lf 918817891968114712) (lf 1153055660864077932) (lf 711647915559436422)) (node (lf 64324987412517) (lf 1008889885857742872) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1130512367651176462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001689) (lf 108860778528776) (lf 17249001689) (lf 17249001689))) (node (node (lf 99516339626117) (lf 112161461657676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 90169483231246) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3473749) (lf 134151559610406) (lf 1204363)) (node (lf 990895282651873420) (lf 5829855753602429288464) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964745) (lf 7822338320538517733428) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 138002668585008) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 684626317392527492) (lf 734172510832263184) (lf 936857579513495600) (lf 684626317392527492)) (node (lf 3288686605) (lf 8265105194513416765456) (lf 3288686605) (lf 3288686605)) (node (lf 5436416017) (lf 1130538755527983112) (lf 5436416017) (lf 5436416017)) (node (lf 15906709713) (lf 140754334384208) (lf 15906709713) (lf 15906709713))) (node (node (lf 10035244958226898321416) (lf 878297595318222876) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759972) (lf 783718704608559132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 16845537300) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913526968) (lf 7969822176946659196936) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 87421443301523) (lf 95668450951214) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592303) (lf 1008893184392626206) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 13959913552) (lf 15101321375) (lf 15101321375)) (node (lf 3260709) (lf 7969885230639977381902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 129754720993336) (lf 4630814725)) (node (lf 417827) (lf 7526974222785304559632) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 954875276826345544) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1130534360702631992) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167521805) (lf 878307490117713936) (lf 8707908139066776682552) (lf 5167521805)) (node (lf 61026049777679) (lf 7526983234382605828120) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 137998104920076) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1099009161364930670) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 1008892084880957468) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 810733699665920028) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348821) (lf 1044920335634071572) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652350) (lf 1153049057083326472) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7895918115861830975622) (lf 918833290969448500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926223028272) (lf 954862088324022324) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 2097179) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 118757188632596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 135253218738246) (lf 1543626759)) (node (lf 1368103) (lf 92368640999440) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 138005084799003) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908965) (lf 1130534361507938372) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 702645109250031640) (lf 8560262136579375169606) (lf 1171471)) (node (lf 35737416622097) (lf 7822203197156533583896) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308434414017740820) (lf 1098963530625744908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1103514964915290292) (lf 1152999579059339272) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 954852741804097566) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 8265060165114212745244) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 891795194289283094) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 134149814779916) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 1008922876038611028) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130531060825522212) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 1153055654958497812) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 108862657576996) (lf 286739)) (node (lf 1302683) (lf 963882476215304259) (lf 1302683) (lf 1302683)) (node (lf 117661100425350) (lf 7896161322331974303790) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205138888510980100) (lf 3383707) (lf 140748494602276) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 7822284257551779889168) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449698375) (lf 936833943771676680) (lf 7449698375) (lf 7449698375)) (node (lf 909415) (lf 140750776483867) (lf 909415) (lf 909415))) (node (node (lf 783713206178758790) (lf 963853888912908312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 7896161310237346398232) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254355) (lf 1130522263255973902) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577667257) (lf 129751499767816) (lf 16577667257) (lf 16577667257))) (node (node (lf 6641530511650192507012) (lf 117659019796566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466539) (lf 7527082316872943042590) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 393243) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 107761669537806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3473751) (lf 13288128560) (lf 1597587)) (node (lf 1288063580369010710) (lf 7084234350616960499728) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 138004279394352) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309946753156) (lf 711647910458277904) (lf 972891874627551280) (lf 756688309946753156)) (node (lf 3288637453) (lf 6641530511643681980440) (lf 3288637453) (lf 3288637453)) (node (lf 53331750395921) (lf 1130481581190922252) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753462198504) (lf 1130534362850115672) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10035389090457605734408) (lf 864780749122306076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424645268) (lf 918826693429919772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1130494775867523092) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153055660596461752) (lf 8560172030501967134728) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10671562903) (lf 954858784151855150) (lf 10671562903) (lf 10671562903)) (node (lf 516143) (lf 7896161313535881281566) (lf 516143) (lf 516143)) (node (lf 193520556769360) (lf 16846094424) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 8560262105793049591822) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 114362363281476) (lf 13221568645)) (node (lf 1466531) (lf 756691608480759824) (lf 1466531) (lf 1466531)) (node (lf 1053954476615417994) (lf 1008922871206674504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 891820483057057819) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 918813493921603600) (lf 8560181070686570725444) (lf 112709673787531)) (node (lf 96218744414351) (lf 783718704340123672) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 140754334629998) (lf 7852679221) (lf 7852679221))) (node (node (lf 10134659219) (lf 783715955963707422) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 1130534358286712852) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 81373255860236) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346069) (lf 963869282075574307) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231151800) (lf 918839888374759488) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 1130494776941264932) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 17181081620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3162487) (lf 129756331606096) (lf 4764917767)) (node (lf 1324114368157466630) (lf 1008898685172187152) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 1130481580922486792) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 92369177829400) (lf 1153051260267364422) (lf 3154255887)) (node (lf 11289920812058490978322) (lf 810731500642664472) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 117112149942421) (lf 698139315632504846) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684411689229664342) (lf 7231790284410349322248) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 86321931657363) (lf 963857187447791646) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416524441) (lf 783718704742776862) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1130517865746268182) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 972854491231944716) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 1008911880586788928) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412128261) (lf 7527082325669036064814) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 134150485868566) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 134151425392676) (lf 1138821)) (node (lf 1279038238836817932) (lf 963886874261880899) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3506559) (lf 1153040262869221412) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 954842291477479440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1504246260973486094) (lf 1044920334828765192) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 131407344877742) (lf 1044949473161969744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 6420178592157042720796) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 1071941932995690510) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580633) (lf 1153012773199069192) (lf 16443580633) (lf 16443580633))) (node (node (lf 7822230220957683957892) (lf 123156577386563) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056363) (lf 864777994706092062) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 16845832248) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 127552879132686) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 15838576688) (lf 1409359877)) (node (lf 855771350710796430) (lf 7895891089861657165840) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333810761) (lf 963875879145504832) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 17181925424) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 783705503086960656) (lf 1108004263508508720) (lf 13624270987)) (node (lf 1351106279309082636) (lf 7822122132363240767512) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14027432081) (lf 1130485979237498892) (lf 14027432081) (lf 14027432081)) (node (lf 140753327947984) (lf 1071984265065775208) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114908697043081) (lf 107212853280796) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577257623) (lf 6641611578635998052380) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 882790749048438804) (lf 135804116066455) (lf 135804116066455)) (node (lf 3113076) (lf 7969885227341442498568) (lf 3113076) (lf 3113076))) (node (node (lf 14429659287) (lf 1008901980485607470) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 864786797241565230) (lf 12953575583) (lf 12953575583)) (node (lf 193520556769360) (lf 15838961772) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375405) (lf 6789077440436839301140) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 130855037943876) (lf 11074183301)) (node (lf 99517145063557) (lf 711647910793822224) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 8265105227498765598796) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 936856485035114564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479126669) (lf 954870333050617872) (lf 1153035866970128452) (lf 112710479126669)) (node (lf 855780147877691534) (lf 918826693161484312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1130517865075179532) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724904574675183108148) (lf 7305541231908302716936) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 7896071240443822080028) (lf 1581241) (lf 1581241)) (node (lf 48933972287513) (lf 16845553686) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 9395634188) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 1008913530995081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 112161460944968) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 1130504672546062372) (lf 827427) (lf 827427)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 17181638744) (lf 11208302727)) (node (lf 11342766215) (lf 7527055287578597376016) (lf 11342766215) (lf 11342766215)) (node (lf 130305886822541) (lf 16845438984) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 936857584546742342) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 810731500307120152) (lf 1153040265822011472) (lf 87420906365067)) (node (lf 1466515) (lf 864774696171208728) (lf 1466515) (lf 1466515)) (node (lf 134704738771093) (lf 16845488142) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023655) (lf 1153002877594271752) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670547) (lf 95668787241006) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 918826693564137502) (lf 417835) (lf 417835)) (node (lf 190221015138330) (lf 1130531059885998102) (lf 190221015138330) (lf 190221015138330)) (node (lf 3457297) (lf 8707800028486463782924) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007061) (lf 112161125400648) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115941660810297348) (lf 864786790799114286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 7305739397988488773654) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 107763280150566) (lf 1138823)) (node (lf 121506572181645) (lf 1008923970718318627) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852103) (lf 918833285130944564) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 138001863180336) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 123158389325859) (lf 891820483057057840) (lf 92918464454789)) (node (lf 385067) (lf 7896125277042280857616) (lf 385067) (lf 385067)) (node (lf 5436448841) (lf 1130534357481406472) (lf 5436448841) (lf 5436448841)) (node (lf 17248936169) (lf 1130534362313244752) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175837705) (lf 92369446264860) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025301) (lf 7526983236581629083676) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 698140415546802196) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248886969) (lf 972852292208689160) (lf 17248886969) (lf 17248886969))) (node (node (lf 17044108140551) (lf 864786790262095907) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953559197) (lf 8265006123018195828766) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 13288128539) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 972855590743572494) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 108863999754296) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 6420169578360718196752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 8265060184905422045248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1130512370469748792) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 810727102260609040) (lf 1153029269094957112) (lf 42333143932939)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 7986896979) (lf 140754334580840) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358941237388) (lf 954848888547205148) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107986675349635222) (lf 7822203199355556839452) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 936833944576983060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636552814) (lf 8560226073697495678984) (lf 25636552814) (lf 25636552814))) (node (node (lf 10671546503) (lf 878307492533633076) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 1008901985317683246) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 16375513115) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359023) (lf 9932505108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 118760544075846) (lf 1006706695)) (node (lf 1026919682362613922) (lf 8264852992934283558928) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12248998395249496195084) (lf 2056219) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 197919140266056) (lf 1044942876092203076) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 918813498284261508) (lf 963877532305375248) (lf 1153051260133146692) (lf 918813498284261508)) (node (lf 1071961176664227982) (lf 6641611576436974796824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 78074452492296) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 918823944785068062) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288703129) (lf 963856087936204828) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 85222217875478) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 114358605185036) (lf 3350935) (lf 3350935))) (node (node (lf 10330573011789929414664) (lf 918839882200670272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 680003) (lf 954875282463555660) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1153035863748902932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 134156257230956) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893029) (lf 1044943975603830854) (lf 893029) (lf 893029))) (node (node (lf 96217938927759) (lf 89620398800920) (lf 1153049062452035672) (lf 96217938927759)) (node (lf 31339638579237) (lf 8265006119719660945432) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 85221681004558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 90169080578056) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525703317) (lf 105564391891008) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1098963531296833558) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 1153051256375050252) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667668) (lf 116553870278723) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 954875284410613892) (lf 8265006131814288850990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 936839992360697894) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7969885235038023893014) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 11006246948) (lf 548869)) (node (lf 237595) (lf 123158389325896) (lf 237595) (lf 237595)) (node (lf 5839069255) (lf 7822338317239982850094) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122313) (lf 3506557) (lf 17181868148) (lf 1122313)) (node (lf 128104447402121) (lf 8264952072126085890064) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747527) (lf 1130511267736879112) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 1098987171132375110) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 918841536568459288) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412501) (lf 7822338305145354944536) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834291348) (lf 936833944174329870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001657) (lf 114358336749576) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525670533) (lf 112163273637964) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 16845668388) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3359063) (lf 17181229094) (lf 1335435)) (node (lf 8117414155484147122316) (lf 756688309945827344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 7896125296833490157620) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 118757658394672) (lf 1892455) (lf 1892455))) (node (node (lf 756683911430455428) (lf 702640711203520528) (lf 972886377069330480) (lf 756683911430455428)) (node (lf 7315267627) (lf 5829873772398985314328) (lf 7315267627) (lf 7315267627)) (node (lf 6510223377) (lf 140746615382024) (lf 6510223377) (lf 6510223377)) (node (lf 17248919761) (lf 1044953871208480856) (lf 17248919761) (lf 17248919761))) (node (node (lf 10035389073414974177288) (lf 810737553593761820) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 810740302372831260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 738675560972320788) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153056760913395896) (lf 7305793433487435923464) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10268893331) (lf 918829986595848227) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 7822338308443889827870) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 16846028880) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 8560181040999756775438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 134152767569976) (lf 9463472261)) (node (lf 1351843) (lf 7822122127965194256400) (lf 1351843) (lf 1351843)) (node (lf 630859) (lf 963882476215304264) (lf 630859) (lf 630859)) (node (lf 16040911047) (lf 1130537659237564472) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932933) (lf 89619861930000) (lf 1153049060304551992) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 7822131139562495524888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 828747552983023628) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 3422724115) (lf 3422724115)) (node (lf 171527639564312) (lf 7527082315773431414812) (lf 171527639564312) (lf 171527639564312)) (node (lf 48934106603593) (lf 1130531059751780372) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105569) (lf 1153051256106614792) (lf 2105569) (lf 2105569))) (node (node (lf 1253401) (lf 918833285130903604) (lf 1253401) (lf 1253401)) (node (lf 175926222979120) (lf 963869287578779700) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714764496) (lf 2097307) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162419) (lf 127553281785876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 17181491270) (lf 2617368583)) (node (lf 1324083581831888902) (lf 918826692624613392) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912724082829) (lf 698134917183275016) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 1098986071620747332) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204103) (lf 878287699444989976) (lf 8781623065464292442182) (lf 17043571204103)) (node (lf 4362477585) (lf 7895990173451506008088) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 1130537656284774412) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 5534689829625983565832) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 954849988058832926) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 7896161312436369653788) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384921) (lf 891797948437413910) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 17181016076) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 963875879145439267) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 1008923975550238806) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 101165136543766) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 114360215797796) (lf 548883)) (node (lf 1269907) (lf 1008918477656555596) (lf 1269907) (lf 1269907)) (node (lf 126457193447558) (lf 8265096203806836424750) (lf 126457193447558) (lf 126457193447558)) (node (lf 6778560549) (lf 1098969578946330662) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143286557491204) (lf 3408255) (lf 1153029267752779812) (lf 9740205143286557491204)) (node (lf 128105521160329) (lf 7896071233846752313360) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449698319) (lf 1130517864806744072) (lf 7449698319) (lf 7449698319)) (node (lf 909359) (lf 140754334302278) (lf 909359) (lf 909359))) (node (node (lf 1187857) (lf 963877532842246168) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 8265096191712208519192) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1044920335231418382) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985321) (lf 134149546344456) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822122132367603810436) (lf 117660831776854) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466523) (lf 7822230222052832739358) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1269808) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 108861181181966) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 13959299120) (lf 7158066364012550996100)) (node (lf 1288063580369010702) (lf 684626313029550096) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 57730333745221) (lf 8265105214304626065460) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 138004547862576) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 1062963868517138480) (lf 1006739467)) (node (lf 7315267621) (lf 7084252369413516525592) (lf 7315267621) (lf 7315267621)) (node (lf 53331750363153) (lf 698139315498287116) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723298000) (lf 1130537661385048152) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 79724190736521) (lf 864776894858919964) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416508055) (lf 954855490448949276) (lf 12416508055) (lf 12416508055)) (node (lf 135804116164807) (lf 137998641790996) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 8707745983091911983112) (lf 2056435) (lf 2056435))) (node (node (lf 118208171548823) (lf 963865983540813870) (lf 118208171548823) (lf 118208171548823)) (node (lf 516127) (lf 8265096195010743402526) (lf 516127) (lf 516127)) (node (lf 193520556769360) (lf 15570526312) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 8781623034677966864398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 118760409858116) (lf 10000375941)) (node (lf 1351717) (lf 6420178585559972954128) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1008923970718318664) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 891820488761327684) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 918841536031588368) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 131403384971431) (lf 810740302104395800) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 891797947766325260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564565) (lf 5460866824533992112136) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 810734797835231262) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 864776895194464284) (lf 1515701) (lf 1515701)) (node (lf 48934106505241) (lf 1130537656821645332) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 82472767504396) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 963869282075697204) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922748) (lf 954868685393788992) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214430691536) (lf 90170355744804) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178809) (lf 7305739396888977145876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3211639) (lf 130855843250256) (lf 4765048839)) (node (lf 11745435815) (lf 6641611572038928285712) (lf 11745435815) (lf 11745435815)) (node (lf 114912724033677) (lf 698139315229851656) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 140750642249755) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497675) (lf 783709901133471768) (lf 1153052359779008582) (lf 2080497675)) (node (lf 1482931) (lf 7527082313574408159256) (lf 1482931) (lf 1482931)) (node (lf 121510599237781) (lf 698140415144149006) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880279) (lf 7305577260705321746440) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 963877533244899358) (lf 99516071190675) (lf 99516071190675)) (node (lf 516147) (lf 810740302507048990) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 972862741730230294) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 1153029266142167052) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 1008911876090257472) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681115943860034904130) (lf 7822230230848925761582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 135249997512726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 17181212708) (lf 1204357)) (node (lf 156132597514260) (lf 963886881576763476) (lf 156132597514260) (lf 156132597514260)) (node (lf 48933166964805) (lf 7822284277342989189172) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 140754334040102) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3539327) (lf 1153030367398641702) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 963849490866438160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1504262754050588686) (lf 1130531058946473992) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16040960233) (lf 1130531063778312272) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854089) (lf 711654507528044572) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447573) (lf 6641539521041959993372) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 1130534357884059662) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443580601) (lf 882780298319101960) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309060) (lf 123158389915744) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056347) (lf 7527136360068471586846) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 13153894427) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 129751902421006) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 16375513136) (lf 2483101701)) (node (lf 999886538786652302) (lf 8264825971336519286800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852041) (lf 1008911876090298432) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 882806692436803640) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 783715955024183312) (lf 140751984590896) (lf 7453250302387237781643)) (node (lf 1351139265060618276) (lf 7895909108658213191704) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 15101206673) (lf 10403020812) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 918820090991370268) (lf 79724123619464) (lf 79724123619464)) (node (lf 855785096216887446) (lf 7084333436405832597532) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 1130511268542185492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3113068) (lf 8560181037701221892104) (lf 3113068) (lf 3113068))) (node (node (lf 10671546515) (lf 1008913530592428078) (lf 10671546515) (lf 10671546515)) (node (lf 1564847) (lf 95668786495534) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 16846258284) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 7969669061156398088212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 134153572876356) (lf 13221666949)) (node (lf 125906229469349) (lf 7526983229984559317008) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162573) (lf 8265105231896812109908) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266084) (lf 1130517868833275972) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112710479093893) (lf 963849490866135056) (lf 8560262135479863541828) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 954855490180513816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 972862741059141644) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 7969624018563054534664) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 8265006121918684200988) (lf 12416524441) (lf 12416524441)) (node (lf 53332287234073) (lf 738675561106538518) (lf 53332287234073) (lf 53332287234073)) (node (lf 3285391) (lf 101164465455116) (lf 3285391) (lf 3285391))) (node (node (lf 48929945329673) (lf 105557948653632) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 116559507521608) (lf 565315) (lf 565315)) (node (lf 843843) (lf 882795697320525860) (lf 843843) (lf 843843)) (node (lf 3391803) (lf 7969876226739257507860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 129757942218856) (lf 13355786375)) (node (lf 15503532199) (lf 7822203192758487072784) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 738675560167014408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 1130517868967493702) (lf 7315742797) (lf 7315742797))) (node (node (lf 96216999387275) (lf 864780748853870616) (lf 1153049061915164752) (lf 96216999387275)) (node (lf 1990835) (lf 7527136356769936703512) (lf 1990835) (lf 1990835)) (node (lf 134705007206597) (lf 738675560569667598) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 82472499068936) (lf 2023639) (lf 2023639))) (node (node (lf 117110136283283) (lf 95668786454574) (lf 117110136283283) (lf 117110136283283)) (node (lf 352283) (lf 954855490583167006) (lf 352283) (lf 352283)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 1153035863212032012) (lf 3490065) (lf 3490065))) (node (node (lf 119309428007049) (lf 112155286896707) (lf 119309428007049) (lf 119309428007049)) (node (lf 125908377247941) (lf 7527136368864564609070) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 7674674279463350894614) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 108862791794726) (lf 1204359)) (node (lf 846763051944411276) (lf 1008923970718318659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874311) (lf 954862082686779444) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 108862053597232) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325701) (lf 734170311808974864) (lf 972885277557686320) (lf 92919001325701)) (node (lf 11745452171) (lf 8265060158517142978576) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1098963530357309448) (lf 6510223437) (lf 6510223437)) (node (lf 16040927441) (lf 1130537660848177232) (lf 16040927441) (lf 16040927441))) (node (node (lf 44531361882121) (lf 107213659275292) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 7822131141761518780444) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617969311018801217558) (lf 1130485979774369812) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17248755897) (lf 1044909887320358920) (lf 17248755897) (lf 17248755897))) (node (node (lf 47830836387863) (lf 864786796906020910) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 918821190503039006) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 13288824902) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7305793436785970806798) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 114361557975096) (lf 4630618117)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 7896161332227578953792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1130517868027969592) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957189) (lf 878300893047848976) (lf 8560181064089500958776) (lf 1140957189)) (node (lf 26941189316623) (lf 6641539518842936737816) (lf 26941189316623) (lf 26941189316623)) (node (lf 7718215763) (lf 747682759690207244) (lf 7718215763) (lf 7718215763)) (node (lf 7986896947) (lf 1130534364192292972) (lf 7986896947) (lf 7986896947))) (node (node (lf 114358941237384) (lf 954870333855924252) (lf 114358941237384) (lf 114358941237384)) (node (lf 1107989974287171734) (lf 7895990175650529263644) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 1130517865612050452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 1153035862943596552) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118208171532423) (lf 98966985834548) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047669808) (lf 864790095776448564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474265) (lf 16375832692) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408175) (lf 101165002326036) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 127556637229126) (lf 1543577607)) (node (lf 1026913085091496068) (lf 783718703803252752) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386380) (lf 138001057775643) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 197919140249672) (lf 1130531062973005892) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 918820095555379338) (lf 1008885487811190800) (lf 7969930297422576746566) (lf 918820095555379338)) (node (lf 8781505959233624260750) (lf 7084333434206809341976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1130533258238197772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 7231763262812585050120) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496389) (lf 918821190502998046) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526453) (lf 1008892084880998428) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 1130504671606538262) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 118756651761676) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560988180) (lf 918841539252813888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 963882481718313036) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 972867689868099620) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 8560262109091584475156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 135255768875116) (lf 11208417415)) (node (lf 101716168335525) (lf 810727102596153360) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854107422429315212) (lf 137997836484616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893005) (lf 1130531063107223622) (lf 893005) (lf 893005))) (node (node (lf 96217938911371) (lf 83567716098072) (lf 1153051261475323992) (lf 96217938911371)) (node (lf 31339638579221) (lf 918817891968155672) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 1130504671069667342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 9127198728) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516071190661) (lf 107215269986368) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 783713201413275678) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130537656955863062) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 81373390077966) (lf 3162391) (lf 3162391))) (node (node (lf 7969822186296669536392) (lf 116561319460936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026932878448541828) (lf 918829986596061230) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1130517866820010022) (lf 7315726437) (lf 7315726437)) (node (lf 3375433) (lf 1153035863883120662) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p40728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c2c9526d8bda17bc017526b87b248bc9299243a4861fea934c3e10c22499e029847507fd49962978592a4c7018c925526190f6214c2ee525f8dda4976434809390f221b2048c0910002024a92dc3d700720fd292ac3df24a949663c58796a38b0a841cc47efa38a1fba92bc0390a7d18e6120863904d9495602b8400a4a7090431d826ca39709040e791cb0121494615f826aa49f0af4086524d809e46b2925c3d90c6e143c204524985f60d1a431c8630f65491e18691af244d4916279818ea48721043d8523f8ff648fc32a52418b0611da294c5ff0cb5149629485250b2548fe4208860a47b1fd442d523b858209aa29fc3d70c16135c1fa453d8a7a160429f523980ae07e291bc08322e548d6261853aa46713641fa52318c3e13c48dd512b87be44aa431c7dd10c6195a917c6370a361022916d20b00c648ae430808f0edb21043b6441183da01cc054433f8c9601dc208433d867a0e1419f51b3847e46ca913c241244d48a600981c4a44f18bc035826c88170f84205478390ca1e0a912c07d081d0cb612a818b06530cb41be8328a44706bc2d3853aa44305f42ce8500a43f14ac205521da43a3efc0eb9040a43b07540ed8fc4a437421c80b830f1f9948667748f0f061e3bf290bc24700a2096a90ac3a72345484e0a6818ca42300940679132a41f03148d3867f0572483644287b990ce1ee23ddc7eb0f75482e316865aa4130a7416452078c46098a902c4ed0b25480e05880d884770e041bd85a5047548061db8336a3ff05340e251fd8e8e17328fdc8071102204a891d123059147e63ee8862a3ef05340c951f586d247ce3a480aca3e3062419351ef8162041a8f6c0b1020547ae05880dca3c705d48f151e98e9617328f3c3df0b2a165c20145cf86d202b22e6c5cf0aee17323edc3790fd61f6a8f2c3df0c3e100c2ce84fb2219478e2ce910c844b082c11251e18b4a171a8efc0b101b54776108820b01b5476e26286c6a3b302c408251d787660f228eac0210bf5474e1ec806f081147463d2886b90ca21aa8e7c2ef0731473612486490bf5472e13691c98fd21da28e3c1530a4a133a3d1c7a3238b21ec3b551c38cb209ac8e0c7e910b51f1643c87c4a37f391c1848d4ea37b137c43bc883104721dc41151bb87be0134200487f8bf61cbc362859287830e941e0475f90fe1d7c8dcc8450b610fce1eb83f28feb21e43fa51b780e60292361c72f0d8546d61eb860308560fca361c6c30b2546ce18486050082094a8d8c603085e196a8d7c3470f5621e43e751ad829a063a071c1af0b4e08f206fc0df002a038a896c3b92259468e8d185b0a35708241d580f3045d46a61d283c4a34f19fc39b51a58b66468e1e28521909621343f34239841a08e21e9c5510b590f4629082178ec21e620cbc2070b62136c10b41918322005c0cb40ad87a60dec1e840ab815a004c05551a180ae0ff28cfc4cb005a007c29d85390c96103a3a9c0110ea61d428cec0b308ce0372209c0810825466e2d991998e861e1e44588428a6b21dc3c3441387c214d43258412a32f18541fd44f780c6047427b902ca30b0f848c244f7823a018402d9173203113ae27584f70b254656314865ca327166c23e51918dc21ca28c7c2ef067120c68c487d08eaf00940e245598eae20c42ac47d390ca1f4a206c3e1081946361ef824700b200ba3bdc4c30b2511ce30d847307f5002600480010ef5345e68b8d150b25462e311805907fd1dee0b5877b0ab1462643d87a2881b14b420651878c8245fa8c2c52d0821460e0a783988f53053402a832103251d763ae87a8816f084405b518187c210328bfc3e1081d45f6323917b8c9e0b5a8b9c3e122e545e68aa8cfca2e30dfc16d4795a2e21e528bbc68705b545d624a91298ec61e6a40ad129102945ce327840e902312542d9881122e32234421516f830e05d4017516d82e2060401742238b3a088a8b5c59b09fd45a61f08412a2cf0f843278412a2b7082c8ad5165873a0f3a3f8c20b0fe120be44688108efb21943be477b905e1dea8b1c87b0fdd45864218827911a209a8afc78b10891d8e3b188148f6f22043db515da2362112415c827111a21f23b0c7611055456e2cf87f1873a08923d3c7f110821e9a417c87b105d456632d91578fde21ec42e5155841a084408247cd8f9a21dc44151538ee6221a8a8c88b10f90d761ae9112a29f0d041c682dea29b035c112514b849609341cc514980e2029c00a8104a28f01e40825145a2720f0a8a1c7e10f1722043c54777a2720f023b2c7650eed4506080823aa27f0f8c1f28592a27b12f4290513b82ae1b242805139a2361f8289bc39f02f6443289ac0f314a944ce1128221073e064a898c357040144be0c18202a25b08340d68238a257187c20048518f421fa643c87aa821703a47c441098212007408547678ece1fa23a7c74f10a21772891d1230e8544a64338892a24f02640d88200a24b0b24891c8930f83219c3e047bd911a1ef2890c14d005d447e106823aa23b130c280511b910221fa88cc7df222f22343ca5115912a1e76426879c91172234445511387360f22888c3c5221f222c44687de8f230e9410382e1078a03043f382190ee71d943c84129840e030410c81290f1622043b94223841605f4111510d8416088a885c207042d442610483a70459441e33983930b25) (q (ReplayFast.packedGroup 6 0x20c41a3477d8efa05aa9aec2c526b702348e4826aa6b3193c13e5357883e19629aac1ed236d4d4e22a8bd4a2b345641f9535180860c2411f534f80960a34208534d80d64a6a9a5c52d25954d264118834a677011420c933b047d4d1e17783b706754d162ef917ea687177c12f41a9835205529a0d2af0d5d4cfe15f8bb6a67b0a340259336a677462442e920a8ebb0114307933b06121fcc3ae823ea67713641fa533980ce0afc31782e8a66f185c12f53358c460982999ca97145e067c52a47f98c46097a2acc5590ff14cc6025825a8efb1df43d2532f809a029a996c34303f94cae27a8192a65305ec993c39f264b167c88652ab8c0a196a240c04507ea08fc26892aa88f711ec2bd8480a6471fa4929514d85a64532990c02f036e040a960d2c125414c7e1dc833a89df21748b184a1236913a627784e8a52f01b494b531d86a60f2298dc5b126331f6442253178c9a09f298ac2f723b54c4e15085faa61b07cc9865311876a0f3a987c45323694c36268818ea6171e2c885530986fe0892983c81b0f114c161d983cca607458c980c85d0cb94bfe430865ca5fb458c42e91b0a5f705dc0aa52f98c02196a950c03f25414bde30583f4a5eb2b4c5ec819f16e54bce3018870a5e30134977c61507fd4bb62c185caa5d71fa413352e9873a4432973c3b504694b961788154a5c70a1c03a80a6a5c3092401792df85ea055296ec59f04414b6e26e8c44a5b3166c96bc4ff0b1211e296ac5830b8d4b4e3cf8574a5a30d6c19e465f87fe0ff430f85008cbb197c2e8865ca59f169411b52cd828a00ec057875289f713ec89552cb80ee4602446c07711194b262518a6ca58f112c05b52c59bb637742c952c389462de28a7c3b7229d4b068ab92baa57f4aec301804310ba458c1fa529580ce4a5295ec62f04d54aee3018658a573191c8b452b5854a0bfc3e452a188aa46d2935c72d0d821caa928c6010cbd490e30d83fea467032c017522f8b4a447a916c74b0159470e2cc8220a29b192413e51418c06482a899c5ff0cad441e3be8010911b19048b446c3a27e1b0a440c07122fd21ee213922c90f3082c89948718c5e470a433c62f0cb918e6317863890cb0834950485980de490a42bc731220d21561ef92b4909b017494a484b80c24942420c06f24d520fe1ec922e845f082411742538b3e453211fc23f04a508661038218842b081c10a43ef87ae0fba1f8c3d707e108c61048230845b0824116422b841208aa133c24104cd10261ec840884d709041354269848209a241ec3bb22811fae21792328f3f1fac3cf47938fd61e4a3bcc7eb0ef120664268818901b213442547dd909a20323adc7dd0eb51dbe3ee876e8faf21043eb475990821d62419c84110651fee42087fa9017219c405480390ce200a3bac8670ee91f6644087d88f9322043e448079102201a40dc88d10351f2e43287ca8eab21943aa483b90ca21c2176c87b05d91f1e43c87c68bbb21642ee483990ae177241bc8550bb915d641f8574906b20e42ba481d907615d240dc8350ae9206641e85748fb320dc2ba44c1903a13023ebc81b09811f2e40c84c086f31f641bc47c98fae0de2176c7c905d91f1e3e382ec8eab1f2c17640118eaa00423acc75900211d6e3ad8010a4eb082c93a52b78c8e102a929c06f24a5498e2129262a44b0f849125207848e481a8edc72f23b5471e1f291c681c7083407151a187be4682206c081081911ce1ef8472a32f0f7c8cb5185810246120aac20f02a91b1e39786c68547092c151427d849209f2226c3e30899087e105821e8443082c11042278416089a131c24704c50986123826084bb091c12e425f848e097a1fec3df07f9100e1ef84028ce71cc433944cf87ca133a12dc24704b508de1068236847b083411e4235841a08d21ffc3df07fd0fee1ef83faa3170f7c8c552b588de0ffa959c38d070e0ce2956c1a5005d4a9621792a484db18bc12091c104d921b637b87288ea315d41bc92ad1079176e42e885b10f621e43a8886d0022176c3765233808648ca958c077255f191c8bf433f87c214ac19f43178c360c5a956c84d0fb14aae17d81928f671f743d952a98af214da8e1c2410582470a953c04d08214a9602191b122ae48ca31cc6392383470432d52a3802a041a950c3b9046948462cf9210a43f192c90f529f908a20864408820a4670f5c3019232a53b450c1df529787b24a5a361c6c30b26054c26752058106459a27cc4f924090fd61eb83f4a537090413652998222023294bc511081148ee120923aa52b18bc92852938166164a948c6030c521962947c11d01194a36300920aa517455c90551f98ede47e432c5289a3f21dba940c1f125014a1e8e4808aa4cb14cc93244e989d2164a429c59b0a011e16320840f87c201dc207400d8c6219ac376886f10ea21ec3ee88530f0a177400681a2a50b182c26e86d485d30904174528383e64a0602480a8a4ab185427992548fab22343ea8378a4a3090492852438a22490a93fc7dd0f09490e1ec863b2486494a93ec1f324f7012405252798dee0cf2283c1e50151140e28185790a0d49de37b853c88030f7c2005243a486102293ac59d04411f162c485830a6d1eae1c682d485d309ac17487c50f55499e1bf82d48eff21e43bf431787be499a189c31706260e62939c31d032149c60a281a2a4df) (ReplayFast.packedGroup 6 0x10646d75531856232daa97c0630422083408682d3197e18eca87552d865e38eaa95ce5d1bea0184317950eaa5354a473a84371cf154a621084251d21549e3f7808caa4b0844106952385a60432a90cd61065e38daa8fc1d50392374c1978d56aa3b4a240465271839249c2a8dc1590eb15466321827caa2f14ac19d5515aa2a0b0c15f8e0aaa2b16442c3857f0b1a33ec1608d16aa270844106810caa17083c108950aaa2310544fc550f842208340869155057a043c9ad550da3920232a85c25f048e179401755098d3e0a52a83c3a707855416031862d0a4f180c2935503842208340489351021e0414655550184ea0a622acc50f0ab2492aa7fc0c9043153f61378357053153ee0c1836103fd53e6349917ea9ef0db433481ff00aa0a6aa7ac6810d0617eaa79c49f019208649e79460a9e3451439b54ef8b4e1bdc0e0853aa9db092c12482d4a9d7167405a80b10b260e0c11254e9837206fc01754e7840e1f62a72c32108a1538e14f82daa9c30f7c1f18476a9ab0a7407694d4a9bf0ee42d381c1047153761dc81ad0469536e2d381af046d536624a87631059535e2d381af0471535617194d3875a1a3c89154d1877206f411a54cf84de480414c838d0d3a0b5aa66d4b92997457c2d854c9894e531ea5c94c5a2be16caa61c0eb094e08bc3ca85b48ef31de442754c181ae089aa5fc5890b0614eaa5ec22f29771e542d854958ac25252a5cc0c1043152de8698f3d08364382a5ac26f05b152ce05c80e5027952c62c1847d08f2015ca1d54af8da61ce443b94a68cdf19bc22654ad812e04faa55c563285152a62d185630b8d529e25e854909c54f269e49468a94b15a42e6549b85c2526aa51c0a10281528632987288ae717c437244518c42098a16ec57308a2138216cc2dd070e0b62a4fc17d24e951de1cf9476a93b502c8d3549b853a0ae2a4cc4bd1035525e137833ca92b05f427f549384de524695982d6a91f1d9c2ba548d8b3244daa45c8910e810b2634782c8a21f443c3a0548981aa0882a43c7470b91449634791250e8952161d982d6a9070a74171920ea903132c0aa547f87660e74a3ec36b0e960f32a3dc5790a755176a2e8882a8f30ebc3a1547782f6087aa3ac61d04bd50660ab9418a8e70ecc1ae53dda7ba1b4c3c9888928d145de072917684bb187412e547187364eca9e9c59527a551be13782d6a8db03548ad546b82ae138aa34c67f0e71519e13194658c421ca2a31c0a106da19a414d5461888e117aa2fc56f0b91517641184e2a8b709e4900545981360502a2bc6c90e6951561d48740a63b0ec498e54538ad250a2a28c4b32795513e3698734a89b111c40d544b87ce13f2a24c56f2851511e1778326a88b160c23e5443896e0502a20d1390e6950fe225847d287b11e4a1dc61b080150e640c8886a86f1ddc39a543583320cf2a19c275066d50c689c8736a85f1404a16c58908f950ae3ee845aa8531d1ca095427888e116aa12c1830a010c461888734a847187c1ff5421898e0552a0fc27901f60b52a0ec17b064d506e2618538a8331b2419354178e925032a0ac36b2459504e25b85cca823168c2b285c8a5ab4b5423e540f82ae0ca2a06c36b0159502e443880d0b5950260798230a25344a424b5407876250161aa83c8a80716948965401a41a0ada9ffc3b106aa0f329ebc3bb27ad4ff61d7874127f7445411753f98c96102a40bc0f30d1e125c40988170ec61f643cf8893046214643a253f3888e4fca9fbc68f0e854fd60b0910a8f9b496488543118f9a0c429f9c743102a125a9f8c74b27d94fbe0c4910ca7db0d7c05653eb903222529f4c82309bd4f9e2d185630b914f961d983cea7c71d2c9ec53e1860a0aea9e9c5a327a54f7e9e7845ca7bb03249edc16904294f662b493d4a7af03f491753d58b2a17229e9c55d0b914f4607e82daa79f202c3c753cd8dce1d023eec7dd110d4f2e2268592a7932214405845ea78f015c921511387620d2488953c586aa02b29e1c05504b54f061aa922ca77f0664373833aa77b09bc16a53bb8ec612529dcc5990fe14ede2cc8224a76b02048c053b387620d4c1e6479b8eea1e6a9d8c1e523fd4ebe025825e90634d8c1858830a6a3017408b808a8f4707549a887a301214cae0a681e9009e4caa3d3c04526c61e9c29f512180f244829d6c63b04d54eae2d3823889ef023c27b8090a75318bc95553a780fa4aba9d2c14114cd4bde26e92f6a74700e443d514d80f645329d0c62f0cb54e7e1ce83c8a73b18bc02e939b8ed24e663f4929a8f6b1f543da82b8a3f3188c8fc53978eda02329cac60d061e022c3d1823ea6e301549b844818c1e12029c9c5a7223d4e4609f80dea71f0154310832104c14e36414851ca717014c1fe53898c4601642015387a5fe02329c2c62d084e00dc9c1c6050a4d4e061518398a6ff00e404752ff8eda4bfa94cc03300ba4a629bec14d0632064a8fcc0590801149e8fc808c8a47149c29185928efb1df411f537b8eda21848ca53798c064dca9bbc4f323414dd630a885489f7015c27d485580a621529b9c3f507e612f422f880b103948ee31a923aa6e30a2c30b936f863209829b6c083230d212e31a884aa6c70c2c9b1536b8102461a9b4c44f26cf183c1f953658c8248929aec635006604449ae53638c1a08fa9b0c4490ce54d7e177833a9063))) (q (ReplayFast.packedGroup 6 0x377c981808c8ea71644107820b0afe084466d8c951d2a39f4019930308420f640319505055a378c123918d08f239745ac89f313f202ec01780551a8a0fc43b5808c87e3458c3a9815d07e15416107821108aa39748c69503855a378a6a0c1e7230e36ba698cd4103b634c2a72c69719c14a1e04691c9247549c603092872475487e74d842d1cc539c609b8a5e9bbf079ca9d8dae83eb083c1058055063207d40c64dd39c1637e42488cfa9b270b5ca894d57806600e46654d279a4e109420d8e589a4f393c2188e78990b00dc0198cba8bb70154a7241e7aa62176c34d81e698cf4abc6338433084e364a633cc89083232120f3c1e71b1e083c1088c8d231a319c108820f03ce32348c68d271b1d176e0f3820f0422176c6ab918d191b323421984391ca93236646842b1909355e2ed81e71b1e319c693c4391947334c638c2ad201d31bea9a8d3c8bb7079c6c795310bb631bc21d8433084e31c466b8cbb1996333c01b861b08da4f1c1fd917b195e13c46e98cab19ca01749ca81c70392554a638d5031b72324463882ad1bbd32461568dd698e30e041c7861b2a9611b402b83fb09e20cac63882ad1a4d31c61c9838922f60b6c08e80330ca6082c1568cf7015e01741618c7701922fb4638816124e131de6ab8b2498e303240ad89a713561d4a637c5db1b1e319e63b8c668bb7079c1078211231a39c46338c9b190a18a420c842f191232448bd8c6b0422083c12383e1005e015463780af231a321401f860307ae487c2069181194631c42848065028a176c32b4e718422083c8c6953108661a9c738517b87260e24108820d021a45ec91252718ed6022a6bccd4b24e235e29bdc05d00be342c8c28cee9b274abc7274d57a2e60a5263dd54f1ac1079e6c78c7303ce54c4108820d1b264c0c9bd803318f6355ca81862d00c64e148078487091237a467b950f021a0b4c6e555038b22161c2bf858d2a393b2672793851bad355e01993030ca61644107857f042208348c684791aae393c72a84870912398c68095232a55355e0198d572a0a39d26abc2470066083c10582112542115496087f313f22f545ac862d0ede00bc12a84f700aa30740b08d3898f731cca988d8f03ce364c9bd80330b22083c105857f0b1a08441f08c7b1d220ab46ef8247231a00bc72c847900aa4a8422a84ff1a821fcc5ac8c4502c61dbc27b4c7baa62363c0f38c731b264dec1568d851b2654c46c78c7303ce4deca819303055a0f841078211048e4634017805518f6398c69a91950066217443091630eda13dca9a81c72a9e355a63dc3e1006631ec42e886122c61db4aa892a109ee54d40e3954f1ad531ee94892bb0c4e18ac63d8ec8aa074c0c97f9502aaa3083c1088247231a00bc02a8d3d254234d26abc20f0422355c6b5918d25423582a81c03309ee4a6404681c700c2017caa78d5b2a4a33ba9bdd30319ae4decaa88cbb006e4bfca81808d038e017caa95551a6f60f841078211048e18748c6802f199600c402a8caf2aa2540ca9a81c72aa7553c65955518ed61db48b1886125ee4a4495d8ce519c218ac317866d19d232fc36091cca6f7083c1088ccf29e618b4031918d199600e42935303824604746694d9398e6363c6c99303023a32da981d5310d36363c2c885870afe163498194f326f6547615692c4a6f700cc0319385011a4dec6f454f39976333c9c2c06327094c0ea98869b041e08448c693031996338466780392522018ca8e53038422083c8c694f31cc63a0c3169302a9e70844107918d0c523664981c033257621843b69273811a018c6cf4d9398e6079c6d595310d36363c33a8d9322aa363c1c98389071e0b6c6e98a6514e654543279167230a14ac19d835105c22a226e9c117023a32aa6c9c20d0726082c1c48211096e12d48bf864f05ae0434a8a8b39180a53cc5ff4d7d8282455264fc06f10e131ee295916883cf363c107821103ce31ec6338c85231a31de1568c7698f7363c63d8ccb0cba047401988610eda13dc04681db03a2018471b8d61065e37d263dcd8f041e082c108918d18f632ec30280370cba217443091890eda08fca8182fb038e07440eb8cb3195e320602b921298f70ab408e8211041e463497f803309ee02340ed81d100c2374c6ab832f1b95079e0f38d8e863b018c20441e7a5fe31ecaa893030072180c3f583f50a7e13446c981e7023a13dc04681c7063a01841058e0f24e634aa18ecc8103cf082c6578ce5063a06440e381e7011e017c6594c81841613dc0e381d119020cbc0c8831d1af932061978d1c98f755446338c81193e18ac3178ca3066231ea64fc03f0c06083c105865b254a2174637916307ea14fc15684d1193e31dc18e805503295546301820f0416554c32d92a510ba21848b1876d2aa2319c637803f055a0fd429f8c7709a2327c02a83210329554e980862f0c5a083c10891630fd61974430876d2aa2319c6448c7b18de0ab41248c7700aa0f8401755518072076c27b9502aa9f083c106852d0389373e30186051c3601646e7554d8c56196aaa5c61b2a9311b41ff554788564b02aa2c0632a87076c047526d841e0844936554199fa1244718553f892233f2a9bd5371c3d54f62f48684aa771a94a9855399c3e121c71155379c46122467e55319b1e54c46da553580be072404554f98c9253e413e55339b3e) (q (ReplayFast.packedGroup 6 0x3a9c6a2843329e637d46b081f5109a34d43d8876d2a6935166ab8d731c0a378c72e84311a893a9e68784331a01323604381e7010639c414c807d0102016c0098cbb2ac654bc6468d0f0872341a646c0871b6a3a9c21c8c8d087635ac6698dfd28763a4401982bf09e64bac69e87692a693a9e66d8d731c0a378c74a8033086e35169758ea70ed207d4a9a8d44aa5f01f4041805b2ace336c6878e051bc654ba8e4cd071bfa559415f91c8aacf01f4040808300b6559c67d8cef195600ccab0d5610119559e04195650ed21fa494a8d88aacb4a6465b556383ce01f404180811be233f47158cc31aba388c21c92992ac31da43f492269ce3079c03e8cbb010e39c471595610276557475155619986079c03e8cfd010637c402d8db52ac24d74aae8e30aac310ccaaf8e1a9ce3079c1c4807d0726020c16a8cbb010e5574a8a8e70aabf11b48c5555da20e36d2aadcdfd057e341aaacc49109123ad434d8e94aaaf1a6c711555580a251d28a0c0572281324664892c4aaa707940515303a2e64c0c2488e9aaaa311c48ee5549a2aa54ee09781e6aa67004c02381e68efb1834187877caa631c84193552fa3924a629a8c2bf039e4d448e4d1c904cd54ae029846f23b9548e09a8047014d547610782110492020c0175513839e02429c1c4390c5e4e0aa88c4891b3d149e64685271ca9542e7118e9b247637f2a82d1190785540e0a08108a9f338ac2138e1ea9e710cc21d8e58a9cb2edc0798b72a95f4c0c8b9535981064d629d2c7b90fc94c0e24592c189123a0a922c3310a7545ce2c885870afe16346838d17090e340a6b7c54f033e35ba8a0c20f04164912883c6991b8d3a8e1068a4d0b220e4c2c383890afe163416d8a5f01e633f46838d172a2a121c0418d0299ef53cc66d416ba20e05aa665c7d5108532ee0f38d8f196e044c08e8cf300e231ca651c06f04d90fc665183f1083210bc73c4ca39c9e39742118e5887e30fc473e41e7aa62079c3538dc6992337a42488cf69103186c02695488ea754cc6cc43f1882e3a9a0f3c1e711020fc4a9845db883245020f3c5910afe079c3a982491bbe11e46c7820f0416084465b81210bb60a1c1408c9107c200bc04e8d7d2a0610ac6c94c91aa0616442c3857f0b1a233c64892c10c5a5472467c41f0856393a2edcca30ea6220434381e70492377c13288cf1c9e12242ed48cf8422083c3a98249197600bc6c78881229a32dc09085910afe079c6ef847908aa04f44674cbb9946363c3a981e71102453465b804b055a33dc2448dda99471d4ca7c888183ce1d4c1248ddf1b1e083c10588811d460a141408ca322e632ec66d8ce11996331c022860508564a4442e916323120fd411f91b309a20bec6578049032945ce6c781e70ea63a8c1408ca322e64e944f94ea39b1e079c75187528bab1754727524f8bca17cc3424ea3a49e3a8c651524f8096542a762d50319b53a8e751917313e53a8e20293a52605364e6488cca91030e4c1c487530c86079c143827d05b622046a0cda51b3e326e2438db899130594a5747538ea6326c3a98c89274e367a4f9c5910b0e15fc2c6951d199d1d4e4f98d8f1b261d4c1568d409bc7343c15f8e049a83372c15f8cf68ea7363c6c98c8913e61d4c2f782ad22fe376a3a9cda51b1e364c090838907260b5464481e7041e08443a98d41005d377e107821107be01340174d9387120e4c16a8c891b4a079c6c78ccf197e32ac08d82bf1a823616936917e9a8316442bf804d08f2350453a849d14e5350604e8bb7093a2ee2644cc891b4a12246794c8993e636946c795311a8232226beca930192290a6a0c2ad1b09326e1c983891b2532262028cbf1976322466d86972605322631d806f0422083420f93a910b61fa4927826a98e318b420f92c093e73694108820f231a16442bf8479048e079c025802f0ea632dc108820f048e012c017918d1b321154a88475387c2367a1f8c6991d45079e1c98389042208346ef8d4107e239d46f18e9b03ce0b5c08684911a0d079e6ef83f11b1e334c6388d8f1bbe079c6a087530c86378c1c98389050609f46be82da87e3322464d83f11b1e079c6ef8d410ea654c424e94e513e611546678ec5260553966c78ddf03ce35043a995310b22083c2c3857f0b1a08448c68697260654749d2c487055a37a2981d303199d326e1078211190a46346ab43f187e232266a08c891bc6121c64d4de39b1e54c40f38ddf1a821a5c3a943f19b1e35042c8820f0b0e15fc2c6821107e210842168ccf1c9e4634a8e43f19b1e377c0f38d410ea60fc46f18ccea607121c6704ec5891254bc6554de3aa62325624394e493e7393c34b85d48bb7398c680914d1be917562438e6287e327cc3b487e90ed6363c15680331bbe54c40f38d410ea632546f1848707e21a5c6f443f1890e0f648b180330b22083c10585870afe1634108918d08f21a5c73183f30ba217543058ec50912176c68b8d4b2a1e382c14183f09bc7458c1568591041e082c2bf82111bb6463423c8e4f0d2e0f5c1f98e830baa182c91d8e871bf2176c1418d3907e32cb405d83f0992b363c6ef930303ce35043a98591041e15fc108806300c237e46ed918d050611e49d249f39b1e0ab46ef930303ce35043a989f300c6018402f8df91bb6359c141950b065e015471d8d3903aa02424f9cd8f0066) (ReplayFast.packedGroup 6 0x327c24d8087041633948da844f272133963f991630ede217404692bb00ba017c3158cef066a346266dc165047d1b0633686c10c32473264fc20d021e048c08c91d919f932364208013191a043c091811922f132360fa8841009e004c38085d5191a0234048806100be071c6958d5b2a9e075c7004c8d83ea2104028804f00a6006438085d50eda21846468c9f00c24e0a64fc76d10c21dac8b183e11b6a37d46a28d2b0cda191c97b92bb1c1e18ac30c8e130d8217ea646cdd71b96180c9d048418e0217541f081f51b6a083c108951d19ca113c23a8cdb108233a4046876b0ed2458c3f48c9f236a375c6fa8247109a00bc03e8c8c99d3083c108805b00c200bc1238dca908307d43808ce519b617541f0951d19d2210266dc20b0422336a674cdb508ea113c3b5876d22c621848da93a91be9339665f81f4908302343d1c0611b111c062ea83e103ea021c6da820b042200c401c8037006a54743808dd71a6a1874aaa826306320a622eac1f51b6a175442087a300621fde01c8cbf08ea36623d1c20b04221e8c3fb8cdb821e03623fbc7f70f4636d466d8063011a1dac8b18cbf19c3113c7388cb299b736d410582111cea330e23880e08fef1e8c09187f70ed649ca3fbc20b0422458c3fb8d99236a32ae22780e08fef0c5c6da47a39b6a004c029804f00a21e8c22780d30fee458c7388e4f1966375c648c12327091fde648820f041a1dac3fb808d011e045c0e38d9f0c5a10242849155038a33b40e48cee99230844106806300c201746fc8d0305a6040a3d1c051009e014c05c820b01be043c648876b011a018c030805f1c9e34e46ed8df91ace180c3d1952c99233b248b18603192234e46ed87a325ee1fac71d8e870e3239e2648c20500c618b404687690eda1fd44308ce1081121066da820b0422387c0318c91108202343b5876d22c6218464f80e11b9e482a64fc44f08e211d471191b51c3521061058211108132466da820b0422043c64880310072036c23a8e1a9923043c105821101b2043c10580df00a6386c3168db508e2388c27792ba8bab07d42ea810f193e387c7188db50416121c6488e22993f043c6da85910b0e15fc2c681170246327c6558d171d3655440099154995736d41058cab1966037a655c62d00c602e410280392522217442d91630fea10242469378993f36d41058e75192311c406f45d583ea082c2ea8cab19223a0c64f92910c06217443091630eda0fd4046809109a2017c0e38d67065e38ec0ea924d1a71327e6da8e4f00a6327a648c0b91b6a0814031862d011a1dac3b4876d22c61fd443084091986336c6488ce18c5a180c9ab8cc707e5336e31680b9040a014c0288e631bd2180c9b39357198f111c9b94cc39b6a121c9488cc300a601447644cc3996632fe105821101c132ce23884751ca932ae1248db5041e082c10880310072324464f8491191a01ec01783df01c211c42438e54993f082c10887011c9d324610582110e02398a646c20b04221c04680484180622102322c13122a917560fa839307120b5c2ea8e1f1c6212443228cfc908300e470d870188ea0382322c20d2a7204c408445d58c8a07d46dc80611b6a082c108923b10e21ec4301876d011a00c4070847108ea175472a464583ea36d410582111bf2382c9c28dcb00a2038423884871bf907d66da81e71976004c02d81f5191a01ec32288410e0232fc6fc8e0b0066121c0468dfd0eda2184aa58d448e03079c646807b0c8a36d40fa8841192201e402d8cbb0c5e32ac0198cc3199e32cc6748ce1193e472c3008cc70e023392655c1e700b618bc65d939b011932460f3805b197638ac66d8e051d6a00cc943484183ce004c72e8841192239f2420c4271a1d19166da866d03ce323403c807b03ea016c0098cbb0d3619144208cab1d4e0af46c98cbb03ce016c0fa8c8d00f601e46558cf719b632fc674862d257a1b043f48ce510b64be267bc1e700b632ec019808d0ed21fa40f38c8d00f6016c6d792bd1b1121060f38c8d00f607d401080231976021c6da820b29ea17ec30e8e5d052a33dc59580c917a919166da869b0c8a210473e8ccf1bf2359c73a803308725582420cdb519d200cc7628c911c0a35cc4208eba9d8b109c9c34ce999b632cc65f8ce9084e2102753cc8d1b6a1a6c043820d2a0532ae73e8ccf1cea00cc21c9386991b07d46468cab1cfa340c6678db51a1e4bfc94c4ea3a26a29941388a729a1f10e473a84332abe393a655cd0f1b6a3a8c0198cab09221224670869b19a53a8e0f3842700b632ec9c34e95889e39c630183f29a1f343caac8db49cbb079c00994f913e6364e2138c919922108474a4c91884e106caa58e5c991b07d4aae85910b0e15fc2c68c91191a32ec1568cf6991b550470f4c858d3636d20faccbb03ce021c6da808300fa07d414a8c850276441c7514c8583ce020c0fa807d002636d434d954b190a372c6f882ad197d32166428e311bd20ab46704c85990a079c02d8cbb191a1ec43b6808d1a2a364c2198ec49a2b38ac2198e1a991b18d491d826b10970b1467e41f583ce01f4041808100b632ec0438db51ce20a64646869b2abe07d47188e1b1be233f47158cc308664d720fac1f5109634546878cfb25e63402425d5650ed21db43f488611a8a21344258eb49a8b381470592911be907d66da955f1aae)))) (q (q (ReplayFast.packedGroup 6 0x539404b8633a26a29ca295c0712a6d0816a9982051b6a0e4c1c4888108e214ac0f3807500e20b5432286331b1d19160388cf28c6701d43a98d89267e0afc04b8a728bab08146d745d1aab6388a293c08b18e511c609a95508813387c71880712a7d08166da86a31b8d0246105821101b1022e6da838f0b1a022c04882050812174429382490c861a9423883df248650eca7a84f10e121b1a293cdb501161a5c6da8091040a102429385d19a4e552ca9445279b6a024410284090a4e0e4c1c482d71b1e022c043884108e20c5c92a81e71976016c2e8813b00f218cc3d8876d0baa00cc01a8cae8c6748eca8584211bf117562ea84211a7254d46b345d598de35aa2e8c20d021252bc8b984911ce914ae08795511975149e741841b0842398caa58e9a8813024404585870b1a0f84320951d0812079c040840b0a4e14ec1c4838f0e160cda293c389071e14ac1a0440981164d946da808b0d2e08146da83171082487c6d2842d09163402102cdb501161a941028d9f081202440458db507c2547493486330baa455408787a31b320f84a8e8211041e00bc1238527041600e4046876b22c6543c2e88cab07e517561f080912a3a1754030805d19f517561f080912a3a363c108820f0c6600bc1238409011636d493486970ba9149e10582111956149a319c409011636d493483e1012254746c7820b0422016c040807d0e021a5ca8a85d52aaa0a2c070844f0c6600e4046876b0ed2458c3f483f32a1617441358cfb0916382a319cd611bea398c71b86352395175638086330baa3954a8580392a1918ce10582111bd2398c01b808d0ed603848b193688bab082c10880e1089e149c91d87b10eda023424580391a01149e6e58df5006e549c9b34409840a363c04881e70812149a2c8c38f07120cda293c05b004639d4a8e807d239110260f380231976363c0488db50116021c1c983890812547403e82d5027629cc34b95148813079c02d8cbb040a363c0458db5199e00cc04687690fd21a5c02d8e83247637e403d94ae840b02440458db5040a00cc2048527192a334a293cdb501221fdc102440984160844aa58cc31aad08160488db5041608443228cc30b2219142028d8f0122022c29393031b6a175412480b9041e0844106807b23b200bc08783df1936018c04687690fea1dac8b182051d363954807863326ce183c66384088bab0a0caaa452780c60e4c1c4820d05ae149c084810f011a1da43f485d48a4f10148b994af0a4e37f2380c1230e011b0601191d48c8b018c65d808d0ed21fa40f38d8f0116021c6da8697108219142028cbb03ce083409d86c11d4645ca420cdb50d4a022a360c4051ba654549d6464580f617566dc923b1b1102466da808b012216443528d408b23022c34b8db48a4f01841328117011a1da43f4923b2582542a238c471083610b473a44719c9e108472a41f583ea28ac0b18a3e83eb05a40b28a228123004c8c3808b810e36d41c9820b071207d404883171a2a36bc2138439086653cc6598e4f197e004c018804f00a2319c69a8dd71cc645ec16d86051a02017408b82c318ee11c404592710ed61da46fa91890efe193c8b3823f230a14240ad81a31ac111c60e381c918f502466d781f51b6a082c10886c1012200c401c8cb301c1024636085d503ea36d404884710a4e16446da83e12a3a014c34d8e548a4f07d42ea86c1012211c41f085272a3a014c02780511c363394087811722aa3402293c1f50baa1b0404884711b6a083c1088527231a212c8078e9b1c4637f430286448a4f37d429380611c36340408b88410119212e30d88549083386ca8a884088e336d4659801300b6020c03e91dd1096043caa5808d1bea4e7468040918d8217540fa8db50416084404884710026016c03e8cc31097388c4258dfc88e302443608db508e2164634d8dfd00c216443178c852a1e212e68381172a1a21322c8d5571b6911c6048860307ce1b042ea81f5010e0e4c1c482d70b2237c47118e3108e2014414a917b10962eda238cdb508e232fa2c8c5272a2a164402e8841191b045c04648418ed21db43f48861257a35122c8ccfb0b22191603088708a4f021c07291550b22043c09886291bfa018429340918d8217541f081f5010654740278091021e363c08b864522aa33b2322c841021e0f84a8e80510c9e020c30181170b221914314885d10c24afc8c4876d09b2336c047915526f5210604192ae8e03045c683409183ea17541f0951d00a2013c30186c11b6a33a40488d3d25221a6c6a540918baa0f84a8e81f5009e01443018ce901061b040438db5041602443b5876922c61dfc67087eb0e02549464293908e03020c1f0951d00a2013c043839307121c0416d935905360cbc327937b01064a446bc850922cd1c06072864481230f84a8e804f00a2180c674864f01060234048805d03ae4deca928645a52216462c885870afe163468b86451d351b062ea81f50e0221040098053009e01446468c9f0d82549467286030cba33a6009885d10c2458c8c4876d07ea0234048805f038e336c68e832f2a9e34c266dccdb2a3d33966eb8d350c0a398c314865910ba21848c4876d236654d4a9046c18026014c64f8051009e0f846da8ce51bae34d4680860500ba02343b5876d2312218411f8659061e18ac3148e671cd61b047314ce58026) (q (ReplayFast.packedGroup 6 0xea4177917b24e70b9c1e2526d999e483e88a822ca2f70edc3ef87e1222e222c3c5920f22f6495e66793bf0459483e3ef888b241d038e1dd80e2a49b1e2c17387e10789491e1268e26a2ef51e48bb822ea41f0edc907521fa2a60862908c5772889476617383a9078a1f843c591d905ce0ea41e287e122360bbc90894571a2948461d482e7078a1f7c88b8de90fc21e2c8bd82e707520f143ef888b05de0ee4907c1ad279a0cea903c3a923e351041e251dd8dbe0c928ecc3712972302c9948b40a3ab1a1c35747658eca04aa8e5c6e7294147260d592aca37701c405351b59cf2442a8c6c4a5025145eea5c8b22a2f352e45a05173834a50828b3c4a5080e12528aad119045944d62b084c32441441e88d87369d933a6c8854e3b820238ea762d1a71d771f746e54eb5830a5302753c0e9075608ba751c1091f113a6e8a987349d231ee43c74e87a3da004c8f54e8380fe09f273ec173030a00ba73cd143078939d61cf91f09b9719fc6e54e6b897a212a733c3a5074e2e1a731d4e9047139768d487df222e46aa72cc0b9043139561c6837f0726382a727c38d06fe0c9271dc0ff005d38de0b7802e9c630bcc3634e2b864a0c9c02a825e9c4f0bc40174e23a972387e8a987369c371f84709c78b2971383e0b9802e8ecb1d943f342a38892112c1514e01a21a38041124e0ba2964c4c1cc4e0580a24cda700c04f01b937f6112910d009e47aa6fccbe11beb0b9c1b84df1823e3d526f4c0e9045d378e11c911f00f2041a6edc2e51779375e075822e9ba706241134dcf85ca46a266bc59d19ad372e06284a128c135be33f8d6e9b731d9c1e14db5874e08ba1b8d1a7241e22241b88767078936be3dc949a9b5706640fe4d938f3e212a6c7c39f19dd36260c185029b0b0a7c4264d798bf6357413d83389ae71b2c9304d5d8de235726b7c0c5057135ae12b82929acf0bbc98f4d619aae1ab26aec6f50bf5356e1cf910c9aaf1a4434985fa9a9701049ca458d883216326a2c06126a1350631785289a7b082ca754d3980c2550a69ac4252a8934c6307933a9a5718b49ab4d27802a484264fc59d193d3476300954c9a33130ca4a4d1781f652b268ac39f283913de01984f68faf0f743eb47cb87ba1f2a260c3dd09811f1e12287c68eab09143aa42ed848a0bb2687c1cb248d342e03b95229a0f01149b34d0380de4eb2680c0812a9d33f6218925699f7010c97b4cf780e64ec2677c59d27dd20fe036883e99db0ed491742538416094a41ec20d107933a61ce82228ba318742e847f980b21fe2672c059240d33861d791171116336266dc3b529ad3366667822d0dce066429d456b8b4a15ac2e44cd7a21a0894058916e99a721f4444911711161d9c1179479058646a2667c3af0e81331e3c5911b2216506439a4cc382c6442a65fc26f240132ee23b847b0b1202e42828157042932ce37886f529e932be2cb84b10b8932ae17383be993f062464dc6e10a01325642185b0990b0354a4f4c7b99b2335c2c943d187a208b263bc22f0f3604aa637c39f044505ae057803b02d5319e0cf822c977716943a685ca93e716c44d2c7870e81233e2a2913c909b0edc9de484b888e15d2420c6e128491fde0d683b9066d1e8e5a780c318611da62cf82248e03030c10c46458a2a1f622eac68f1805174602882628b1b00e4301887b0c5a180c905803910ba216c8b187f507ea152418e452b877208e2293c4bd29b2147a240c0370c0a21ea238c06125790fc68b1918909010e068e0826a86cf01e408640918c0610bc438408b81160244639420586ce0a42048c091040a01c4a9d4205840a36d41c0847100ee0fc46da8205070211c403b85271cf2342c72c888109123a42293cdb5040a02441c0847100ea025c03980770a4e220420445278b0e1634102853907120e4c16a85271cea17446b585111775149e6da841d086a340c73e869709163a0a238d53303ce49b4238831722fe149c73c8e750852393a293c5271cb2107472a4527882e105474844099b320fc66d584171b3d0e060489533040a36d410782110702079c2388cf31b4a0fc401783e12a210fc66c78cf307120924a7689a5057e36221c0c3930b0e0e242c6820d00ee01d40398097012a0b5429c8bb725ea149c6ae4091840a36d41c985870712163404881e7197601dc03a807100e60b5429c8381081214ac7158e1f1aba389c1f88511152d14ae102809103ce32ec1c48075072601c416a8409070201dc2c3858d00e614e46da820d1bc60fc42938a6501324cca293cd5b057e33ba1f8c3f11102174420f84351cf1102603b85870b1a01cc29c820d14e6297c53c8a4f013235bc51443818122079c03b85870b1a08140398539071201d41c9807105aa32ec6da8697081254541c0828d14bd102603b84088703079c03b8071071201d41c982d5197654545398a79080e27ca048d53301210816293820500ee54cc6c24205811631cc10283811b3e3694244954919e50e0610295330baa36d41c9838107120e3c106807500e20b5429587011cea340c08d8645119e186c91891bb062e27cc279825f04c60a24193470180e233cc2ea82050a560e2403a839300e20b54039805b2a66082c108820d0e025394322809701b232ea380c3d91b6a106420f8e551bfa35ac30d91bb062e090494a84f319a61eb49668d3c8c8b) (ReplayFast.packedGroup 6 0x8408155bf804a007c08344698b36164c2348504ab7b1e24addd1172af956e617b8338aa770ea4a9d44cd899a1b1a81fcf57207e048481455b789fe140436e83feab6b56ac3a155b3ab6604840918edaab673ddc08e8f3ea2ef445c445917686231b4c0b28310ab631a1c39e558ba2161cd40ab958aab5f55948a9944eab47169cad155ad868a52849fa55ab911e225c6dcd56d1b7156a612382490525569e22384a1092d569617a833aab47157c91a55a190fa1e2488583070e6955d6aba87deab3f1b9cacec3590671566e15587d4ab3305a47a655838526560c14c558f8762563aacbc6410bf556561be833aab270394ac8c3b92725563e1b483ca856b0c0c15a558d84de453aac4d5891099562e36494f2ab130e3465f42c98f7e0b22ac3c1ad292d0b1e14e83a5058e1f2413282eb0fed561617a8cbeab07012c228437586ea0bf415a558181120772abfc15b02ce1d6a9c8d4dd035a4e443fb557d875e375aabdc61704c155e617b95778dae476aabad11713d955ce88b888b24ae0e348bb55718dee06d493c9359283955be33a847aaadb1e2c88d910b2ad70c3439a556987ee1892ab3c30f0e6955960b4910aa2ef0ebc8bb533580b24cd2ab1c6dd0bf54ef69de821890af215c360556187ca0f7c27e411982323bfaaaec013031d3ea67d48f7302223ceaaadd1ad2a6955661938055064946de0248290a2f7007400980dc9c9f00a400d80d89bf30ebc11649ed875e08ba129c34f04a50dc62cd847f0b121412129ce4f13da45ec1b882ef236e550c087825304de4bd433480a50531094e8db820d06e20eec1cf82e71b22452c1779543132e094c6fc4e4f86e20bbc8db89ed2a865564762955a93db45ec4f6837105de46dcaa1810f1c9e09bc3348293053209540524e4f85ce1f7459949edaab22d5c74d86c929721e244458371236e27b44f882ef07762f4c1378cbf067206dc373873d0d0e52d416b8e4f1c7545ee177955906e246dc0d6917b197e2f4aaadc9f113da094c61e5549aa6a012c19151b7869e556caa4837104de0bbc65f810f0cd20a4c14c8255236d55268898b792a920dc41db82ef24ae1f7ca858bd2aab7444c8bd8b9d22f627b44f88371076e0bbc9818b5704160e7c68a91c52a414c0e1d78e1ba60652e23eece1b2a15118e23187dd234d55661b8839b23ad555e2458742aaa30a7c06792c6aa9f153c621540f8d92503aaa4c2e717a5551634380e505b1550e0de945aaa833b1461e553f830a096612c83289d773aeca34553ba5821d0aa9cc24b04920b5aa9bc27928b601e416c53fba8f20ebc9fd54ed820a53b2a9ac3232a66097aa94c27305b1548617786df0db235e28e2c731238954760de81b7005d393e12a8e4eaa07013c028832886e30d3c1b8477b8b361dea9b3c013020d4bde1f8885c9d6b167c1cf8eb4a5eb0e7c0c292f69c1f445c3de823184620b1c0cc8265066d077e3cc853503bd094e6c7839f0416167c99482531a4e383c6ad4371a9aa0dc28bcc3b926cd283e5078a13005d37a6105913f0b3e284a677c6e11ce926ce370859d2a390dc66f4952922f20e7c4d989b705de1d24a928bfd2a4233bc1b883a9078a0c9c1928c0b0fc206140b9859f22361cdc33a8bbd26e600bc067844b23f211fa6f4d1792a6a5494a9b8e672a060a7417783c50fc2446c3db87df222e0dc46f4839f1756167c39a82250d9202e497a55039cce0f143ef91172a0554dea9a94d517f954d63a49528a4af0ebc88b888b24ad54ce1918621064d54be3178656aa5b0e7c0c2832900a2087a9b9c3b926e554863649520aa2b54546f45529815a40e4a92c2e705c62ff2a90cbfd2a3f0b9c90354258a925092a8ec18929e554563ce8378aa230aac3e4550f864a187471542a385460e62748c79b02490ae674882b8a2f345e4a6a8b40a31b07049f75179a31a45e4a86c2e726b945e617391790f161f84a85c3a90789540e6eb8b86a9f30a7415a52f5a5ea0ad2a79c55f223953ae2d3823ca31b47cc5fe82e3186e03b48c654e5853a0b261d680ed059153662cd8476a41b51a49068d6ea9831dcc44a4e9b9d3652e2a57c6690d690d761da835ca77b1e4c9de5391a7220ceaa56c58b0afa13faa50d1430785526e0d8945a9bb7376c5e95495803600b40c743cd876a0f329bdd37b0e4951862d381bf047951161d782ef06724fbc936c6e7033249b2a19c6610e5550be26486ef0db238c2a12c4bd07a1483e1d7920f28f150762b3853c83ff07fc1908728a833106479953ef85de0cda9dfc3e921b14ef64448738a76308e403c911ea75b028c9cd8049043d4ea60aa858104714e768f78234a737011c05146638cc617ea9cac04701494e46326807b04f90c5618a8398a70f055c0ff53838e82331c447537b8dce1d121e4c3b507914de603a9316a6e706f4a19536989b61cd289ec54922794d9e37b81c10675374e2ce8dd2a6bb0e941e287df11164fda22bc4570e6d4d5e252812aa6a3166ca174c7781d631da8e8d1d10da94cfe0558f10a6771b840c18328a6671b7c12b8328a63f39e43805313a4b21c02981d2591bad4bde12a8322a5eb093c192517b86ca45ea979c07100f207ea966c26f067145ee8bd83a905de345436482e723e14b066dc8896a57b48dc29e52ad8cd21aca94cc3c5250f1f7c88b8dd6a3b30e9c6eb517ba3b2))) (q (ReplayFast.packedGroup 6 0x223620b84251e611dfe38487030efe223483a90ff882e416287dd0fb21b2105487a50fb880a1074b61508fa11e4252861c0d508f51dfe3bf888d8e06419c37b888c8eff1c0c3bf90c3083a4dd483850c38e121c0c83a477f8e061c243bf8f7b216e4cf415690949f0742dc15890fe8eff1c2c381841d1f061dfc08792e3237641c434f82d9015a584c81c4f838cca0ffc3818073265e12d4838477fad8a1c0c7c18fff03a6144438186fd0e1619948018fff21f65b1403683470fa21f3c8c4877f0346000c99e9363201d400e17d826121853e0e33283ff0e061a7c25a91bb2d96400c2488f82ad97144437b8a6aad9301c405246c18cca18fc23e93f9230e112437786c0a51f00cc94756c780c202328e9c63b23a55b16381870b20915b0e86a841721c55b062a285b0ad7f0ea4887950aad7b166c23f562fac5e5152b5dd15128a95ae62ca84fc8b1316242bd84fcad6716042e25105ad664412b5bc59b09f9430e80790fb0616430ab5ac6f72409557600f955cad6743fc26b90dcad63165c92085c4a11f424420b908ead5f529cb56d29f0b5d398e1da8e62a23b16542ae911cad5716b4b54d15d0e6947a62b791e8aadf21143c5911b04321cdc05c956ead4f442c92c822cad4b4fd492c8c66aaeb55d41e356a3875216cc4218845109e222c88d876728aa1cd41e186e70d920d0c39456a18c82102aa2ed44f0da65172b4fc3ad13e542868508433084e4272ac2c86f0dd934d601b8d349a4f082c69353f786ae56121e6c39d079945ce0b891728ad70eb49fb44cd8b2a15aa17cc2f90999205e1d78816a64301e499054f7813e53daa67c3b7299d5a765b1854516c15a6eb4d8c330aa62bd2b4dc5570aa22be2b4cd63113bd334e1d28cd2a33346642d856978a9a155c2a98c4aad2b5a542ab855317ad5a5656b855115a559561f082492ca95a4e0da9276ad235304885568f86f60cea50bca17140615144ff533b86ca4ceab46c01d0026038250bc54b0aa2285aa50d4a1043106a60b781a889e313c41935153a2a6469ab45c3a718cd5a260ab81f8ad0f21142d95685810245a2b41c64f0bf5598692b887cacb7014c1ff5643875e466ab08d65b145e153454b50bfacc25842854c5570aa212a458341198232590c76e81231f214286850841b215142ee85d841b217d59a6b338f2b2cd23d02b40c081046d59fe78f8f1708323c62b3ec5890af614020f4c1e9235958beb178894934b26942d9567b870a0dec1925679818a4f22b3bc025002e0372b3ac4591eb959ce3708504ace305440c7566f8752466ab2dc5572cb5594e03d96529ba70e7c6e9566d88b227e2178c4c705e11b6e17986daac235844517566b9cfa4432b33d66721ae106c872566988323cd2b33c4270866432ab32cb7105ce2932b31c61d0d0959862ab85511465597ea8191eaacbb066429e565b8a9628d20d4c4cb0351596617382e3166d595e8fc8328acab193ca7a5653a62e4d7a7bac2af055a3dd2b28d18b07f6468430f83288c27184c30b8324ac6758cc545564fac6e0ff2b26c6150801592eb258af90a9a30fab25c5530a8a2beab24c2e712f958de1cf818500a6087a6f8d6371be1491e1cf9247064e0c941238e7cac8f167c23b5641848e5902b22c3ff003217ea45bc2e705c222da97dcb9729fe2c62069c0d3005d0bc617892fa976b0eac5da41a985e206a2a9ec5df2a79590e08c811702363c1a8edc6e306491b6e36d91da8207005400981029c6f013c71b564184920a42878d0df21e2109c79d563f80320382b1ec61b07f558ee0248e37015158e603b804b014d04667c48119205d52eea5d822cac5b03140608b1cac4f589cb165637ac6e3d7408e8f06ac6f04840918ed09be340bc6f88efeac6b01e403d93eeac670b8453a563189525272b0dc2e317f5584eb09961a9c4f0e7c105914b1c4e0e62b17c80d0b6558b65be82e314a5586eb0d8bb4ac270b9cb09562b949a2dc41728b6cac5303543b4562785c20b9c5274f6d9eda422e159908aac4b0e9cb11c5b30f2a08bab10c3ab2979587e8d38960ac3b0474938561b85c6298ab0cc57902a92b361708accac2f0e9ca5e561585ca2b32b09c2e114bd58462a98a94ac1f155c04484af087d1d963b283c6a79319fc9e45563a34e2bda36bc6d72ac539e673c94feac1b028409f425d8ff2097490b847aac1712ec2a041e783ce0e62b04c19f03be319ab03c4c319c158168a88736ac0706c413c833cac03485c9e1821e9a33167468c55ff8b3a0892afec35904de4acc42655fb8c3a098aafccce504c6187423b533386c64ccaafbc59d09fd4d9e00a9366abeb07ac11c55f3802a004c08255f18096028aaf7c025003e040aaf6c027020957ae1b08255013e0a42af4c20704122c8aaf3c0e529b9576e2cf81792bb556160d395849cc7169c73155e5808e07e2af1c5a7246957861db9572abbf1bdc0e255dd8a2608b2aedc0d70441576617a926cabaf06b40fe55d580a647aaae6c6ef2b99574e37784c90a6d57463648722ab9f45ec9ca55cd8de653d243fc64b10fd572e0b294a6ab930a743e45311873a4c42936c359197d0c161db826f075e32fc9368338856f1ccc3db87c9060a0ada989d3131bad53b6013802129d9571e13783570fed559eab3910a8cc7199c33155698dba55a2ae2c36d2b8719a414c55c1804e) (q (ReplayFast.packedGroup 6 0x39c4046844f021e047408b8cc923d633fa01ad0cf084e18b401a80390b1a0c84632909b03aa1ff2190c60300721fec190887b0b1a00e4213862d03aa316c3fec5db10ba216c8b187f524a239c418e84bd09c6111c9a447fb8c421cbc37284d10f53176c27bd15724a100d68678e69006a071c0ed81d5039e396c69b8d6309ea1ea201ad0cf1cd2109c3168063006a39b418e40358ffa1fec3b78861011e13dc2948035199a398469b83210ba139b68678e690516109c03190ef1ac60cd473692631cb64404666865d10c21db404780351a6e0c849955101884e4bfc27b50ef8a2220fc72d86ff1cd9433e6cd828b04fe433c213862d00c60f6401c858d24a239c426a928d10b621843fa876d063a42dc04684ef1b2a0a2c13f82831b2231760e7811d022e317422386010d9220d440d87d90ec220144218813227a117c2d795a70dce1adc33587250e9e1d1c12986d313a1433e30084272515219e02a937c8517362c035828b18e91eb6647843519250a2e14591030fd2216c3d6842722011eb688187e910b61eb48b1828b21de46bc91d922b07ce219c74990cf0872465291dd23b245748ac397831b0c421b94268924924a3180c219925aa493396c433c43b10cd48eea9785ff0cba10ecaaf8eaaa35f440c3f4885b0f621db4145862f21de1c6491d865700c217fc30091af1c663b0421c928f062e339a91dd0ef0e32440c3f4885b051648ae3178f130cad46be2ff86011d82557c74f50018e624002882c65925125b1a881c28b0c5e018494d51018cba0a2a87dc731072a0e2c32393a705aa1a52145d0ef051636c287cc7310e5e0f84acb50ef80d6570a876c0610c71433e73d8e5b1d5a191c7f150b788664dfa851c4270866394284dc6032745425e7548427192509a61348e5b08563a4a035c06b05120a04847509589a215c2847c39107160cda134c42f086a395a133c6010cad01ae84a8281051201ac13482668c6b18d46d0500388323682134c38b072209a419c4fff9ffe107c2158e509fff39dc20c8e5684d309a46ba86f51fc535d66ba84190846396a6bace7b085e394231ac4231b5909a613487051d1d09a67b48419083e1bd47f18df70dfe494c43185ff0c023c4c74f88811d81099e1468db080d70a34801826700d639fa133d003051a3ffc3f4828124a6381a035c28d0502400c7168fff0fd2381c0358d7504ce3adc31a82c104d1099e209908e80d71cc4035934d2476189c1338f831d6d400e144828107160e4419b8281200642547b450039ffe1fa4801929b0502362a84ac39107160a04144909188260ce2801d00308260a046d0806f1b15423e144934b07c20a34398872f048e191ca3285faa0070e441c5828105120ce2800c6470d293ffe146885b0cba36c27f1c7310e5e091c1ef86230bf53eae30384d708a60fba7c1c2bd0d293dc61f087310e5e091c7b885fb0c4e191c95d91951cc93dde75f92911cc13dc630e86211ee218bc9288e109ee314a497c8ec09ed318b43178dfa9e933aac4408e929e8f380c71492951a193c5673f8e5f0836325a789c6030c0239a277ac075050a029a772c06f070107c60f880a49db7218c94a4e0580ce0afc1c04d4b855e3da2291c5bd0a45351630f911c911b1d241af930490af0e7410f43818c5e0e023e7c3a723491ebe07584a72c491dfe3f087e70d831e2c88d880d032f065c39a45338b4a0ed411c452f807218b491592ba8a0f01cc024850688eb22342998f3880b319a402c411fa35e494a02cc6650dfa18fc3848703023e006c009801908ea015c02680592d6a09f43d78d5d0d4a1a7c15093610ce659f48cb40598e061c24b62811f08ea015c026877f0dfa01640298031002618fc3e786a50d3e14bc36088571e8e0abc790485790ae10940319103216e3f8c7bd811d1a95215e85590971ee2587487747cf8f5e1bdc8b447af8f5e1f3c874842121e91f3e212843721c51ebe7a18f3f083a3ce23bfc77f1e86076477a477f83b607547f146c19e264254212909088eb047c009863f0e121c0c23a917f21f6438c867842921d111d608f84750d4a012c37e870b00920ca4384850300265b14381852f211e1b043bf830906163f923bfcbc5055e4412360d0b72156105c851452f8c7e45fa23ac63f023e004c3848703111a14bc8bf8532823f1c0c384877f023e3e0c29784750a67433c21890e88a5f1c0c79c84758dee4fe208fc7030e121994b62877f1f060ffc2998f4321d24db4209909b2002073c08f852f0936073c03090b70d624e9c7d882bf1a8a099c01b87af212a1f4c924957a823f11b423a869721ea3dec85b9101023e00cc93845338cca0ffc38187092d8a1dfc7c186c1086e076c297846d08ea1a5c87190b12b663ddc87c936d006649c484c452f8cca10041ff859b2d8a1c2c37e87030f9e4dd434f84650a5e42ac87682b11ee114be332863f27f2461c377852f0a66215a3e7d0e3200642c4358841326da4e9c7ff9099068e3eac02f87cf057e4baa360c7031e721c0c9b6866508020ffc2cd8f210d8249a476d9475055a3c4a360c7031e4219947a38ee50d3e1b041578e051e253b967908f150d623d2442a9365096a0b0476d8ee505b2044c52f4f83911a3e0c20e84251e7e4dd4aa58edb1e8e0ac47904f83911a3d0c21090f526ea552c7c18f7a911b22347a1841b21b1) (ReplayFast.packedGroup 6 0x33240418643006a4e3c42f863f0fa6134403684f719321ea475944f7810600d4aaa8c6909ee337242fc0351d82555467347d38c06182c75c463f89a200d49c787d310ce18fc42f95550c163b02433d37107160e449a787090675217e04180350c7e555464c8e2f00c600e492d81232a4d1f4e04180350c87114c5ea44f789ee4a3231ecbd709ae3a4c38d8ea489df13bc31cc0051b4d13be18e863908a6115427780350c2e020c398872f048e18fcaaa84871d7e18f44c185fa8c7f337c34b848719c513be22a8453006a020c5eb83eb07da01b431f8cdd18d2018c2ed886109de4e5a31fc0350c8501b601a80830a0e190c66e8cb500da09b4243863f198245346714643aaaa36da31fc489195918e60028cc9010600d45ea4559806a261c398872f07160e4412386170bf6190c31f8338863b00146648083006a34fc5ea803508a6115418ccd492aaa32c2002c083006a001431c862d06324e3c6cd860323624a9442d87f5252e347c18e8d51066a328c696431d8a8610142c2858b0dce143c29b8bd8863318e431680050a86020c01a857d0b1613f478989911cd2196c42d885f0fea1f4c94b8d630ab2136c69b8867190e0fbc18e82fb063215241a38e38932318e4002858d0a86162c2be84fd0c5a020c4c884d709b232846a78867236235fc42d87f5252d264600285598a86162c2be84fd010600d45eb431b863652b4372400983b2143c004855890cf01cc0258035070615f40f295f1235a04d411240059b5a001424d8083006a37242e18bdb0b5a210c44594550a5f1d245e5408f83aa023a1f7cbd70da62f02002c52f1322366c38c8cff18b207bc00284d110ce370426e8d24800b317467f8c59006a39b438c863707b2020c2be858b000a35dc2828bd6800b180c041861d065e00146508ec11c22496c8ab8d40800b180c35b865510ba458c92883f507de001464c4c5d99fe31640f780351cda1c6431b83d9010615f42c58eb9192e182c35b8c5d0fda317c5eb85051aee18741978eb31c0e09043a7866b1d6e31863508ebc98bf134426e88671a8d3176305808319f6496c6a384d110cd31666d880830c6e180c32a885b0fea20fc6aa49918c6e33fc0418ea91cb6180c4c88d71247e20fa4c8ce5b19fe3aa429780830c6e4aec42d87e924a60cbc701452f9b5a14bc31c473b891a206a31cccff1b6114be6308cff0c0618dc24d83d9010600d495d885d10b6458c3fa883f0a5e317c6af8e6d190600e418e8e710a2a111c40d88430b5e1ba472586a70d42170c7218e45132219ac930452f9b9218dc04192bb10c21db442d87f5107e180c31c8c8d18b2126c1ec80350d4e170c297873a98b300d47368d548e77020c95d885d0c0600d462c8c9919961c44650452f8e7618dc95d88610eda216c3fa885d22c6180c1ec8063007214bc18e92511ce202340ea85150dd21a249308749132225ecb578c5d2349323664686a11b75323604180351d9a360470b8e6d229a38d46548d1b19e200e46464c619ce633fc72f8e5b18c218dc24d83d9010600d435386a10b86398473285ff0a52217466587111cd1332e33586b724c2090c12289910e76332a31cc06f0c7133c601a806300da01a46868c6d19e239b602584109aef01549b74ccb999616b26a6cec7271e353267fc0350c2e020c398872f048e33364c187b298cb362c43fc2c1176d050e6dd849119e9020e43f8ccd006a4cd48fc81430106319492a8da118ea10946d64ccd8286020c6d08c750836366a664c0350b1e15f423c955508ed31961c1857d0722162c37095310a0121fe43f8db098b7428c6458419190d21fe041814310f736842138c748f6719842fd4143810600d46d0814308321fe46cd41438106050c038807500e6008c1c587310e5e0e44123887b0f66344243dcda10e621cbc1238db10c2e17ec31e84911b751ece30b85fb0c7e0d020a1c04b006a050c2f2825e84d736c480183df1b35096e73f8e5f082a3a5a0a1c0350096029c05483950b1e0e0c1c8887b10fe050c3d9826b2669050e01a804b0152020c2c78395014e21ec43f825b03ee4a0c1c183912a92050a43fd523026602da43dc035009602a41c8858b048e00bc0a1963b034e05523d9c035009602a4041857d0b16096c99a884123f1096e12d87b31cf6105474947b38852105c73b425b9ca2395c20e8e5a828700d412d40838106050c6cd426ba46209aa162d39910b5050e01a87f88107050c219824701060a0c21782c50e620f842c2857d0b1e0e5c43f8c9307160e442068340858b00d49d7426ba50607dc1934083828610bc21986210c3a177c30183d707160e44912934500b60204041807718fa324c64c8ca118da18bc87d8c9d0cd60b141358ca50e1a0cda135c2410d6e17743d9826a82871ff46d8406784820bec05481c707ae0e542c783910b1604cc09a8d1119ba02dc033802f2c76050c0aa8d4702d6104426c8ea88ffb091c30b90f88ff7545c902405f80be073c85b428ba2ae33ea01ac28b246e00d2278c67f15fd00d601a8da0864300e498742838e621cbc1f0968284ff390c83f865d10c21db4a89806b866a35da01ac06b006a31d2002c677000a498208bc4f309e100d601a828b050636c201ac28b006a09dc7f14035884e018c145827f219e00d470c8e391c8e1fec12a85db0072217443091630eda))))) (q (q (q (ReplayFast.packedGroup 6 0xfce7b9900f055a42b219fc16502c22cba190cbc5164e058c567431980ea4a02162c39d27c90a2e2d285c885074284b3f4083810641cc834841f20b9017609781eb03ee04d491b83310a7a01745ec82831fd2144c83242838a22143c7f7427f84fe3f0426b8fca84ff136c26c905681230d6c0fe408f8ada140a041c08320d6108c82d4083886a107482f40678b2a171a02ed05d1f2612248344043808a0fd201fc64d0e5100d694b8d5e800300d43fc8000806353042b54001807e48dc021803f0ffa0004018808300ba17fc0338e1d1bee01842ac8871057a400473240678062010c0418001007e1ff402e832122c621746a08d8a80bb397c7168e0700721824229812300ce0fca021c03f0ffa000401880830086398475980390c0601747048e2f011b18bc091910480bb010c123872f0e6200fc1f0808f1d7e191c2fd86211d82000473080390ffa3acc0188083006a45347178d1302460174046876b0eda458c4308cfd1a3a3aac83f870d04fd010e018849b1992010a002d2371c11000600280010ffa4cf46454001800200fa02fc71f1cf50006018803505160b140008c99190e55540488c690c52551a000c00100be36dc048c3e1006200d4398872f048e555430e85fb0c4e191caa38ce280bf0f84398872f048e3984732861d0c8e17ea000c0310936332400080431cc100063148031010600d4301833f0caa21748b192a100be1fac000885f271e0c6202fc0350b1e16142be858b09dd000604186290062180c32a885d22c64a8403b804b07c2126c6648035048e14fc000805f2aaa18741418cc50122330202fc3830afa337c02f848b1a250cfe025803507160e4419f42c585160f84018849b1992020c01a8731072a1cbc1c582471d66397caaa861d19ba0a0c2fd8e2d08aa381c3238eb705ae0b045ff428b851636c46cd804b006a0e2c1c882c5067f01dc19f80a9082207dc19d42c5858a01dc12382830c42193c8b4886d0b0a162c1979244858b00c4229867507c2126c6648083006a1cc4397857d0b16091c35786470bf618841628e110a52380c27e84d717b914a670880770afa162c9418d2d0a0a4b6a1c0c5291f550b1631786470bfe1cc432c885d22c64c3c0008f8307010a2e018849b1992020c01a8643190d017e09780b123be028c017816d221900c6018800500be33fc73f405f80621ff4716805f1d6e020c01a8395071648dc1458e0680bf00c43fe8c611b4d00c6002808f0062394418e8e648063023c018805e80db01ccaa9405f800a368402f831d1939017e9588dba8063023c6d38031000a3a143508e8e8063023c6d380310bfe020c02f806d0c2e3b1c2ff86391c1a18bc03082c51a8118e61988ecb0c561adc32a885b01261bb428492048c2f1cc43238695057a48dc0418d8b0ab301841c0405f811e369c01885ff00be0c74041838b072215648c287fb066d1566327864b1c1a43b4765405f811e369c04186170c5e18ac31c91630cba21843b685591c82380c758805f066a35c231cc0832601185e01880830c2e14a68b1885d0a51185e01885ff01061964430876d0ab20c747564559810600e467e87eb0c2e34e46e08035048e18849c785588c2f00d471c8e411c8e1fac9c78d3280db00d43978621271e01b2238c2c108e1176e15e82c126b231f2047c0350106023c01f4559850634b2047c39507161a1c347923705ae2eda01fc0051b4100c6002803f1ca23a043528e7f010600c4948869b1d09019e3f796c6806321748b18030807f020c01a87310e5e091c1f087fd011e397c75995550c3a337414185fb1c5a00fc70386270c8e3adc16084f7192e012c03b963900ce098227bc11d00c24d6a047c08f063b48dc87d431ba5fa14fa047c08f063500c6041803528ea010c0188e948637020c01a83950716091c7308e651c3a18741418df705170b5c43f408f8106091c0478f770c3a0a0c7b8408f811e38bc3538e34811f216c3f4885d22c6020c01a8247011e3afcaaa861d19c60a0c01f8e0d244e35ec2068ead0fd614fc6a6408fa46e0e541c582d7010600d4632406d8e320c6a021c7312cc500263248694800b366c0028cc9010600d41458643063a185c145860900da010c0ab8005010600d427b800909a252b41fa87190fda1fcc71f87f50ede023c647804b08221c246b6883f1d41023e031808e80131cbc37287150dfa1c5c17d8e931d4238fc26c800889ef055c2be858b0a0a18f474f431d8516182433a806d00860014041831d0c5a196495f885d09b213748b186b5261e3a4c3888e9e863b0a2c0028cc9010600d43218e96851701b40028083006a091c1458e990c3a0c7474b862d257e136426e8e931d3e1c44752431d8e621cbc666428b80da055c0418035048e0a2ca56831d0c4213dc2ac84d917ad1566398872f199a3aa227bc0350b1e16142be858b0c5a4a9463884ef9d56555463d431d80da055c14594ad010600d45eb84d909ba3aba145c06d000a33240418035063a13bc14584f710be13745eb44f782ae00d41c1857d017211541138bdd165a13740b481631d722f0c56a83650ab10a2e03684ef010631c42ed828b10bd13be38887151d7a31c476180352aaa33aa18ec0051992020c01a8bd5006a020c24f856917b501b60028cc9010600d431c93530c7200d418e938f0b1615f427784fd000a) (q (ReplayFast.packedGroup 6 0x244c2a78a20921f152c2ab890e915f0ed49c9489d80d224c23fdc1af0a7116ee0be95f6885316ec457841d0852227414387fa913b16ec4578423085222741ef86a920a122be1ef842907c2412a214c5bb082e10bc21483e1050e417a44ec5bb07c2419c1ef90fe911b43fc833487f8b4a21b62cc85c88ff70f841ef87fb219a10d486447fb8846107486945bb8b7619a43fd48518776535a3fdc3df209e1fec20c90728ff70f8482e45bb87c216ec82e47eb855a3de22ddc01b004616ec05483e1080e5a4c4c747b1a53e138232ad667084a10ec21890cc8b7f105c2118f2c8b770f7c2dd85bf084a18fe20b8f028c1710bc79b45bf8b7616fc1f083df0862412a2dfc3e11e0916ee1f083df0b73413c82e841b1e110f2e1d883cb0736513c495455987c20f7c3f544f5ad5216c2204c3bb223d0a361448069051a166449a428d88121d1c83883e120ce13d40348289051a0f8c1f285930b4a256c244848727f513d63a38dc888130a2425884b713f23b14465428d841624d2144c3e107be0a22034c3e107be13640348289851213d414684091b3e105431f44f587c2368420c8415050e36c2146c28d05120f8c1f284f50ab216e42df85928ab30f844368287010513d61f183e50b7617042c9428d85120f84833885f082e18fc83a42898ab20f841ef8d9b20b2412c6cc841d0caa413a034c3df05120f8482584d910e20a1c828842300d216d4422828d22361cdc1ef82b1205501a6146828907be0f8482584d910e20a1c82884271e0641341ea802300362274305853f026640ac7c68069015e1e9405489130f6213d47e0803b2a3513d626c83df05120f848258871050e41442138f030846413c305853f0f4a0a3405c8213292a13d43fd47b18f624a54156901d0502402a3d2c0a1132d182e14483df07c2412c26c8871050e4144211904f084e3c0c10982fb2b5e286c3d2860b1f811e96016801b03e60632305c1610ada244a146c28907be0f8482584d910e20a1c8288423209e109c781904d0046006c10c8f590f161e4c09a8845111249f405285b50e6a3f040fb853f061a40ea144c4d910e20a1c011828d0836105c20c906b20e63c2c14490430c1602e409a821924fa1e2c3c98fc7108a22242da8735061a14fa305c4d910e20a1c14684191ec241ec835903305621a9c83b42898046006c0fb80a5015204d414490331ec20ab4808428d89b20f84438905b050e417c83384331e0a10bc82e83e10046006c382871f0e22419481e9063051a02a4941856d1f8613744c5428d8d6e18ac301821307c20a348068281205a407c30583e10046006c93e93551f86343c7f4460b8c060f840998edb1f1d0a361f0802d0036011418593630f4a21ac94286d5261a3f0a143c3e1050e416c3549066850f21fc1ea80230036106c20b888d20e241d478880590e2a1c8484490870c161adc143869f0d4a029c05484112106420409981c71fe23e6c032851b00190a1e824828d050e405c813804524a621449b1488d90fe105c38d86a920d121fe1ef90590d524132438c4d907c20f7c42f88670e3621b4825841d209d21b6214841520b9219e1f083df10ce412c20f905090cf1054215905e90bf0f841ef9059082a419a41fc43328311ff60168023003600a424e84a3141d1fee0168023003600a43fd87ef141d1fee1f183df07ca166c282847f02ae19d43f9ce1f22151fbe8a994fe8fd7430485e8419218d196632c87008fa7090c12287c88f530e6c446463f8c7e36946d3865520e11dbe1dd82388cbb0e6c1778349198d196606193de8ab319642ac83df0b7617046cd8d99227d19661ef904c8cab16fc2dc913e8c7b1e3441184e08c430e6c1e7461787520f0a29fc8e104a62752294c4a7115d136630b8a070c7a13644ff86210a5221142d9849b0a7e127c4fc46218c7a0f7c8278621108a1e2c88d865904321cdc2cd966c8c43185c2d88a0689b3185c503863d07be136482791b90f16446c88584dd0e69136630b8a070c7a0f841ef852909b21884447905920961d244ec83a90c9f121c3a146178c7a50a432789f90b2e12c430b464f919618f4109801b07be00a422780c30e02036c3c988890e6a1b2432789ff0e8e3dbc26c8f7a8c9f0f7c1f296b88c7b195432e89ff097a193c2a1863d13f215bc4ff82071202330c3b5c793109519762b4864e8cb30f7c1f2878b2236442c39a81570d921412327c5430c7a193c4fc46558a8618f44fc8a030ac6193e50386438b6221143c594fe8c7f170c6e386548c7b18fc24d863d0c9e195450385b12d56190c422859b0f1627fc26e910a8cab170c2db85bd1b9244fa327c49b0afe190c50385c31b8d190e1ef83e50b625aac42286c90f16442c0ab84dd0a0a27fa31ec63d0c7f0f7c30b8597140e55bc2d8463d8c7a281c2e185588c7b126c1ef85b52d562114364878b2236442c10c873702ae02e433a837113fe56bc66189c312020d9431e895b05de0c9c1cd89d90562485231ec49b0b6a21143c596ab0d92442c0ab83df22361cdc33a821901720dc44ff8cc312020f8c23f86398aee44b2310c5292d0d185e1f183df29c211e433a80b90c13487c39b44d989ae1364764455987be416229fc3e307be0f942cd84fd29b211e4364867501724ef2294d11b0f160f7c39a910b0d92055c26d850313fd13be85a851b1fe5) (ReplayFast.packedGroup 6 0x180c489900f2aaa456401c8f3f05021a5484c82bd1dc936261e585290d4217b42f98695058a1a84343919b075232344ec43cb80d23624294868707c60f7c8cd85b307522114498911b0e6e19d4a6c893f0e920d541e54d898a521a840348c8d1269244e301804522b114a61f183df093614a4b2380691225360607293fa9227128c49a440981fa1022438c0fd223d14a648988710cea1a1c6c08ceb2c0a1a1ca3c85289b032464656d60528f1244e43886990cea126c34385f30bda244c656869501fa0eec39b887d11161d0c1d489311b0208d2489c6750e6e21c44898699262221f444586870e860ea43fd4d81815a4f941bf832f05a935ee3c58218995b0f8c1ef8cac9aef0f8c1ef96bc9adb52744c34d63a09a59d48364ca980d232a26afc3e107be4354871841921ed34fe8cc94791a7d09ae1f0826a9a9b01a448c4d4198b63c5269fc3a912ad34b615882189a3f590c4b44d1d90862114445911b28f2587a656c59f1959346e2ce95609a1f07547db4d0dad164464a834cff86b2525a67dccfb1201270e4e1944f13fd33f643383e107be413482d841920d533ee2a68a0299e30bbca9a4c8d87be323482c4ccd80d22492665c4271e511a5e1f183df0d3e1a5cb234cc9a63216ba62ec80b1091286e4ad963112c1283e29083c2940f127c2d949f1831233324ead40d13b126de2d58570932f27ac20389d8928f082c2cf913e9227129c45448e1894e22fa3fdc4a71189183e24f84a313f1156637383b9035a4d7a29fc6e10ada3622234c17d0ada3322141c3e107ca159c2d387fa83df265c0f7853f0ffa27c41f083df0cd2281c23480a105060b84a7e89b688d307bc62e89d506c6183c2b88559136e09bc1db84688c1f07bc4ea8d8f199515662ac87fd13e207bc29f802d0046006c01480692352251c3f08ceb2236469c50745598ffa27c42ac82e1136d15660f789d506c6317403489471b1e09bc1db857108d31bdc8c742518da63f2a0f7c2fb0ffa27c42f283e100360f7c131860f05ce2384334946303de40348058559202107be3fe89f105ce23840f785f30bca0f84016801b07be094415782ad011611a436493bd128e33ac342906120a63f24678907688d30bec0f785f30bca00b400d83df07ca244c3698a1b19f606347e48f4d1a4a1414342857708d133ee2f985e507c20f7c675868520c2414c2ac9076922717cc2f2802d00363f2c7b2907d031a0354342460f85f6006c2f2826303de3ef4803891320520f7c815860f07c240b4016801b0cd20db48198cf188324bdc905491385f61ff44f885e50bee0d141858913206e28843724ceb87c60f7c2cf84b5195b035423c4a218ada13d2509c67508fd09fe13f8fc48ffb0d548f943c987360f220f7c1ef1995156620c8a0687930d7c1e441ef8ab215f42bb8de90b3a286c50383e903de244c0b289d5073e14fc2cf8a1302ae17cc2f283e107be1ff410f904b209a109c09a867f0d0a3cba2acc1ef1226055c656815725d227c4509865303de244c1ef83e51992141466687190e22281c4ea83450ab1284e509801b03de008c0528a20942707bc4898157140e10a467589d502c205944a38a1b0b3a4ba44f8834507ca0f7c2ce85050be617941308a130d0a19fc38c8715218933ae503815700d2251c1cf8ce31426363c50d83e9142617cc2f283df0d0a19fc8294ccd87be0f942ce967294432884665c069128d28860ab8a2111c207bc4898ccd143605944ea839f19c6332c50985f30bca19fc3428f0c995b286c0b28cac99c7167c06a8226999b055c1f283df0b3a14146648ce3199707bc489815707be0f940ea8c5d1996286c2ce8505140e1c541f083df0e3242ea665c99703de244c0b289d503aa0f841ef8a0706c619a485d4a2182ae043c5108cc91999288608781ef1226332c0f7891302ae0f841ef83e50b3a157c2828a0714421c5404484071e6d338e38a8f0a999b07bc4898ccb9436059429f4cc987be0f94afb4cb5873e511a656cd5b13a91e961cd8cac84c3167ca4441ef83de1e9427a8a070ace28841f083df04c2101c825426189ea281c2b68a1b09ba098438a871110ce32324b9c41b1e1509861f083df1e1e32d483141ef89ea25cc66582fb03de179400d83df0ace15b438c836d1442281c50d8cc904c21374187900a99970d944ea497389ea25cc0f6853f09ea15b450d8a070ace28842f285f705f61b943698cc987c20f7c7f6905720c6106428d90790e1242124b9c4f50ace28842b68a1b097a281c470941713e2150c0ab85e50bee0f7c0fc8199035a25cc1d3853f04a608b43cc87610a3e1b943698f0f196b106c82b47778eee513a658d143221532b61778349064d32a649c85f30bca006c1ef802901c21a148d3867f110e43747be880d08aa16d2651c40720cd327e1d88336992f127ca4e4c8f8cfe4372646c3e120ce0a1c20c907a98e30f7c82c802d0036063c034893f09ba3f32632c3ad233116ee43e944e89eb13d42dd8429138516ee146842907be0f94503806918b224d42dd8a1713fe31864228c5fa236513a62ec429140d285e50b85b089eb0bbc1b28c5900d20a3421483e5140e24d464f8d15142e1b2427a4c5987c25a4a5e2c4ad0b651e1e3c385ac9323161c2e4498f888e128440b44d989b224d24c5c6e50e59260e223967889df13bc853490f921e))) (q (ReplayFast.packedGroup 6 0x1b9c4d1958d12fd1fee2d7806f050627ac14481ef079615142d88845223644b42bb9137289e26f239dc46900dd1a5e25e85ad1086222c41387410e7a14741b9873a851316bc14489d887c716cc135d5bb108501be135806e879716bc44e426b80d20f8c2a18429126a0f8c2a1826b1a360f2c1f1426b84d60f8c37083ca84d71b241f185430852240439a8887111220343b3869704d616cc1d483c3068a238234bc3e30a8601a42d788fb1262154c4f28d1b0d921cd4443880d0ff616ca1f1c0690b5e226449887fb07c6167c34b47fb84d616bc3fd43e38b5e226413588c511f60f84011801b07c602944ec899701123c121f1c5af0b62211488d8843222e01a4498820b04d623141f0802300360f8c1ef88a9227e372439b91a70cea277cb2386a9014a35044ec48a98b5e169cabe895691471b9c467489980d216ac13583d50752249444c88a3115216c48cc89f3108a213c373863122361d9c39a873707861b2435b866b0c0e0d0c1a29261117e22cc43789f10cd21bb439485090ae12496173891f8752468a483c84311cf222c2b545218b62148430b489ba61621123a9c3450785183e1a792568b43122c8cc454187764f42292c76709b30edca8383432ae50f9637b8cfe850f585c90a82c3233109ae2d0828d03de13646758943051a07bc26c84290b4233ac3078543120e136414681ef11ce10a42b885a119d6183c2a185ad1086222ca2a83a90e86211488d8509050e09ac31883d50e6a1cdc35b866b0c0e1bb42b5886f11364982143c28d03de136421485a119d6183c2a185ad109e1d9c1d48925078509ae26c828d03de10a447385710b4233ac30785430b5a210c44594550dce445c1f083e504d615dc2a084090332442450d426b89b20a340f7842911ce15c42d08ceb0c1e0a1c135885f0e3e150c2d6884311165154373820b07c614949a345a1851a07bc03488e709b210a42b8854307c20f8c1ef893f10be16c438f87050e36210c422875319fa09ac445911b096a24e42d0944f0a4a4d1c49548e789b2217c26c84290abe239c2ce8d8f051a07bc1ef83e50e2214140ab8ceb123e250e21485430b5e5a6248fc28d03de136421485430e36219c2da88470a6a1c7c00d85e504c633ac483891f03c624961a2949d1391247e2148543010e0a6c6b648e780d20a340f784d90852150c2d780391262250c473885f0e36219c2da8843222e222cb458919124a03f4a5a891e89b301bc26c8ceb0c1e16cc422911b13f1217e42f8c8c927315ac66648cb9f2241bc248905a86930ec41a445af851a07bc6cc85af1c9e505c465849b00d216cc422911b220e469c39a8675127235dc3a48c708b5f01a414681ef119612d424d8d99126a505c47385570b5e211488d91a712710f2e2a1842907950d261a4935e920f52744834d99873a501a6afc3af18cd0f363a483cc99f708241d7951493f3469c4fc49258ad62492465c03919f6232c14681ef0946357a6c5d5952639357e33a88cb0852150c14681ef0b5a441c42249878046261a68fc75f0e6d232e14681ef1a3e0f8c1ef8d5f119601a449a96470cea1cdc4438d89901a358e25385b29abf51b426c4d1f8072493c67d4d1d85660ab48574cfb8e921ac20a1c1431b4127fe3a49310930f49f4886490f8002403c1578e2490e3107c21c8f268c8b45448d3463b8e8e172a2f9c9ed02360f122f6c4bd02ca5172294c19f080e3fa2189ce5902790b7633f898685a31c8435a428182c612f416e881a807300e4037c28d03dd00e601c806f05021a1c32282d12cde16cc6af89df108614a4ac8882f01ca569a168d66f11890a063a4940d0be617b434a806f0c8a0a0401c85f30bca0b4434280290036036c1ef8d6300d224e2168c63b076a08340378039005a006c014839d273e037470088570aee15f42ce911f03260b44189463b8c8a00e43438d1c879727fc2a9890080df01bc32285ab0d0e347c1e58d5f077621c431d85a7121e33ea6afd66f23360ebc4ab4d1f8be617b434a8d1f1a7f1d241624d1d9a3a16ca68fc6870c8a00e414085f30bda006c014919b075e353434a80fd01c204f2654c0fd2b2118ee32280390d0e16b442185291116169c69f42e98142571212fc36b273d01be32286872cde17b42f9869504be0b4c15e810f0c8a0a041f0905b205e4084037863b05d127564ec85670851097e01c82812c1a19142f985e50036097c8078685205e0abc83646458072183a2fbc39d27fd0a0624d86872c860a02294c68710862114445882f0e861cf41b983a913be27ac223864509250a06140803909361a1cb37919b0b66277c4ab837310862114445882f0e7a111c24b84930fb2039428a959113d50a06140839b0d4217cc2f693e50d290a06350849b050214a464689d48503126c343966f050114a624d86872cdd0a063508281278a23ea140c2810a861a7c350849b0d0e16cc42188451116446c39e87350dce5742140c0690a5224ac14089bc8a5300e4350849b005a006c29485f7031a0a0434bd49d13bd0a0635082808bef32a424d83df07ca167428286c92d5514a6350849b0d0e1794016801b0bee1b940c98529127e27949888d1e8a5305943698fe4879717cc2f68694850317cc2f682c50d2900e6294844f0be617b41f083e307be0f2c34b859f1b12591c23c869921aa438c87b8d5f0c5a) (q (ReplayFast.packedGroup 6 0x37746fd82ad252a489c6688d051ad204d4023807103d6029202dc7f500b64c8c701405b8002143c9258bd923a6016c1b68dcd10ce0b0218cc001052a322c649850f17b109a66c880051b9200043838269246e0c6463c8ca51916181431582850e261c7c9058ca11926216c35b850f0127024c37643199b9248dc02f8dc90e0e1c7c0008d871b8636846d6860524c648f4aa64285850a322a02fc43b084e017a142c423117d09a614280752a46017212dc0010c0a18046f641f7a742196c3158e1482471eb421c843b1d2500160028d9081073ffc12d400584d2001418b805d918a0ab465c400584d20014026858f0afa020c2298381050a3bd418c80a903ee017423e81228703020c45988c5072a0e2c1c082bd05ae0b549d382af1d663a0470486051dc90e064598269000a23142298083009a189c3018381268217fa313c0630635180e1578d1288a7020c4598005118a0e542c2838b00ea01cc038823d05aa217c04b8cf50702046c31943819d2e37fc3028e04810722cc00288c5010601dc0388453070217fe15784891d01114e2298d1081073724459871f0105114e684841f1a09020e9a08082824715f42c5865e80c716141c5812f08a5001613488b31b920014019c00100660c5c34c8063201e37742438dea80c70ab466e8cd518d23244668403380020e0427b81230066379c75993851d0100ce27b8001055e37946ee85ff1a5618b4031885b090e22742448cf900664e646e640338e6219241698694800b09a44598dc9000200cc27b80051bca0abc75944f7800231e41578c98800b3724459826900660e04000843909ee379c3028037011a001227bc381087200042ff82af246e373470286af274e33e21c0c90f1d310c6e000831b1152379a18dc2af055a337a019c0010e621cbc30d83170d0a1a64b2a831b0066403c1568cd4806700cc0008dcd05830ab46604033800218bc1c08c791bd632f421c82c1006613da1c0c605055a189c634431b800237941568cdc84d322cc6d883811b9200043988603201e395c02286991d3a18a41348913089e1a1430c8e9f06361c7c7494603870237246cd86991b76180c462c0011b0d180e314842b0c061cc448992ab089e217434286191132370245fc71f1925189e21c80370119114e05295f523d90e061c080011bb20abc73042698e3e09a21c0c8b31b92000445f88cf0c4a114c4878627000210ac1578ded07021c7c6f0462780022312229c01b0afa163c23b80010e621cbc31385fb08a623161578de488a70924315862f118a37fc22989f4919f1c4c6e448c5885609a43868ea0917f3a64759842b0e26006c75980010e621cbc3128ec1117e189c31785fb0492382245fc0011bce011418d871f1d5522ce38e8dc891530ac465e489d800237ac1578ebe913301148b1918900861b4c11f4867826a4e5242fcbb700de2dca3fdc04900e61cee0f280a48c730e2c1c886e7067117961a28d0c8b5f130c2ae84fc89eb373c88c8ea688d30e341bf832281a7006c06680d28853006c068923287c33f9c78081c91f7d0f7e065818c86430cfc19043d587aa0f7c5f2854d17c50f7e2a9854917cd0f5656b8adb0a8a2b62146d64b05190f4e00b9228851b3104621854915f907be82984dd20f901be2b59115235501a61a6934680470d0caf0401b8036210c011828d03de01bc034893508d216c450b854318b100e6885861702ae4cb200dc3e100de00e414681ef111651543739117003644240cc941d075208bc10487430046280c28982dd8a3200a6247931a8037006c4ad8023803601bc21485670ada008c014884305ba25bc6a6801b12d233ac1e9896085bb01bc01c80291086222ca2a83a90e86211488d9117038e0f54104822f2212019439a87370d6e181c247800d0a32206a141c35b2bc100a603784290ada159c1468a1703dd008e14681ef09460a0c16e806f0852159c00d896f07c2008c0148105080e3e3a16ec01b00de10a42b689690ace25bc25e828d03de00e41d485430b6a210c4458743108a0f842d4848f09220f4c40d94e712c2318c4a3891885070a340f784290a8616d4421806f0ada159c01c83a9222e0a340f7822f0412222c3a194c3091e2354a4c88dc8037006c510806e83e7129c8d2419585da1f52016c3b9035a0d349af401b80de07cc141828d03de06b4a6e83b9007200b4011801b142e0d6c421888b1272515407e86e726be33fc0ca80a703f107ce03784f500de44b414681ef00de150c2d8884522360f7c42f871f0e221c6c67e85af0bca006c0f98ceb04c61cdca3182dc83e715dc14681ef0a8616c4422911b07be217c38f871b0e0a33f438885af0072219c1d491a503e6179400d82630c724d54b4789868c7300e414d863883e701bc01c802306fa44b4a6e81ad0aee0894886813103e647bca67863985ce22ca2d7c28d00de4ca489b94771a2a15dc1c2911f026212e21efc06f138618e489b43d3897a0f841ef83e9080e3934a2640398b5e01bc01c8957075e08244ec84290ade07bc2b689e50ace27ac25e8543263652f42479198807301bc2d789d9085215bc0f7856d13ca00e425183d31086222ca6e856b01fa268a1e5c0fd29b90a264118808807316bc037803913aa27aa01cc5af118a0f2c39d89e50ff6255c1d7828903de00e42a294bd297627cc07280e90332) (ReplayFast.packedGroup 6 0xc9432b885d22c6011462d8bc11b82366c3699251113231e2022cdc90482194c002838b070600041c880350e220c94382857d008a018c2798057234250ec357846f067608940f44045848221ec5e04043871600141378001072200d46e487110482194c398872f008a1d1c1c18075006a4a0c002806300020e441928dc900be1a9c13d804280bf090432986af2a46017a022c01b0e221c148e6833b254e1a6431240338ca6000434c86a100661892021c01b048200d491b872f0e6209242fd85430ca61abc30d94f50106308c64b8c1c807f01341fe403d8c5618a47654037a62e0cea01ac037246e006c01e8035011a00dc12482410ca6001400087310b1e1cbc2c2857d0b1600fc962862d008a19342fd85fd2416216c3fa92970085011600d858b0b1e00042c2857d258a011412487310e5e14dc5ec87290c3e47342fd8deb04e61752022c0010a1e14446f78043866a356201fc01b000a00dc01a808d04920004398872f07060e4401f861f09f617ec191804304ee2f02021c01b000a00dc046872f0e62092401a803f0c3e17ec27d858b0b0a193429b86c9007a010c022850f17b209cc39a8c0300b7239c43e40459c7a0c2469d404380b6392201fc01b0482001401b80350492194c398872f0086186c01f85fa808700141208605006e00f4046865300863a04316920b10b61fd4394929700d5010e00083910706001419282410c0a00dc01e8035011a010c16080630c5a482c02b885b10c21fd43b682b3252e365400d8249061634d46738d7f194201fc0a681e5005e0f7c052404380020e441c18005064a090432987290dce02346e482af0e925afc609403d806a023412080050002163c2c2857d0b163784720860504d239ec905885d231246cc6a184fb1d5e4d8c01e8c7b062e011201ac08d006e090400280351cb648dc0008de10c0a1cbc73d8d3124160bec18c885d22c6010c26886e50c32011675582af1c5100d60468241000a372413488c51b36011471e862d0c0a163490592a51906217442d8d3304da1fd401a40458c0a1e9c0f5831b0b1a3a2414280450c0a1cbc8b19189008608fc26882fb0dca1864091431b8c0a1cbc6458ca11a62482c17d885d22c6010c68384d10dca186433f8c9883d707ac6d0428590ba553437d8e8a83d71d743d386050e5e18b4698920b05f6217442d91630fea010c94b84d1050a353c372861903d50a166aa826d829a079402483f084d348dc01b41eb9a920abc697408d806e09040468241006e09a491b8e7b083e194c84b81eb1c5109a6000843b084610d491b8ddd191639dc44081239d020abc710408da46e35d201bc241000a3724000831d011a048c134826d006e0a1463c8c93194210bc643861f0d4e215464c82b318d10a16000858f0b0a15f42c5843b086637847578e5b0c3e1a9c42a8eab056631ea136ce410876320a134cc7d0876380a01bc391071600dc6498423050a322c2098336806f000421d84271bc239ec01b9363050a1e8420987e9244e35c2046c2410ca60014000831d052e0e0c2be83910b160c6c192825b1782018c134838107de13f413680011baa320c6f98037055e02347218e3f08da4f1a136c001061631e46e6806104d90e0612d80011c8e32846f68eaf1c2200dc9d092891a710c6e002839107160c6c6e4431d848200141c58391063a423c8488634863b0e2c00280010482194c1498391063a141c19b431d800a3724000838307160e441918bc100c60c6e37d8338863339041858eae85833a241858e3c850b0e2c1c88338848336c46e482410e361cbc6e48005050a1c3c398857d0b160c6418d86150c2213f41608e291c6609a463f8e1d09ae10c460f42c18b1615f427e800109ee0b0418e8de11bda376421883ee8583162c2be84fd1c8e0b041f7431d855e3aac7308ec108621e9a18dc70307160e4418d824906710c6e00d872f0e621eca18cc01b2c82198a160ce411c7210c4641428580020e0c1c88284848336c40028dc900020e0c1c88241050b1c3c19242419b9236c4120871b00e61c3c1c1857d0b160a1430a804d25e2100428081e5014a58a4909428580360e0c39787310b1e15f435186a90cca19a433084770a0e17ec02f910d004e58fa120cdc9000a1c0c1204269800238646e8830b1c6509061c8838b0675018e00080631baa37b41868d2880c746fc185830f1a65017e000831b1ba233141598e2e80b700046f783091aa1001600288b31b6100161348d9100b6372438987070e3e096c002843b00be3ac4701831d0c563ab44318470800b37241348d91000222cc02d8087052a0014350839507160b5c5db82e10a5d016e1348d91000a22cc6e4806300b507de0528049044d018e18e87130e0e018c0fb86a7063507de03b8d0b06da219a031c25b072a0e2c16b800118fa0a546528c9d1942090431785db0d6e195c4bb885d24c21a9c3358c9880b7364413480051b92016c389871f04b60a146ba8f69000201340318ddd1bf6195c42d87e9055a4a546688d05026a11bc8f540639aea01347b480010b1e16142be858b08463784701865710b61fa41568d031e8e31ec15e807100c507ae0008de1055e3d246ba405b9b2209a400288b31b921c4c383871f04b607dc42d87e900b638549298e8a80b7162c2c285370632162c2c28537000207dc42d87e900b6)))) (q (q (ReplayFast.packedGroup 6 0xd64051410b916e0afc4cf40a380ba092c12682470146042c65c8f51196e3d5c0f8897d07620b7c1cc891b073625e41858e9a83e3017408582e71ea9042e051810f0032009c06c810b03e10b7e105892a83e340a4173897d07624e7a085c10f0032009c06c820b014617bc2f3824b004217e4126824703e225f41738d91200e0b7c181810b076e09a41ef821b12f20c247de43038032092c0108027077206b41ef88eb068a25e2085c975021e042a16fc10f0492093419b9201077225d4085d5c1021625220f8c20b07620e74002914a822305847a640a380ba0444087801900420d6c05188eb03e23b42088c10f0032009c06c811104360e7c1ad8979021e0064010824701460b7c90c87131e210b7e47581f181122602088c10f0032009c06c8355041604442f785e70bf209344be897505ce0edc6c8826882230d540878019004e01741718f5501b2082c14e8343049609346c68d9112fa0e9465587df222e1f54088839907723a9c4a44111848e401c10d839f1f7a0c0c4bc405d848e017406281f10222246416f8975073a25f405f83a529e104460f8810f0d3608a4ae080c1018a017405c801900420d647c5811101d23c044d48921126a029234dc1f10182031402e80b9021e0084013869b020e24546f185771262248449680ed1f1524c605c87f1126253544cf493185ce092412683a9077e1f7c445959f0e812456a6a894c8d370dec1dc89150ed225720f8c3b700ba02e408785f50bce092400c824b0042091c15682d70d0a1a6c81f8df1125a07c496e492d86b22462418d5df0671017602e8247055b02fc80982ad206902fe15982b1200d017605f80b905fa20c408e8df10686092412386a505224064803903311d6022402e4831848e3bf41568efe85fb043c00c802101490b7e05c89190ed2261205fc0c10686092412687f7017e245416f82fd27de48041d8892109ea24b217ec9190182092412687f7122a091c17e832303ca590217ec24906f6511216fc0bf01820d0c124824d0fee043c1238927126224fc0cc81e512860ce437382fd122a0824124824b075e08b43cb879d112a1d1434395c9124220c416f42fd85fe0bf47dc4943927e066448a8209021e0e8c1db822d2b8224843cb80e9053a1f2417f8f7e927f24541a1810f0492093412392012b822484074829d1f0a0bf467d4931817e24641a1964090630084af640bf926202e4a4f94770686092412687f7038e02fc062810f0042091c0138831127224d477e8111020a3e1249cc9c50da6282249ac249049a167c96e822503ca0dec19b4931817251dc2f385f9293e1b941239015055a40da495c3b1073a452a48cc0c11235244e06088e2921f09bc8c74901893e295a47dc2531531239e2df8f2691c30b6ca9c826c81b7007400980da91bb1bdcafe48d5aa0a08b2467c53f23164cea462c2ef28b51ece00e80130f6522fe177834d064d22ce9f186e491531694283489d877648ba44cc3a7111e225444b878b0f3a1d9c10c89ed02260f12440c54b10f712bc2da4867833e1534a5d4863877603f411a4861874e217e33f875e8feb0664343920e8fd30b841e047b38b4a0b0407c82368f2b55f43ca8d628f5b016ca2743d18dce0f423d3c209131d1e8688f93b104b51e06012801f07dd1db62a685b0890f101c21f44838906121c3ec888f0e791d7ea1883c48ebb030492682188e231d7ca274605a94e181463346fb86ca07f236bccb10c2d198e3c5911b2b15197e0ab930a8cb7140464084fc8caf169441e46498d1e466a31fc8e70fbd18e6173950a8c6b445c884462f875256b200dc5a5245e006c11c41df874e077c116462d8b324f9a315c78b2236442c89d87348c4f02841014625875227ca308c19f28491816411879881274d8c35b80930f41180e37b81b528391806058804f003517fe88f85fd86f608922fdc5e9069e0bbc2f585df03d9176e19487f906e1175603e91808b1b052417687810345162e23d8ce5201d05ae885816b043114be3a392ac8a2312f428f45078b2e12cc2e544f7834e06c4069401b80364482238c01b1cc5114e00d964487e3006cb3543ef8036491a1efc01b1c4d0e0600d8e36863b006cb1d431b803639f218cc01b0dad0c5e00d951c8583006c8e4428580365732139c01b2a4109b600d8e3a84d3006c70542678036395212dc01b19ad090600d8cb283db006c6bc41eb8036355a0f4c01b1ac1050e00d8d5c8247006ca74408d803645b2041c01b29e901ae00d916e80c7006c990406180364b8202fc01b0bf500be00d802e80bb18bc030929b0c5e18148e0403da2fe17a42264035869e463a019c62b04cd0026004863f1e0900262188425209500160028009006a372431c87051b8500261208653000a0004004829b006601747418649007a2edc3478dba80bb090432980050002002414d803d006616141c58391006e01ec11e885e801300cc0028035246e0e2c1c8807500c6017c004805d23de050a031c075246e002402e88671b4236ec2438da6801300cc004405d80ba364202fc07503da028401b403d8482010c91b803c80131cc400440439b921a9c0008d911b0e0abc6db403d9b42107c6d34033803600d46e48711048248dc398872f04de010c01e91cd00663642022c4bd28b900f61208dc9006a1c1401e800507061c4412d80010722) (q (ReplayFast.packedGroup 6 0x3f416a40278116452c0538111004e006401094170151009e1ce839b06d2092400c824b048e009cad480ad03de1c3c35180d9025e40d48229013204641f416a8f9706160afc4cd41118492091c0888369052104461ce88b1123604449e2411f896a0502088c2470e6e221c3b9821901720ab43538140814f022c8a5839d073600640158027021e0364053811f031a079448c891b12f2044447541e5814e0e7400c8027021e03641248247052a07943528df0823f047c12482470409047e711891a814f043c00c8021014e047c1ce8019004e043c06c828f03df02b435181e5848e0ab47b1411f86d256a2082c009020a0064015811f03ca1664974945303250796004811f0e96173c0828019005606340f781e511d507be3a585e7003216542b493e30b9a160425983ff09fd07960158019031a179c2fc86e5131225e419f8250823f002408285e70032008401585f9023e0e740c681e50ad21b940528475080213340f780890a1d07be00c802701b200ac0c688f3113e238c48995991211079601581050032002408f839d031a1d2c2fa85e70bf207942d288b327c617242cb91e70d0a07bc47988e3121205a41cc41ef83e2272c49d816107310796004810506aa1fda08fc0090e964ffa004c1050012047c460945311ee26e42f38019005617e4372819308a6278208fc1050bea179c00c802b0bf2091c0f281ef023e1b940c982df04c21a141cc863f0cfe240c0b28a088c7f404c187907c87333f247e5867f12710b7e00c802b020a047c0c985e70bf21b940f78009113e23440b28398823f07bc0f28009020a15a4a29889f023e0d14a8385e50fbe23642d1960683df079400481051176514c2fa85e7003200ac2fc86e50326272c13089c508061a1433f81ef1f91079608285e7003200ac2fc818d03ca1b9416f863f124e272c0b187471f9918fe31f816502c224ea31fcfcb0da61dc2287c8bb114a23440b0825083cb002408294531176227c31788a4823f006401581050a1e15a40c98563023e22ec0f28950823f166401085ef22d2179c00c8401005621e4013863f11a2029446380dd02ca12c408f463f8b3244341c185f90056133c10585f5004e098431f85a5279518fe4b2895d12d619fc64441e58e8e16940f2450fa852143a2dcc2e10781143e45584dd8e8e21fa0f2c59927ce082c0828019005617e49ec85c90b96064c26781e507064432004c5e7003204140048569080200ac0c985f90dca043c01080a50e8e091c23a84cd0112486c47944cd848e3c0c77492191e1e13744e54475803200ac0c985e70bf21b9447e89bf13f6114e0b282508013043c00c8021014a1d1c2fa85ef0bce17e42e684b10e76114c00489810492091c3348294801300242dc427fa0aa412c2488f8c83e307c413f42df820a0b7c48443038b2e4b52082c85908ea091c4bc810512361d1c266863f202e41241848302899b15bc3a385ef004241d4ad78989099a4f4c4a4898d1132333c8b4850f20cd041642c84750e8e15bc2cc810f0042009c1458949020a24ae0758f9a90b30db4051463f86da0dac4be447588ea5124a0a88c08c4f0db43134475a89211d21e0c63f078111d642c88ab0b4a15bc49585e7003200843a393d9118e029c200873b08e924ae42c88ab0b4a15bc2f385f906da1d1c33493d91315216642c94492a0e22c41a180a290b31f7c88b888b10b20d0c1d38249124308b448ac199067a22de3738cce90b31f8488d878b0fbe445c2b7824706b64024a2488bb289e559c46888a502fa20c66d58df88fef0924010802b049a0ec44188249049a327a3b8c62f12751cee2f7802122fd1c4e1d4869a87331b4c1cc469ba89e44e43a943998e8e3f92181c30b1d910bf62ca85690b890b7e47995af11c507c60b18165124d07962fa80270b6e51420efc19f03bd047e08f81e51fb210b47e941e5883610847ea411f9dde3bb420a8ef0821706d493c40a38cd256a202ec10f04920064010824d048e07c408586c90146079419b805d0e760ca202ec1f1023e0794126824900ba028c04382df0fee0bf216fc2df021e53b216fc951049a266c181829d07560b8c0928e0f0ee1079608f80a3010e042c36481f100ba091c1d883b9076e59ec4dc89510606266c1738e911d4d047e05181f1021e092400c8021049a009c05287f7020a07c412682490216028c0878019004202943fb811f049609241db82d4823f091c08795c1023e03b4075894c823f3e2c1858f84814707c4b2080a2821707c40518249048e042c3348296821701740f882df07320ec41dc83b7021e57041bd85ef0bce092400c80210bf2009c0528713023e0cf40fe92790dfa13ec8b4810b03ca03640bd86e483cb3d4c7af8f5b1e9e3d847ac842f10b1047e0878019004202940e3805d03e20e641dc83b706f617bc126824703ca06d419191690d3622dc7ab8f4d1eb63d44184811e916f006401380d9264a037234dc10f2b820924123901b200a3e1c34d8fba8e27092400c86ff26aa0cf2085c2490032008401380a5044603647a98f4b02163d5234dc30906050e6616f824903e2093419c80a30dfa56a216fc1f100ba043c00c824b0042093412380271eca36fc8238dc1202a036416f83ef206e1a6c1cc821b1f960c2417389b88d37092481283b9076e57040858f9886072544074899a83e3) (ReplayFast.packedGroup 6 0x18f62aa863c932f259c31ec3d707ba058c31e8cc2932719d4355499185de45e24c7d3eb0ad5263649c88290a3d262e8d3867f110a202c2304989904213824c3c5970c7526162d285990b9519661eb83db0cb126061ec83db22ea08ba4bbc20907ba0f6c2a487d912ed25fe10483dd07b615d43cf822c92fb1e643b0896092f31f7c31c4977905225822adc3a704120f741ed87d90ab6223c3cb95dd28a9156e10483dd07b61f642ad896e92eb144cb5f496f8bb2175c44786ed199d045610483dd07b615d43cf8793045e045410c496ba77620724b4d3e9106925861ee83d9033e147a4a6c5a72835252612d823c8203040411e494385de0d2c97a9373005d0b5e1db826f05ae092c1c68343060923f647e8b168bf3445c44585f8927f2f148af870092730f6c1ee87d892370edca4948fba89e221c406802a91d70e0498480b6914b3dd445248d182da0e02458c5a5055208e2236c46d2c7921ce1d88cbf292e09bc1c686e72b620b5a430c3ad094e1922419c8fb18451ece02a957a8f4303f416c46018ade0a2a2adc55b106621ca11fd1d1047d002600489428bf7002449f45ef801224e2294c0090c0113de00487b288e3002427b401b8012006a214c0090bf50fc600487a08703002421440d38012034a18ec00908e10c6e00483f0863300241c0431780120c72181c00906350b0600483188553002418b428580120b02139c009050909b6004827284b7002413642498012096a120c009048107b600481ec83d700240f541e9801207a20a1c0090285091e0048dde82470024091408d80120232041c009010501ae004806a80c70024031405f8012017a017c009005d04162cb85c70b06321406a943d0605029e2239166814719d48ea405d843e08841bd80418aee08e2010c4b7027d00661d691228013028c02e801912fa002412380a712ea0e94010891b12d20a741e28d8d0fc2446c8d389852c5203541cf80bf056e25e2010c01912fa00240538975074a00644be8009048e25a41e290070ebe1f841598d7a801325240048993004200644be4021848e0e9c010891b00821d7c43080bf130a035402ec05d11610086010804185c209244ba4021874e091c80391f1078a468c8da82a90efe234402081470ef90026004897d129a48b2004c9490bde0084004859912c223ac08287471ab626049f391ff22d214a44c6496992fa592417088b1014e25d24b2c39f2c512586082948d001125768d3867f2801256e2d18563057d248644591171241255ea05944e92a3471c2c9494d86be041231dc5a5096218ea48ad117111624546fc49478986157429d4943863224fe2ce806b29e519b6359866d0d6924ee3a393e69273040407f802f062e576249ac66912630a64025829284fb091c017829f268609f2496c2f52901217602b92ee8c53217431449278de20bdc19d491980264602231c67f08c5016639380590e59244e25891fc921f130ca7745fd846e08d42bb85fc92130ffc200846b08ca139c2c94903828a072c0d148fda89e2c7a266c4cd27e923de1d495b491e705a402248e38332483a459c8b315aa0d6c4718bdf11e6210c2d8854b17a923ce1d39117111608bc884945528f2144c90a82c32bc22ee2471c8b315aa23663019237021522ce1d388b311b216c4a5d8845109e1e2c3b3875317860bbc36b8343039639d48858b2c91b30e9c4338bdf118e2f0c4d98b2d0f9b2344a8381d303b21f3488448d18fbe1f8488b878b2212073488548c7874e23063a987df0fce445c445880d117708bc2d9848b28f122ce36486e1178651043a948ab9fa2072479248a59a3a3daa44fc4b5218509ce1a782728a23151428845bf884a16fa41fc42b107d18a6314913283cb16540f2410b86b6042a036c04900d91e0600b87808b5f16542d74267870e099a163c2e1058d22662cd8cba83db0edc0f64273876e09ca40bc209102d0fc61cf83f090b30eb489248418ada21023fbcd8f2c9d099e1ca82668ee30bdc363473babc21f7a38cc3a724e51c36af08b248dff4cec3fc853e8daf283c2d846a7874e2ed234dc2f5034e480232fc74d262118fe1d494a085bf0ea4a784249876e0922125c2df2a0d0926124824b05ae0b543438d808bf327b416194788beb0ea48d245e7899e4f2a2eec4e7238d17161ad95708a1f1b4436685dc899b1e2c422876c88eb144c66744538a9616c21ccc3b923190446364811086df51ec2e2433f8112110a191c57f13210c46195871906450a4638686ff0651093637382058696243a004c3a9077a002410283430522091c18880a30eba0b84458897527ae09344a44311a40e542c36487e10cbe0ca2181c4b3060509361d48249049a5114188837b0dce4e0a188c249049a091c19e833903320dec11683230617197c3cb4205877a00241a783bd00120a4412383a9040a503c36b42a9840e1f7c3f087d50f160aa410c42df8fbe445c44581f0857f1d1c65742ad8cea1cda148c0a312350a3e1568f63017f02fc7a882af1ea9028e1ac80a284a31a6c1b78310840b51041e141f193da5514a3c41ef8332147a0f2c5a30aba1712088c1572239029e124824b0776029a06cc67529e100ae2a985b0804f36243f34019876200641c194048033009c3a49405015a0e741cd8369281a00ac00c818d048e246c4bc88eb02c23ef41578fb8814f))) (q (ReplayFast.packedGroup 6 0x26044fa94a5127927d63a585f69303126c1d78981096e08244fa88c91142153c0cf863c93eb1d2c45c846b1282285432f856912da17341d7849b1302504c46d48b9917250544fa48b993ea081c23589fb142a27f448588b912fa259c29981990c7925f61d7897d18cd27ee3a5856927b21694a09820708d60f5c1ee83d907b627ec4b6895911d222b4044854f0fb22004252843e93f711ac1ee83db075e1f643cb957d11b6319c45049f5840e11ac08a89d713c627a44fa89550b4a27ec47c854f0c7a066429549fb8b2a27e63a3860093eb081c235811513d20f6c1ee89f513ba15d43c987d90f2e0ebc63388f90e0227da4fac1150ad227d44aa83af08d604544f4820707ba0f6c3ec85750f2e1e4c63388f91bf2442c0cc8157012127dea2488c293eb15a42d282be916f0ebc10383dd07b61f642ba897f111e1e4c0cc93f5139e22dc1a4446b8ac611aa4b5c3dd07b20f6c075896a93d751e44e1c48b13d911ae23585a3022a27ac23585a3290e04544eb8599125e50a44e188c293d70afc4ee446b8b4611ac3a5886c88d70f5c235844f13d61d2c83a905927a6465c1fe907b009a10ec78849eb88d61fbc49949e1896e229a4e5c44900bd11ae3a585a307ae41d482c85c927a6173423583fb2342282c30f8fcd09b6421a4d1c3af1301265e5058ce9120926361eb83db128f50ac8d3463d87ba0f644c64507a652363c485446381ea01ac1304111a2361e2c88581110e690a2e2d18946842f0bbc1824115822a512410b4105abb6041210bc1150a0e12dc10b84630b2e52a431e828b1346272c2688996939718f425b84630b2e52a410b89a328a6259a31ec98708c712dc10b846313ee24dc4e5895f0b4a019c31e8a0a80cf15a403349cb842e118c48c89369347272c48cc20907ba0f6c40d89b90f12330a283c11508c624142598597042e239410383dd07b618ec474881b0fb21e243cb8219296627b210bc46307ba085c48282612c52055c1cf88f52852150c2b4945d1215085e10b828b8a8650a210bd4530b3212dca5484630516141c506821712bd141e2cc84b701aa09843a384aba962141a145c4b71379045608a828b0e8e158c2b489188517165c31d81150ac604542a1856f05162284456821711b50a2e08a856f0e8e12c4255828b13d62802255c54307ba0f6c1458209042e1f643cb89f885170f644ac88e90112129487192cb1e7d045625581150e8e0a2c2adc4b10b9914e623a897e8517118c4fb88cd120a283414585951416151c4f0428b88c627dc3a3860113d6257a08ac463022a168c3a382bf10da24da08ac46309560a2c2d182bf075223344af811513e90a2e2d18747057e241414581af0af214ec29c864b259d12ae25585a508c61d1c15f89f7134628342ad8555121e282a2adc463119a27dc04481c70ab5268e23185a5057e23344fb80890e8e071c2a7855a8957118c4d188c9119a22b415f85a30956236a4d1c4631346244c4fb49a3838e118c04484a513ea257c25882bf1346168c2a7896c8ab70f5c1ec855a93470f5c1ec89a293e300142c949eb874e12944c049bf900626fa4d1cf3b21be268c86849e187ae0f6482e904f13b3102c8c085df00260ffa4eac3ff0b5d22e645c85550a9e285245cc90b0a8e24322adcf4321b2268c87444638ab613444ec84631172126c25b89e112b2275445689f1122d27861ee83d907b608243ec881313722284075849493730f6c1ee82091032221c39a83a90fb21e5c3f385d90ba6319c3a9896f24ba1b5245cc9b923f912ae2a7821688c727642ad84ab293e02e41eb88b912b2127423148b987ba0f6c1048819110e469a255c4ab13c222e2255c9b9122e24cca14820907b60f7440e880b0fb21e5c40c87e707ae229c25589ea91730ea41ee83db040e27544d4897f10321f642ba83430332225444387e70f2e1e4ca3c8ccf0e6a542c4f6870122161b9c161830d11724d1c45e49f9aafa23a24f8c9d90ab612ac1d489f1130223a24f8c0890e8e27c24fac3a7130127c608789f11b1e0ea41ee884b0f3e1d9cabe875312a527c61eb83d91d1a39bc4d18ca68c97192c91249e58ece185a4ecc5a50ab616544dc9486931f0f741ed898e8ab7156c4dc844f0e8e0f5c1ec90d921d20ff41fd8013268919661eb83dd289e1b4c8de455b8ab6276432c85470aaa27842d289b90e8e21fc2e4857913e2270c46d89e5114127c6472894113cb536c0d789dfa44614e437992248cb327844648747137221fc2e68933093619624ecc55b13722764a1488d293b327f44dc89c309ba24f22adc9d90ab6259c4fe83a9137250a44ef455b93722794a14855a93d727b422e81132a15156e4f585990b561d1c9f389f10a8e15242ad49f19d8a236a4f5c59912b2151c3a393e712d927964dc89e113ca27ac4eac9d512b127ae10383a907ba0f6c40d897f0f120664ab2910b19861c0445e81570df622824f2c3dd07b6245c45382090fb21e5cabe49e1937250a24efc8d309562606075898093b31d1c4dc907493ab270c45649cb9282085c47249c9893a416a4e2c9392719265e48b899711d1270e2558658937f0f5c1ec8089087d26f63a38984937315a42b1844f0e8e24661eb83d920ce246482c49a984120f741ed948f2a0d268e026899f80ee029210bc961042e5a2a48cc91907f9266e1a2929d27e9) (q (ReplayFast.packedGroup 6 0x33c14288ed29aa26b24d7c9690b3e4ca4aed898907ae26bc42386d31b2e44ac6de49af87ae0f744dd92e902ae138425396ac93130f741ed85b12636213c1b9876724e526064168969822a237c4b489710412260450c88472652274a4c0c11519d227bc4bec2e712ef0e9c94c4969822a4ca4aed89d30cb228640be8223127b527c1be80cf22e60a14017837b0ada24de979823491db0eec12d8234908f0f5c1ee83db0da625a20f7c1ef11ca0f741ec88ed0dce14743b08847022a16c448848f1905a23a2476c1151222366447c83a923461ffc8cc88ed06861a1c08a8911105a23a41dc949305c223c245bc8350772167411a911f036e160c1c088eb07e120d607c94d0905b0f741ed828984124c6a0f7c289033e20b40f788a90dce20d2454c3dd07b2147445c876106e6522a41ac92f122e0d541dc819907670cec1be940683df0a240f78509076520b628481ef0512067c6cc882d07670f5c1ee83db26361ffc1d98d971b52072c2798d20905b06644aa83b9046a0f741ec83db263617546ce4801868a1ffe1ee83db0dae0dcc98d45f78692259a2adc3d707b612b4295c5b118ba117226ec67f08c10a260f783d907ba147c3b088470b6107be1448115128a07bc50c43f180d649d20f7c11503de25f44b841ef822a16740f783b907e2237c130818702ea118c11a911f29a20aa4235c58311d5118e07c846287e304546c789d31b3227bc1dc834507520f741ec83db19561f7c41788270a3e066411a80e522ce28120f7c1150b3a0f5c1ed8a1103de237c1f884a11bea27bc3f880b908ba20144b084b91ca507be08a8d8f13a619fc0f789ef08b70ea41a2843fa28a469a0f7c59d07ae0f741ec83db0fe24ba41da80b901961184035880501f2209c0f7823487e30454508859d07ae0f6c2508df513de1fc497480b909e611744028da912c10cae1ce83b507e10a2608a897708b625144b8846b0512137446f4289822a14ac50882890aee15f419583df8cb2274a195c4d127120f5c1ee839f2c6e479421f881f09c2055c195821f070a0e3406593b107bd10fe284843e851304541eb83dd07b619fc64489d3073e356c11281570172138414484608a57045426e88df2c520e7c2f689d289bb1344284811507ae0f741d9825312c2274c40f816509c111ae28484d1022a0f5c2b8904e88b7116c26885090765116e1ee83db263510fe4b083b3822a15c46d44349876a01049744115822a13741eb83dd0766116c1038961103e0d2421f85470c7a138426f819902ae05a436485330f4a254a21fc11509ba256429981990c7a1524a0188fe86930ecc26e845b040e24e43cb89610f1217dc08a83af18ce0d2447f956528e227021a4c45b075e0ecc26e820712721e5c6338961103e1ffc109852b022a0f5c1ee83d90a8e10fc31e88b909c2021c0cc86e702ae0d241b581f888b70ecc2fb811509ba116c23589330a8e156c114893d096247a22adc933022a0f6c48b855b19da22a441680e5114e1d8c8b3446b88b6165c1d985f70a56045426e83d707ba197c974946d02ae11ac4ac88ad0a8e260427088e9137e2092235c11508b6165c974815728da0ecc29584dd07ae0f741048961103e13842a3896b1191116e1d985f7022a137422d89370cbe26044af89771209116e1d9811509ba0f5c1ee846b0412116c4028809104e208c2ad85990cbe4ba44ac81570a8e13822adc11509ba0f741ec8933122e151c0f7853288b714ac1eb83db08b511ae29583d707b62584402845b8cfe116a1d9c46b0766250423581150cbe25b4104859925d2055c9dc80b90bee14ac26e83d707ba0f6c41a881d1046202c270845d0a86156c50643b38bee14ac08a846b07b20f6c10389391026125424980e50d0e1a3c4d783b322e24f922fbc74b022914ae08a874b093611ac2958a010bee11ac50085cd0a86166445b89328a57126c29585cb0b4a17dc4004981822a0e749d945f78b9616942e68543022a47a445b85f7127b245c4be88e4916f045410388b90c7a0ec41aa93ff0dce0664aca480189360454235896d094a127446d8a0d28da250445b893c8a57126c2e685430a550d2608a84dd11ca05a41a488f48a5716642cb852b0936045426e846b07ae0f741ed88351046138440081990a6626044a0891723d2067c472498189ba0f741eb83db106a208c26f86c909c2055c08a816302d247a43d288f4927b47a44864801822a1374235863d128247a40b1890c8a57081c24e8936822b045429588f91002500c4aa4801822a14ac47c8981041211ac4f484dd13ae151c1eb83dd07b20f6c3ec863d12c2200449e4981822a14ac47c89d7094a27da49ec199103e10fc270808706b65a22293c19901ca149a295c11508d627a4295892f040e13740b183d713ae151c1ee84e1127a207a4b0c3dd127b0f6c40d452b89ba11ac08a89e913ae151c1eb83dd127a14ac4c488288a5711ac08a89e909ba275c2a383dd07b2258428f895503321694295493d8b32137408a815702ca356c4dd48b987ba0f644e244dd9172045449e89e3125e045423589e90ad2275c1ed84dd12aa0824a1488c301d627ec8b344dd8ad2137249ec8b90e9626042d2865f27b224f24c0c8b90e9626042fb891693031d2c4c091e90bee126c45c83d907b6280c24a80eb13c1280e10489fb9272204a4c0c8b90e96) (ReplayFast.packedGroup 6 0x6ce0bd81a928ee0e040d9809503f5175e1ad820280bb0174a6d817902da26b2005c1ef07ba0f6c4fe800b13c6336c4b382091036210c195c4a30b65002e0e38509001e002c1d494df12ce25fc195887524fe068a195c3dd07b608243ec896e83df024c2a181ef0aae154c19594df12ce26e46cc89e286570f741ed832b04120ebc40d87d91086223c3cb88ba86570cac1d494df1b322552195c5d7065625622ebc4c30b3a175c3ef87e11116446c3a087350dce1b24280818712b2130c2d395e30ba634f409145d79b1e27043a989d68ba7169c261859d041608dc88f85ff02460e2c94944df93861d0a144c29d003107be04981ef120a0a2433f898c863b242c2a888fe851307bc24f890483df07bc450962928da0e7c47c88f50512537c474428987520f741ed820910361f7c43e95072a161cd439b8301054e1d420f7c54307ba0f6c25385b31086206c6e28da30d521d24b5188f8812707bc14485f70f76024c18e94df11e10c761ee83db2636159c6d4405d835e535ca6d805d070a0dec07c910d2c320e02049c7bb07ae0f741ed882d01264c6c2d8884522361cd426f946d1b2e36a43fb918b1b064ddc18e8d21061e254a26fc5b11092200c1eb83d909be0c74456960f12b1137e0ab87a507ae0f646cb8da909e6234cb0789fc8127174c32c84d107ae0f741ec83db263616c43d2884902ae200c04989bb073e137c461960f13ad137e1eb96291b2e4e2c10f409387ba0f5c2d888451042137c364884f0ece0f6c98d837313e61e940ab84d1038e001c2eb87ff0686024c4c485d9196a1ec22ecc2611b2e4e246c145d38bb2174c4f145d98b3a20b43dd83d707b216c44248d1f1006174c4aa85a70cfe27744eb960f1186035423185fe8ba70f741ed931b0b62211488d873506e627cc2ec85d70ba6200492f86d48f771eec64b8a0c8f8718f4a4f47bb87ae0f643dd890d0f86236c2d888491006583c50047c3a8da58a44f4839f1002273a3ddc82d12da4ca44e78659127a28523d8c3a9117a1d4c45047a587ae0f743d885b08bef07bc2fb463d8172262a2fbc115143e149ca6f89708ab704541a2912d1221149e1ee83db0412149c07292d313d9149e10483dd07b6149c34393eb28f1149e08a806f136a0454a5a8994863b169c1eb83d9115e0ed442b80b104720c74029904f0a5a412a26ec4c30abe53ba265c529047112561ec83db092511860d7856702f61bea195c5a706550f7e26581b902e64b92144c115128a07bc4a083dd07b60f7c23084950512245a24ac8a7125e0f641ed85a7076a447c65480e506ee248a230c115128a07bc1ee83db263616c4421882f1282082448b8115128a129cac9834887bf04544a2882d122e07bc4a087ff06860f7c4728801132224a21efc5a722590dde347856b102a12621a4c3d907b612520f7c34906ee24bc1ef8917076a07bc45486e706d606b46c543df86920ddc49781ef041218f445c836b03321b9c1d883b286ef04541a48945105a04541a4894508c20ddc1ef87e688c30d2408a89450f860f7e40685b086ef0d2448b81ef075222a437381ad06b60cf41328377114e0f14172891d19fe248a1bbc917035a537443180e512461a3c4c7837705950d260f7896909ba0d241ef8461192e2332230c98913ba12b4a4e43df869204541eb83dd07b6237c50889ef0cfe03141738461101e202c3dd8d6f06ee20721a4c3df022a0f5c1ed885701720d2446f8a110a4e14ae250845c8a4f04546748a1907ae0f74404882309be1b2436987a513a50d261ef8857017233a41eb83db0bee0d24466849f0a550d262ad84a707ba0f6c1a4882912bd0d26974857707b20f6c1a483b50a4e447a2adc8570172156a2fbc0b907ae0f741ec83db11a6282c256845d100a209c40d851f041206642fb43df82f605f408a83df02fa05e41eb83dd07b64c6c1fe8d9687bf0f7c50c48298412332226ec96903de13746748223293e0df41bd80d10196144405c811507ae0f741ed8829142225c4104882b8cfe206c4028460905320b44d54825834e06c41c04511a2e626b4142823489bb07bc4b48847105205b40bc815707ae0f741ed882b09c2207c41288271016144405c898109ba257a4c0c0cb135a0a1497389aa8a2305b40bc81150a2226bc4b8451182f605b40bc815707b214440cc89810bfb26b42fe482b935e259a414c3dd07b220a44b38a0b137e01740cc851f1056469a4dfc0d1019626fc4d549e18da6137c43b9468905327841ee83d9135651dc50188290a3e066402e865912a5280e1eb83dd1042446c26f86d3234e271a4d5c0b901a2032c4e2828510c6262c4ee89ab13f70a7434782e113ef579c00c498b87ae0f6c4c549c587ae0f6c4e249e187ae0f6c42b80b901a2032c4df89c59316257a4dfc2850691211e4b481ef041204541eb83dd07b6211ca3b80b91036201441684dd1421211e104882d022a286442389d292d307bc08a859f12d2321406a913704c2576c0b6846b137e25c450c89d30412211a4dfc157105a2602235c22506f626b411a85ff035611ac14249afa9ba26b641a80f5005d26061ee896728ba254a4b4c1ef12d220b44c08ce912d226b449e898912a924f60be893c935b05f4456893d8446576c49e49819302234c9948659117926064b489810b3e26bc4b395db1312278c97487f102da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c0c48a18820f001c103810712c21f7a083c115020e244400387fd13de18bc4e986e104360ea4a8583c306860bbc4ca82e1065a26d493685ef109a087614f82a8843704543fe89ef000e041c488891912e1062608a8007020e244410383dd07b64c1c6614107822a001c3fe89ef0752081c1ee83db103222543a181070d1e26d2083c11507b60f74003820710361f7c3fe89ef0752041c1e1414d896a04f2083c343022a149c4b887fd13de001c10383db07ba206444a94550dce561c4ca40d78d9222fa049c4c91c61001e08a80070126062450c80d7143e151c50240d7800e0454049814d1222041c06b897104361d244f7414d822a001c0c48a1901ae25c410483dd07b605344e99439289d053608a8007128a024c2a181b304a6237a083c115000e05344888115000e062450c80d712e20824049854307ba0f6c08387d910fa223ca278735199e274c36486e706ca1c9a0a6c007022a035c4b881891432024c0a689d304364fb44f7421b87b60f7410487d90f2e37e40e989a8829b0f5c1ee81650da6139440f81078412258206bc115000e251406b814d13de041c11092dd043e15dc508839f13a6262c2ad80c511be10242dc89b4820f0454003894501ae062450c809302ae086c1bd8387044a15dc2bd810713a605ec0b98185122212542a48233143e02dc091421b82ae0454003814d13de062450c894501ae041c4e9839f02f605cc0c28225122215dc88f821b135a237a0a6c007022a251406b818914320ed442b87f10aee447c11c814d02ae04540038945020e274c0c2837681af045400381891432251404980d702ae087412889ef06e6287c2a48911226e041c4e94373876a169c26588ae84a3045400382511222001c08a81891432024c2a48a1f0b4e251410d88df01aa0dca24ac377046d094608a8007128a035c10e913713a6055c0c481071431035e08a8007031228644a280930a8618f4508859f01ae033c8868d5b06fa0dec4e9810702ca244414293a907b1086e08a80070312286412989d30ab609420c4c115000e25142ce81890436237c110826106e718f4508421b822a001c4a2859d0312086c4b892e913de024c2a183731222088c1be837b293e45cc6fa8a1107b3576c067830f050a24da1b9c007022a024c1ec8373143d0f6608a8007043625c40498543121d027e04f93f7013200ba0d8c1b1061d086e1048007022a251424a850712220f64a4f821b11bd141e003811507ba082424a8a1110961d9c0c489450b3a4ba46c789ef13a60e9c3a944958312001c08a8945092a098446f44959346045400384a514090f661048115142212844b5421b81720454003894507ae0f741ed80d5105628420c4c115000e0f644b889450312086c0be891109a226e4a0389ee87b3045400389450312061c0ba837729a222dc18788df1d8a28421bbc11507b20f6c072825b06ee26d21d1c21b030e174c294824900fa25320c4c115000e25142ce81890fe227ba0c4c3a9022a001c0498543031225c41d1890f143d0e8e08a8007128a05f4488809306e7153c50243498b4e048c11e4189822a001c4a2817d12220d24508818913a60d1404985430ea617943ef8a1f222e46ac4da8dd711aa08bc46f819901ca12d493b9551027601dc03543498cfe045400389450312274c0be891101c750c43a94007800e038c251893281c7001c1b989410b66210c417834901ca222c1d1800707ba0f6c2b5881b12460824071891686e716cc421882f092a1a1c1a480e51116001c1d1809307b2142428383730412245c2b5874112461b9c28981ad229e09ec13c91691ac9141e49c88448747001c47280930aae24ca187c0cf01ae00ba184c8f90aae275a0f7c3a70be616ca083c3d707ba1b4ca27887709c9002e30f83fa800f024c1eb800b000e15342a2810706120e8c2888a0b132e141c6c7817d13ba07bc4e383a91b2e34841738ce523e20c3c6c14511800e0c243e180070a9615144fe45079416257c466846b8446527c1be837b01a2032c28843098a9a152c47f4107800e152c2a2854d020e11ac47f4107800e15342a2854b0ea2041c28383a90efa27f447f83d71b2e33946c1817d1a4223244e08309061e0b9ca1b477d83de23223a8c007074614e62a5895887470f741ed820927d60e8a235c9fd19d2275a083c8ff001f098406a859f2bb605b4235400787ba0f6c00389e90ea2236c29c810722b60f5c6cb846f001d14e600389e90ea2236c1eb83dd07b628342568bc51086211440d88071b2e14e422e890d017233a48d088568ea351b45068659940e17de42285d9a236469a003c0070a72236c48685d9142a1f0c6428a0c800f0ea40f78539000e28542ecc5511401003e2538da2800f24341eb8d97001e001c2688d8f02fa339469082e71b061df48f845398aae28021d1c3af0a7107be1ee83db020f206c4218d62801707bc1ee83db0016088ca4f913506f602e436494d70e6a21f4443881b101a08244e280d51ac622b2005c1ef0126150c00585d9035e535ca6d805d06f60e8c1dd84610bee01f408380b1044a15e491186e70e82223c44a911b101a513c6b188bc8bef0f741ec83db0a7a1b9c3a0888f1b3a1f622ecc5510a86176489b85770af225641ee83db04120ebc3ec888f0f2e33622ecc5d9041225622ecc3dd07b6206c43e944f1381) (q (ReplayFast.packedGroup 6 0x7769ee8b0c8187030c9e083c682031b4c39c40c389be0f1c0578b5501864c0c5cd40c3818612c45aa85a5015e1d1c48986ef0a8630fc61a8cc302c602243c4878d111614d40ee81990ad612945fd8fdd1e7e0eec080927c81872d540578c3b000e1c043c988890e6a1b2406186090cee19ec3c685350f1e202c3c4882f1116081c4f384a1088e212c31b845d09761ae441b874f07ce13543f68c3f0f96165427e800302b2052c2a1958107e920f60b196a69013194c39144df878e27d426f479b93da1e6c09344df89be0f1c5cd8809015e0ebc6eb879d112a12c461a84a5107a51e2404c809015d20f634380af0e8e14bc61a80ab01123cfa404cec51875197e9c591a1238518ee82c85c3209d137e1e380af0cbe1664762863b18750f1e05787fd10122c446218253185e0d1417383c70fbe222c1d4953b0e821a24346800704a630bc1a282e7078e1f8488d8a1d01c61cd433e86cd09bd20c65818551161920260578809094e20b40574815868a2f1a404c8150ffa2024057883d106118de346873d0c6e124a423ceb5073e0bbc1a794472a861e04181825b2aa120f67628c3b17a20d6413789350bde5544154958890632064057482d85ce17d2415c3a90eb920563fe8815015d20a63349190903321845fd4815a9922d5417385f5095e2d72407c26f2b05202605787fd10122c445d88c4304a630bc1a283a709ea54ec3a98c110d0e1f7c88b89ed01ca52d45f34809815e1ff43ca8b9b10030b9c3ffc4a70be91fde07482e51d451fc6173961a8f870df49c842898d1e0a223ddc74727b11ec61cf93b70b32356c0c287a5877222c4058922e8efb1a3c24f93f28c7b0ec41a8939e86bf127c126c447235603cc3479128815f1df451a80af14b60d7c552824d1492197c54785a50a0e29e444e883d01fe18f23bec0af14b60d7c552824d14921d462cc89f88c7b02bc52d835f154a0934524859906362a1432f8a8f07521d4c3f0911b234e18ec54e424d8c7a2a3c1af8aa50fde2a742cb80af14b612c41268a350ade4782126c35f154a141c53c87ef153a02bc52d85a5049a2a84377c569057d09363178a85015e296c1dd8cc30f12222c535824d28a918f61af8aa5015e296c3f78a9d0c3f165c2588bba8a7323b406782848a0f0ea42b582e12221137e930958486bf141c53c835f151e29ac33484df0a71183e37385f38d0e246a2dccd1f0146466229cc3a92cde5a8c34385430c4a1b5c37385118686246a1afcd3f09be1444524853906bd156e24f868f2cdd1446524850714f2144454784df0a7317d42d988450a4f1e2c88d81208a231ea4542940d149228d49fa878b108a143eb0885b08a0f0eb4347919b09bf128c54b4495a9fe457c50343dd85c23972057c0af00de29e2057c0af07ba34fc547849514d5132e37386c90e5112561d7835905ae0c14343838d0e86213444a80e50f3a27b210bc363042d0f76524831d14d6445c44583db84de07c218ec78910fa0482057c0af063a2a3c186874715490c76547830d154a0ebc1e287df11161d0c88b89ed0fc2446c8d38a9d091612c4838430d875e0f143ef888b0e86445c18e89ec858b1d3416240af9a7e0f6c54283af11ae29241868a8f078a1f7c88b888b1bf227b43a0874300ca18c400383c50fc21e2c8f8875f0432442c33580af2afe143a186c30d154a1d3481c430d87b62a1452483af07ba2a3c8da91f111ee0c3418e957487bb1d2481c43db8f522a3ca8587df07af0edc177860e86ef222c26f435f8e922a3a18ec48b0f9d0c261c3925684a30dec92b41078b36034c1fc92d681271e24421887d0432115c2d940598126017a01cc0a10275001e00383dd07b6081c40c888728ae0c7401c830906d6001c08383dd07b6081c98d85431032221c128879329ce21143a48059032e27f218ec03906120dac083800707ba0f6ca7388450b66126c103931b0a86206444382510f26442c10c815701721cd439b84570d9219d4b3e831d2326575c4af431d800e081c1ed83dd020e00e4184836b04a21e4c885815729ce4c6c2a1879710610c261af83dd07b6041c0038309040e0c7498d435f800e041c1288793043202e4885815706120f741ed94e7108a16cc24d82072636150c40c88870e6a1cdc22b86c90cea4d444824309820e001c1ee83db040e4c6c2ab855329ce21143b6854306120ebc4fe8a01121e2562184c3dd07b6001ca73888f0e821b9c1038819110e515c083800707ba0f6c103931b0aae09443c993f50072150c3a4872706be270201cc107000e0f741ed8207263600e4184800707ba0f6ca7382071032221c12887930fc20ea41e281219a5a1cda01cc0390242041c00383dd07b6539c42285b30f2e223c4f589548243041c00383dd07b6539c103931b0f2e04840cc81b5221214e44b6412187ba0f6c083800729ce0ea412887932216055c3f083c30686081c98d854303f900e6003810707ba0f6c103931b0a8609443c994e70fc206b409088630072001c103837682430ee40d68107000e0f741ed94e7108a04846b188c28243041c00383dd07b6539c42285b3040e206444382510f261f8444783a928aa0f0c8858219078a1b9c1a1812126be55ac45e4377931e2682128c007040e0f741ed857484371c94332877100bd062616087250cca55e402f41158de61bbc02f4107822a) (ReplayFast.packedGroup 6 0x72c44d46ed8cd216e219fc4a713210c7e257833e862b0c7c18a46cf8b32517a35cc3b9116117b62a485ec840b0edc1024429876e10a226fc60709bd1a5e1d388d48cef151434b4321877623820eec1c7064100460ee80110cee128c57f8bff0d7201bc5cf46b997fe0e942b588970ece1d4c4868c1c81470d1405180e28cf70d1436b46778022192624f84a318610fb60b096a683bb127c008d4df0a1219240ee801107da23bc1d385b3108a213c88d87670ea659bcb1786310d9e26645f687370e6a19dc33d86b88d9f58bcb3786310b66211488d850913661bb44d38c070e6e1cd433586cf0d6e137cac246edac5e59bc31883a70b66210c88b822d0336213c3b38753108a446c10485090e6e1cd433b867b0d6e1bb443782ed08ba090c3ea43ed957a0ea4b3796250b66210c4229117223608b403288bc8023004447783a70b66210c422884f222e1e2c3b3822d07da20ec59d48ef90762e02008c011157902f61a2953a80230e9c57188ef155616ccb128843108a213c88b878b0ece08b488582190c2e05140328903007602f400841dd8c92265a063c7350d6e086439b80c7017a19dc33d81dc87db442c0e5950687d70fb41f581dc935724b41c049a9874a0b8442f49a38abe20a23ebc3a505c20f12324c3ad0c9112863eb84a08bfb048c11c45d38b3a169c2e980d10bfd06162d383df030a034406589ad024608da0c2c5a707be06142fe8123135a233210fc7870ad506161cf8185043d26860628bf6932f20ec5fb49958d1e29d24c8c49f1515233688f8387119a17fa051c0a32a75263ea1786df00bd1c1e383871f0a7926361498299009602924c5c06f14790e661cc81c12ca65642372c6e50e491be637c95b8931315dc9204779955224fc56a41278b6a1de4093433f8aae0cfa4bfc4c3130225fc0524981809a012427f497f80e601dca0d4979999e2af2264c4c912f124b60dd892c92f31be43b84025804a005cadf834892e7073c7744971a43a3ba478081d91e11065e3cb91170f16446c421819692df083c8c1496d81b64e52336c6b30cda1a524b5cae50aa22b82081d5ef0206064a4b4c279038649e24b3c56b0d83223c360889492c3241c2d8495f8056457c661495981d603b45be432785de1bdc1db834f00d24d7c193955923592556177834f198d20a61b1882891f315ac51e48d38d46198447c45378dc6234a040c4c30a6e020491a48fda2ba23f24a2c3a91289254e2518a54929b128c5214949894629fa4a2d56d0785235e2af95e30de7157c37988d6928355b4422493998662d3cab28c12926f06bc2d389de909721144278767109524ce3348b24925f56bc6094929a0b641ac20c8427209a013478349239742154c561491d923a248c20c89729247417c2198f04923b412c82884271e0507d60fa8a4714660584541491981e6585a48bc671122302d4226490f838606ec017490d869e2642485c49f1461241624585b291ff2a34a278a7c91eb23d468c48f98ce6017a47ad423226923c6177834091d30ea43a948e5889211fa18ac0010629237ea5b883f1996432246dc3bb12911b962ef86e491af130c160811511a70fdcb5b48cd8af602da464c8572546064a363c4c90d8d01a60da806883df21f44438889222e20343b381ee91871bdc0da8cfe917b222c667911722121cd439b86b71177181c00648b99872513c60a48ad8cd22dba454c6d3174d2106261859b10811bee2b386fa8efb0eb43be48a780fa00ba435c20103fa01248dd485b8dce56c416c4857803e004c0c9414f804a053c9c0480f84f2453a3f8c2c510b50ad615a95c88f070bd401741a3834600463c180108d8b1b140a984ce8a730d3c9a343d9a4263efa061c539018602bc1ec94150fe2203c2b787470cd20db4138926b0e5a1b7c0f481eb0d6612c434282a1105f0edca37480f85ce2f42138c66906da203c396409984e20264ae243d9905e0f62425d56d2a0d0f661ec8539015e0b9c4258c428eb72114427956d13c90f6629c80c3015e1d6c1738c431d8a0f6461d475b8a721fc405745398eb614e240cc18103f914e6057881910ae14e44bb8bb08a73215c40c886b018602bc1d482532a1630bc3f0911b289e315c29c875d16d514e6111949f06fa37d48b98c552bb614e2450c1ad225a576c43bc8ed0b0205b496f48758cce027ca7e486b90ae20649ae8c1090af20643ff80ae879b126c23e436b86d60f3240cc0c3282e206241cc39d06d6475a0eec1dd094120666218819018602bc41c83d910971e545cd43d98776129c6b188452236531c39a8b550d924ca460c944f187e15b40be949f2442131c1ec483b8bee16ca41ccc43015e30ec41bc5f71789206640c882fa82e030a40cc0af1032310a3f6c0eb01da2e123e5c747295d030e06183c7015e0b9c3adc74720711d6644587428e9f1b5443583f48d731adc30fc6ed10760fd2304d11712f105ae0449356800f001c0b544df800e35ca008c00700211356003875a801b001c00644a1800e20e222ec00724c10fd60038836858b001c3a741dd800e1d62061c3c7015e030c57d83f503ba0b1430f8ab726062b220eec3f501862bec1e380af16120b1455b87a915e2077456483af262507762d293e303b90fd60618afb078e2b9c05783f50c3e2b2407489f5156e27b4709879687eb02bc57394831611))) (q (ReplayFast.packedGroup 6 0xae43a3898500ce1fbc5554067857250a42b184b70e8e26142d2806713522be45578afb097a081c3b594fe857312dc3a382b915be0ea433f875f0cda2b3215cc7470cfe0a744d48ac104120eac40b8aaf29fe032415c89910f124ef4575911711161b2456889ed0cd20d8c161937a902f1d1c2cc93e715f62bd4223849d102d28763fe8a1d143e087456d4a1f9596287458591a710fa57841ac8ada943b2c2c57489a915f92866ad5856a93df4b04a2a49e38baa2302473d6690caa239a470c547277d2306323923705b122de06280c91445001e0a280068cbb066414545efacee45ec0e24315862a2d1c0b28b60862b05840b18c24850f238432e86590022230414385ef0a9a1db4422911b0c4a1b9c1d48659123e1cd436b86c906860e7c1de820b07720bbc6b394472ab20c940de82a9062a22dc14f88cd85ce58ca2f7cd8f18a2154c48f82e117be0874604428791820ea432c8011050e153444d876d0c4a2114373911b0e6a0d3c6c786c916ea19a42dc849b0bdd0a1e1d48ba9069e363c62885530b620a1c42195e1181123061d4865900222304466876d109e1d9c47483c313de08743eb8bec919b004432c83a9184e0d1446686d69183230444d876d171a213c3b388e891830ea461388c11751238632e86590022238444d8a1d1b3228643b68d991086222c4f14a1d9b322e5a4f1c56b17ed23866cc8c3a8cbb197432c801113c62d8c470876d109e1d9c596821d0fae2cea4f1c9e3143715344ee49e3919a27761d489dba34616c468f88450f1634b232ec9dd0eda211488d878b109e153432e865913c60bec1e489db16a2081c88582190e6e1cd40ac8607055619e43ed8bf7143308745e647db875a5a7c3ed86e90dd628224f1c9dd0eda21143c586590ffa278c5a849dd8cba19640088c3b002219645b189dd27ea0f2461349dd8f1621142d888cd8aae311a32ec8cd0cb21db44708843108a445c3c589dd113619745cb49dd9abe2772470c89b16392336008865916c630ec008865917521d2446693ed184d23369fa88e10f110efe1a283be85031e24140878c916f0e7caac878107de0e044d682250aee2332124c835116e03d412483f100d60df4068838105525082140c823040e0a0250bc6d32b9528561ac85f294230d2ca234a0f81e65882506c29f139d282e07e8409106a218c2bb8583036e23ac18d4a098eaa0fd2502d0950da917be2d585712d461aa439344a18d7a128210ec35904de24d42f7884d043a56221bac3752b91280ea7f8a40832747dcad2819290b709bc42d95fc93fb0ee488f89fd0469280607e840910c627f62bb8835116e06dc1c08879026e012411049e58ae241d228ac515103525862a6896091370ebc433486f8dd61d3a292c7df063a0f12008c86f0cb21bdc0088525160e226c55989e715de1c442a88afe9137196443780112b5e2bbc1028ad48a4b196443780110ffa2bdc261855f29de2b1429285b309462bfa437ca010cb2226c4f2801110de279c1d489fd07ca27bc1e186d70fce154c4068d63153527f644d8659002221bc4f383a913ca27f2500c65911362794008886f13ce130c2af94ef075227f64fe834515021ebc5c649fd878654ec3ef87e7222e20342d984a7091627b452b49ef868a2f0a26fc4df2b092796008886f13ca279e37b83b704160e7c1a7842905de50bc29c8969238a017c0dd826d2a6654fc0178325053e0c524f2c6591136004465489e5068a23a4a9d87df0fce445c40689e7120a27b24f3c5b10aae2e7a4f2cca9171a14942d885571839226e3fe86590022226c1f28bcc913719643fe8b971136277e545833f07c5226e3fe86590022226c00886590ffa21bc37b83af13be279461c49df8aa623eca5d89df182927964d5884313c9226e6548b9690df21bc44d865913ce29144be94df163927a688b91d893cf226c32c886f0f9a537ca648a5690df1ff444d8659151653245a847cd874e1f342d886d710de52ea4f1d3f51829226e0088ca90ffa004432c889a93bf066429c489b93c6226c58e85250b62155c5ac452590861494427489b8dee226c4ef85b091370ea4422884f0f161d9c885861703b2226a4f1cb51172e257c61c89e313cb19242d949e38abe130c421884519c215dc33149df8aae1f345cf45a1875e1684a5e49dd963a4fd45c649d79462531c55949c3a92e29821f2c1c107c921ce12a829a86a30d4443949b5830e270c4da49d38d2654a24e7c3b7239d271e0648a38938b061c4e1c175138303dc07d802e937f0f9ca13478381ee03ec3c149bb87d2509a4dcc87d234d26d61db82d929c609e403549ab876e167488b888b22ee07c41bf829f04f201ac4d58226934f0d0c2d895e11085268e35082d88efb03943be49978aae290a3c3c7870e790ae6a7f80c90571264633f94ff01921e243c793bd0faa1ee49f0466d8cd219b21d9c3b10dee0eca296d2370a5a49e2336c66d0d690ece1aa83b280231964008899115c6265ca6f8b80932f1d241d888e127da45943c48bed27ea2cea4c8d4df0cb20eb40378b9f12d71a3c251919a8cdb54f433649038976206a2e8c5d10d5d23be55e855716fd23861d8835527fe0df492b48d58dce4af2371d2372cb90966371818b04b122f64b585570aa63002458c0c5019228f244dc3451986442c0e594bb174e2e344d18b7490df) (q (ReplayFast.packedGroup 6 0x163c5578d8f12ca2bdc2d58185051a325a2c7c28712ca24345aa854d0ad6225440685ad0a2b128c5a7450bac6a53421b9c59f25d20dcc1124405812610141e4868f0ad6223c44988950ec6203428a801115ee2bec24f84470b5a539c249c50b09251456049817f080a0f242b5888f22361cdc44a880d0a2a128c57a45158cea16ac2d68515096a166c63e883516150a8e2c782a2880b16ac14383c9075a1a3c2b59199111e15342ab84050a2b243414644058b36198c61a42c5a2361e2c10c910b0e6e02e40ab86750bb505fe04988610d1e05fc1e48a2c82ff0eb48cc855707922a220a3c3ad053a081c2d891991a3e210c422884f0d1619f43ea878b0fa61f6c0a3910a82ef12bca63409382fe141c3d98bed02ee0b140498b3500ba2fc4283817f058a325c2a2824917dd024e0bf8507080a2fc4103817f0a0e1ecc5f681770126222ca2a94dd093e111c0728515102110160bf85070f662fb40bb81af29b6039424f84472c5e2044373840528391ece0bf8507058a05dc00783bd0742053c5d941778a0e05fc1628add050e05dc59a826101aa12d41d494df17e2153468f85b9017e19a43d94177858a141c0bf8add050e12d41d4823d02ee320e2dc8669176508f64af8bef0b36198c422823d17d5047e069811e940b128c57642f1908a08f62ab85b082ff141c162823d14d605fc502828715562b8c6c782f1192d281614387ef15c505fe0bf8010847b0b1453582c512ca141c11e8aab12ca243459f854d12670ea425a89330b7108f628382c5121a12d411e82f113b908f60bb85b1108a1e2c88d8219017231f45028c7d0b360ee439b867524222c2c0de823c940b16c4422878b043202e488d859b01f20ab454742f1990615342a98c0c82ef05dc5028ae682ef15342ab8c0282a70bc40bb815310a5320e572854515cd32061fb94d898ff128cb434a6b87720bbca6e834d035a4e4441a8a6a98fb06dc1784c7b85c253e263cc4b52c1931c62a58ab086330d9429f933b0ada44bc05087f882ff159c0bf4237a26e51dc06880cb046d05fe18c817f063206bc04d81fa98c74664a9d874303b25a42023c0472405143e4228452858b141c162850f14bf2004537450f90020d9428783a9111e222c88d8525234e28f49948a748ab31bc4abc450f8ab25152162c2c50b56143c56e8a29121a0f1c52f884f0ece18e252fc5b1140b152c570450f90c228ac287884f0ece1f5a287c90d0a1d0b162d5850710020ea453788b5069e24341e3876d0a9a211468f89f32332446c37386eb0dd219ac39a8a5f0d92181c33482c50e5221a4502487b8aae21ea3abd5db04c258a40b6837d29361d5a070c13f026e12d40704585896a035409e42cb814206b4131c1f902da05e44d7414f843a0d641dc820d014244b40d694630b0a07e402a89af04c617840a74265875603cc2b5868f112622543e0879d0596099462ec3ab2811316e25a83590cd252bc120872498b312d406a94a2988f1494a78959b2941097625a825c983f1a24346845c9803069cad242b7a2360ada509c6752421272e22283e71425099613294348eaf00bc07b95508ba7118c2e9436788f6464c1fb89ca80f301e43ab836697c73f147d981d11dd11a1679e90f108463cca30cc05707fd15ce30c85730d092f468738faf091243ca19bd54f186d00de01b833692430e1c1c68357066d0e1613b92b28633536c0d489ac846f0a142bc8577047208dc1c280f9135a0c640aa4309a22e0c2449089ed04ea039406992c7005d2f1e0fc80a12a912f0e1ad9390977723048bf4bb981ee538a37cc2f502e25082333c3b701420d5c13794fd05ae1be433381ea976b49646fc4b63896a2c2a550c4b515411e861708bbc80a309bc07e87a1106a218c42681b7053e00bc04e8137027e0144a844b0b81a62a3a550c3b9106a08d4550813c95b302848984aa586b628c2550c1b701a52a7642f805e952f0a943ea4a8f88f611f41fc844b005d068e0ae81a2950b09ec02f47ab8f560d0249bc93729b529e6050866929f91cee39d83c294d703d4050816f03f1296e1dc9390949305e41104a31836a28c251ac1af1463159c1004309871a0c22510c56d293e05f441281fc943f0254017416f82de05fc0174a1d83324e1a3a6c3572b1109160648b568487090c12287d48c5b1d3431649e3a3f6372a28bc67f1959126628b84989277166449d49c9853a0b84a6949918cfe469c6d7888492571f441a345fd8b4e17f2033c06727822872481cac1043a2b4242fc3b704de0d640a195b88f9708244818ce08eb304244954511896e1f2c29786750d0e0ea41edc7370eb221f2033ca1d00ce144457b83db0e8e28c417390388a230f6c2888a2d15a2372c40291172afa0874560481786fe0a7c700451187b6205c1738a27075219fc39b864511121d9c3a0874307861b9c3438510902f0ea442f466dabe65b221edc3db29562c243a38aff0c9e328a1edc3db0cda1dae3f78aae8cdb12dc2cc94a915ea193c57d84071391193e4f1840a87b74f5c327867f0e6e1fbc43e8aa7222e222c1ed8aa88c9f4f5c25b85990752469c43e9117111619b43a394a920e2460432790668cdb03ec68b813f157601d40f842c3873e356c0b982b987020892033c06705720b0c7628a28858726a4a418a2c80cf019c15ccaf70a0e2b8a033ca1d096e) (ReplayFast.packedGroup 6 0x174c2c680bb01261914345c54b15851916170891e8ba705fc2c68093158202ec507854b15e9163605d896102fd156e2b88726895b1fbc256453f827e04f404a80d28a27157c7c9450f85c64822285d36100bd137e04d8a1e89a714a410040bba22602ea10fc4a3043d12fe35886b3047b198404140bb8cb2024c0bf823d017612fc1ee8ba8897f2e6c1af8c3a895b0a1c58440bb847a05fc04980bb0ab612fa05dc4bf06be004425680bb119e2c645cc8207093e111c2b5821f111e446c3ec84d30e6912fe283806f172d12b6a418a52847b05fc037823c879301bc0bf40b1816200ba11ec17f012608f45cd82e1074a46942518ba2847b024c0bf83c90a0e26cc4208ac116322e5411e855703fd124e49185510aae2b1a1e4c09302fe141c1e4445da5862dca1e4cb99047a0f244b38b18879302ec5608907005508f64308a5283ff12d42d884a3108a1e2c88d87371a5a40ba0d9c58d0fa9068e43e8887222e1dcc1168a1d221506561438afa82ff046c0ca8be9282e05fa0cac11b01262dec4cc817f038e0e9c0d18b350a4a445c884822f03662fc40ca80070f16143c5f541b391b205fa0d1c11b01262dec0bf81c703462fc40ca8bef0366024c08d8b7b02fe32145378beb05ce12bc3e741a38236068c0d9c65917d9068e08d817f034629bc62c85c48347024c08d87af16f5046e0bf9417023506862899108823705fc0d981a1267615b429f87f9105208f42b6853f26761fe40ff88290dce19a40d180c32d464ff431296bf0a96046c53941a39082233a0d0c1b302fe07fc1d383650792068c0d08c0d05de0d1c59e8525222e222c92b9109199e0dec289895523710d1e177839f02f651dc4128bc6834305fc0e38195063215446014195874e08242a296c1242a1b5ca5d8843108a068488d83470e6a1cdc3e886cb054e06521e4c17f036607fc1d3820908ba0f2406180298a8a00a222ec80114ed0f260ff8509038e0c642a8880114e50c661d385b12c2e52ec68f862523322114032867d22360034365873483ff0ebc0ff831917f24cec2b6853f18de1fe459b80a10fde53ec5fb8199108252ec5fd854b17e90c661d7820906322fec2a296c1097a4664a5e8843078f123c40d4319834607fe3ca8a708367024c0bf8b7d075206cc0ff831917050c26414823d85d2028419a94fa83ff024c4a5817f038e068c5c285451a3e189436b867d0cf21ba4375845d125506ce5be8a4f2c4e1ffa06bc0d70e6900a625e9617005246620d1c3650ace1bdc0da85c5014219a40ff94628177159c0d9400780ca001c885403b843202ec885803b034505fe0bf8add01262dec11e889b17e108f60bf830915ba0a1c1e3946d047a2cd21e3c17f01262dec3ca8a6e861305fc5f48add0612155c5f5430982fe2b74143809316f60e9c18484b519050c2652f817fa226024c0bf8adf06122aac55e83a70a4a445c44582ef069e27b4a3c925706f6255442289048613024c0bf8308858b0b1443e430995be0c246c788bc86132af410483a70b62585ca5d8843108a0194445911b0e6e1cd4303897923321adc16e800c82ff024c1438309078e0f243e6817f08c3155c59c417fa42a24cc0bf43c9850e2cdc4af8bf90b36226c5fd8bf50cc60bc21e3c30916fa2c5447789dc8613363c45e8309050e363c2d8884522360e7c1e383a7297606644338eb505de0d3c39b8735242a19d436483250792227c311840087930d3c6c7859f2c26030c693927904ea0c6a1e3c209133a2fe41d7889b0aa600ac4f99199297a2114318911b091e1a2498d84bf0e6a137c68f4309850e2df41d488ef16fa247c5b686692c4e12d42dc42c5875e0c22111c48f293105feb2c8a3c82d7129c5384093812605fc0b5822314d60b12111c09302fe05ac11182c5a82e2fa2111c3c914e20b145fb8223127e2cda111ca71058a2fdc256839f044611845fc80c30a8a5272162c3c9265229c4a648b3682d71ff40b5817f01262fa456f8287078e12d456f8965166e2fec3b6884522360bbc4af87350e6e2fe436486750b3631f4585834f26e60b121e3c965166e257c5fc859b17ea128c2d982a38cc621120b5c7fd02fe024c5f48adf050e29c456f85ab121a0f1c2a6876d108a208488d834f05de0ee410694cd0e6a347c59b86c90cea0e7c2cf8d8f0f02511c1518bf902ae12f427083e708fe142c187412782d60ac4093417f8ba6505c0bf42eb8f864c720bfc5d302fe024c345864516860bac60a877d183215ac3478447093e223c44994e7043e1d8c249477d8efa536a175c17f01261a2c3228b43040e0a741d684b50d1e1d0c44787c905d60ee40d6835b06764e4456c82410e0a52ba322c00f182a17f6322856a8ba71ff4345817f01262bac1438aeb0ad6174c44a8c19101a1db22e9c3ad0ad61a3c447878b223612d457587350e6e1b2433a85d31686330c10c91992216305c05c854302ae4d422e9d62904c2227c2e98d2706f6015c2fe498d853201cc4c64949a6ce5b22408c40721bd1f6e14989312bf51a2e049817f0d160d540bf809323e61a2a03dc07b29a11ece25389488d17218453e45db8172126c1b3440584ae476a0bfc17f14d61012241c207097a151433b84830a3910161e484048b1f1514a6644058126243406188610ad622544068453151106162a58c3282ff024c202817f0792)))) (q (q (ReplayFast.packedGroup 6 0x198449981eb0a15065e0c5819683470264a318255005d065e08c8365032e068c1d381b3abc214920d1c7a9023230cc2a58069187d065e17d811906ca08242a181c70a8a154436081970efe0a441a683a70a4a44241e2822f00ca06cc0d180a100d22f621a6c7a9186a0c0e6678df903e21b9c3714291823201a405741b38e6a1cdc36582a70365062e3ca818a80d31bdc034418b831600b4a6481ff963e154458d418b805a53343d48925163105be1088a0c805b046417781ad005a0d34a4d912d29ba160407f816f03fa07e40aa88ed00960a420a9ca03151504660a981ff1b1e12b40c5854b02320a1c181834f05de0bec2c683b724ae21f4278873686072b143f78aa685bb004432c8b0883ff0bec2c6815300220464143818b05ba0edc177834f24ae210c43e85b30e6e42a4278418b85f616340a98119050e16c442188451116446c28283af29760c0c667415382a607fc0c586e102320bec2c685370a861a2c1db82ef069e10a492b88430b66126c23b83f70cd61bc4abb468b8d162b2229bc2fb0b1a062c0ff8543285e130c29b866b83d60bbc1a7842903da020c32ac26726c1062e0ff815303161fe441842dd958e1514564418b85f616344f381ff0a860bec2c6942f069e10a40c586f7064e020c393872906fe199434e850a84b308242d88843222e0ebc8cc89f313da0b746fc415385f616340ff854d0aa6155c0a98d8f13ce312a0a9c25903fe155c2a9854d0a860bec2c686550f9a2d6c370815316ba166ca178795069e10a4521896901062d8a32ac1190a9a155c17d858d17461bdc1028b7284b307fc12c86551b1e5a6a32ac25903fe15342ab8119172a0bec2c6969b0b360edc177834f24ae1e2443e8b4f2b1630d230fc6070c4a466431886b70cd6187a0ffc1ff0b62210c88b82fb0b1a0ebc4f98df9060706644c4414d8172053213ec3b704f223c20ffc25903fe4c9c0b98eb5073e082c2d8884522360bec2c687350d920c0c1d486d70c4a46641a186e70d0e0edc1778335040a463c192953704f9182e25a86ec860704649938d8f073e082c2d88843104e0bec2c68b99076e0bbc1a789e7066a2e6c14f830304f2516c01a8199114507fe12c85b1108a1e2c08c860b163252e452981ff1729182e2d8884522361e2c08c82fb0b1a247c31287370dce34b41028b128b1318c488d87350d6e446c39b87350fa61f54303866b141114168d38ac488d31f2458440cd853e03dc22580cd016d10462cf8d2706350cd617789cf00020c9212cc2fb0f5216320c5c4290dbe1b641368267010607ac9b04119869e04640c5828705f6163437085ab04b203f4b2f89051ba612e4234425985f616342c4886305de0bec2c69543043a046463e8429031616246c782870dc20eec12c802f053e2ee416a8691066a062434e86a12322150c20885b10276211405c878b0432325c559425984b2248c16a82db066a14122c4c11903160a1c17d858d1b1e08743bc45058db607aa0c5c34f031511de2cd96b70b12182c23b418b85f616340c5811884370ea4631418b8dc20eec177842918fa062c12d911f0b0223b41dd82a9053e112ca7182d50d220cd43b8821b010607b43508c808317166c1fc818b108e1414305c4c5010516feb3488e70caa16fc305484787f2062ca818370891355641f74469850e22da08cc2fb0b1a0eec23489750a82046400880fd05aa48143438287141612b44bc848912e60d3c42389898dce14e2244c5ab0d3e1a742b887f9091125e614396c1160e1fbc55a49739086222c39e484782320bec2c683bb08d225d42a086930022211c07e82d5066a26dc394446985f616344ba80fd08d20bec2c6897514020d3c4ba82fb0b1a25cc1bf838d1246556c431497385f6163407e8972895b0a1c00884ad156d25d617d858d043a0464143890502320a1c41d8ad492e70bec2c683bb0dbe1b640f582db054209b2423c6df0db2099c0f5854082330bec2c681190fa303f455043df8842439208cc2fb0b1a087408c43d581061aba08cc3df023216ac1ea89e487bf046417d858d0f520f7c05590391e225a543e785b5108a1e2c4b987d101120c861738ad082330bec2c6884705f61634177834f02321994381869d0d461aa43878539126606dc9b0832103da540c3b889298af250b208cc90d023121062a687f882330bec2c685ab07aa210405585ab07aa16c4422878b12e624a408c92031be121062d5884092e729a451d8cc3144d259e11a8239240648424a5d21100a62622420c571108124a62d583d50b6221143c582fb0b1a15c432787cf0fa22104494484785de0eec106839f108e1f0e8e2826c869303f41dd94eb037e06e41a480d30f8521ce04e887292670e341bf861292470e341bf955886534cdc19446138c2638aa485c1cb12e51fe62a2854b160111a623487f8916f037c4eb88b71eb91ffe3c587fe920b129c485484189361aa42da864f015641cc422905d1e12109c3c587d0904b129c54447ff955253fc56a47798ef2289a3fcc34b2b1111a6137884d037a0d2c0db829f08d200ba3e8cad317ae330c595446984aa46dc23447cf8b56129c9648a648f931fbc55b44899f6243a424490f48f870a7c96343df87760f7c75a825b2aa20d223becd9318b91ba66878efa8b1b444c0bf806f0b19174e1d282e10fae25d48aa458d82fe) (q (ReplayFast.packedGroup 6 0x2a0406494c504310486a0b811b024220dc4168b508237505c08d84a704be046ca63882d06a2087459442eb8eb616ca100c3a90bea4ad430b412184be16cc4278767148258bc3eb835b035a1b9c1758a3c8237505c12f81a50242046c2518a888237069412f8121129a06942b683a90936097c01687b32b56515437381ad077253741ad8927023621ac19e8277010504862cd85b3108a1e2c88d81211482442c39a912d02ae1b242c0856d10a504862d9884522361e2c421888b0bea04842b681ad225a0d6c2c088f9040226041a64351895a29021a6c8ed02e207f2184c18107f2023a12fc1a50ada094212ac447279106be2b081ae84a30f2c1ad825483e70b0439641af898624da0d2c1a503e609440d7836b1002097a0d2c1f304a206bc0d28a770ad61a3c44987c106d62a341d682e12bce482212fd4d517f109460d581f2835f06940d7825f06120944253854512ae024a12fc1af034a2144061854504be09420d5d12d035a0d6c0d5857702f25794110425f83e60eec25385ad108a213c88d876704be00b431c91a711710946128849f0597128c54942a786b6575a128c54512ae00b464b8a80835f06940f9802d0b3e228412894db29ae56fc1bd8225061e01c403e94d706f606bc66d81c7146a50741b687070e16584cb0090b9211a3c8424090aa84a307cc0d280c3097a1514450809312ae09440ab945c84a32284aed859f25ba4434067837b050a08d49ce807103f20db43e741aba25a06b443b41a583e60694896883507720d6c2bb82cb27220df417a82b8834b102443180fd0aee160c0d581a5070223ac524802e83e70a9ca64835103e609441a64351854e20ac1a881f304a2141c53b4351854e20ac0f98251043a29a2153c1f304a2291c1538b53098a09445238d631086222c0d68351165d0a9e0f98251148e0ea493987df1116515426281ad0dce141459741f384a207cc15395af01260eec2c78589035a0d4c37380c32d824584241458f805a336ca648a7c8b1300b4061858f14f90a9e0f9820704a20a9c04995650f121e2c44588452d82030c1d494550b6216cc3a186e70a86488c25d848510350a9e0f98251035a56bc415802d054e0bb62a88a7e854f148431283430dce270a0f9c1f305da024c1288589095a336c15387108b13290451e868f19b60a9c63241f385da0ea41de82510a6e59640f945378a0e28f2282c357292d0bb612888510186214412883bb054e16c4422911b005a06b4282944f05d90d4e1a98d8a85db2d0c17683530cee1b9c6c5450584a206b42d8884f0ece0ea4312861724e61b9c1a182eba92e28ea128c3cb0a6e06b41dc825106a609542a185b1108a1e2c885815703f20284175425587720952128c537079614141288bf9053a1a3c2b589f7058f222c18e4251840e00b41638251092a301a163d4dd01ca1f5c3ef87e10f7a0d6c1634251a25a160c2bb835b096a162400b82f52bf209422c4d12d0b0615dc0d68835135e034c04d923908f114de28283cb167a141ca0b8b528a0b0f2c28295af01251416a0b83cb0a0a537c285cb550a0e2cfa282c3cb012613c663096c0898b535459e44ada9aa2cda23bc49f16750d868d38b3a869b505c5464309a9be030a176c4a7147d0a9e2a280c2852315ac59b4255835a2b64100939101360bd44d740458a8a0112128c3b928c62f0a111c5570a962bea0cbc2670ce5051e3508bb8823708e44a5896681af033429f80fb01a6516401740bb908a213c3c587670fae4bea016c0d7032e094417d8119005a02ec049811b028e150c11185450521051e17d81190b622114427911b0ece1f5c8d38147172e4ca458c40d785f600b40498251023202ec12a839f02f6035c2d896c11b1e0a462a58ba081af035c422425585f600b40498251032e589c05d811b023209542a1854b0a8a0a4437f88290dce5afc5ca4291973229643c88b1e84ab16c442787670fae051c58c40d7a236035a128c2fb005a01bc08d422386121bfa0d1c25112a9065ea0b811883171f5c9d28c7a800f0e9c2928635222e08241178243000d060e1b082ef04de4fdca4d95eb005e03dc6c2402d823200b437f933b04ae15b43708183119e214c262866a805b00b408c814982f60e7c10582ef076e1f0c45f40658046210a01dc3a7041216c4b0b91992976210c42280650f161f4c111803a828b1e2c88d9369221500b60c5802d0232065c0a28149147251cc58c8d1f075219fc58e860b162505260cb89dd02920464a3987ef028a065c0168b97096a0d9468f85b10cea21143c5911b0432442c39a80b902ae1b24b2b847a829305140cb818b005a1ea44ee8a52828b065c17d8119038e08242d88843108a445c88d81450e6a1cdca3981a3074e485436b9109054e1f5435d814905da24aa0d1c5b11086222c88b83af13e637e412c81f10dce06645aa9237283905160cb85b1108a446c3c58843222e082417d821922161cdc15583af13e646646fc81450b11065e0168197034607fa0d4c6591639068e0cb8543031600b408c87ef034629645d39473096a2e641d4852511160d943a186871742152c5d6942f097e06a425196a283531a8c387825483471fbc08c85450aa20a445d18b9f035203340d18b728523151414841978232065c1a68b5b0a9601a45b3434d8232065c2a2855100d22d7212ac6690cca) (ReplayFast.packedGroup 6 0xee01684770f5e071c54182ed00750d4e0c294c90236061401c8507149e00b452888f70d0e52d45264351860e311a0c2c03902d225f401c8537030a291c2b68a3b0cd22534b514185805a28fc38885450186237451d41698236200451c40bba992294a01cc185023600e40b480ba865719fc43e84751a3d02ee05d832b00de12545fb432b966e0d7c5a840bb96fa02ec5cb416982d2061401c86490b660a0c42141698072046c0c28b19029b12545cb40398072046c0a6818502d20cac151c59b00de2fd425182a70b660a8c5fd432b96fa0bfe5ca82cb875a25aa0b4c18502d200e212ec5b32c46466c422848f0c5612eca734169896a09740b442a78a96096212ec4a314f22f2a0b4c2cb0b6500e60b483af005a061425a8515165200e48cd41698236061458c811b005a2e2425a8b95094616cc422878b22360864ab380b902d102ee05d8a06830b0a9c12e811b0656046c1a8818506be0ea417f418588120614016850b06a50d462628480865706a41a8832b095220ea204c06f17fd0d460378b3a854f0974153835108ee00b420484950a1730742a588d9184d0d460a6825d06a20a9e08d802d03fe131415345058eb6281a262c2eb09461fbc5cf43538c8a05fa195c3dd1671097612e835306560ea403782ff85fe131446c8c02898b06140bf42ff82fe068617f95ab0a4a515488b81a0865709740a684b50ada0cac2838b3886570ea419588d90a150cae2a5850906565a842dc4353823609741a9845311b212b62838b8480731a1c01c445389020ea4229850716fd114e2a5845312821b5a240c50702fd0d4e08d85071629097612e8353096a0c4c1f9c78b108a16cc2b0878886a7053412e83518ada0d441a988d916ba128cb51866916610d4e2a58a7916550d461d394bb0b6206641a988428657128c408425d896a046c0ff83130f121e2c44588450b66097425188d91745097622994550dce57f45b941ff82360d4458d854b11b22c820c2c84b065505a6807813b01424cc20a6c1ff029a05a40c288d9187d00e6256803882d305340ff855102d200b44974169829a15440ff8b4e829b07fc01685b1108a1e2c0a68b53043205a405c84b5090105360ff814d005a16c4422878b02d217645a8414d83fe16c4422878b098a086405c802d096a00e412e81ff0b6221143c5814d07e6128c49c44c58b62211488d802d289e2d0a23ad11711160c1623a8df883ff0c140ff4409874e269c36b4305860a11dc204448394f22f7223bc3a706ef1494425911706ee16ca17fc3a70412468c36b85b1108621143c5910b04320bfc54b4409860a10241ee817e88130e9c1418524860b0f7418284090f2e445c88d884306c20c1423b4409860a1024421887d06c211de2d88a072d3a199c5964409860a102459d85f708ee16ca204c3a7045e10242d9888b2aad1026884819906a70e9c42787672a0e0f141a1874d06a50c1620485b3060a128c5ad4305860a120c62f879689070c141d3822f081216cc24585bb111651e2204c4b5074e00b4421884f11161d9ca8383c506860d4c050813b098a1d0a182c02d1692102488b8304881300b442185b10aa22d12182c02d221246ac0cc817f0e9a2c9a12fc305071a21320ffc1ff04be046c20487ef174d1026ad7811b06f300b4153c7ef1719097e0ff811b163a00b447e8a0683ff053412f82a5096a046c0ff95af0a0e2e0c5bb80a1027602e410c87891116216a0ffc11b03fd0a9608d802d171e15445c5425f896a120c08d802d162e16c4422878b2236086405c813b0e6e02849988d2d211505360168543029a097c15285b1108a1e2c0b442a584be05345a88543192d05a6a7f910b187205a460a425f829a097c15383a70a861b5c90a85b1108a1e2c40682090812442c10c82ff054a0de2204c3a70a861b5c1a192150b62211488d94bb0332210c1a989190e9a0d82153c5430b62211488d83a713b600b48d38b4684bf053408d825f0a86046c1a882a70c862e9a153c5432996559212fc02d171a1fbc58b414d8a86046c0a682a70b62210c422911711161e2c20489eb04bd10264459117005a27ac5c442a7829a126c2a184090a86053424d82a70a0a120a2b0d117111627aa282c3a7005a48542d886d710860d0c1a980a102764664262c687095b518c33485d089070d442d889410a410d4608d891f05c22c4c53c8b14854f150c08d82a7074e0d442d842a7805a0ea432282a7233110262d882cb908a1e2c189414d8a8612d42da88450f16053416584092aca086405c848180722f3a204cc7916510b2e2a185b5108a1e2c25a83130a8616d4427876705960e9c1e295070686210c88b9109033212d401683532b1217e405085672b8a518c33492051672339446f435385c21c32165c5430b6a213c3b388450236080463c8b12829b150c01685b5108a1e2c1658b43029a0862165c54302360b2c1d385b506a3213c3b388430fae1b5c011817e859716d44278767005a1f5cb3782a782fe1a1ca5a8b6e84bf2c64ab28b9884031e2c1038200834b0d6cb0183b7180200ba090c56d02fa167491084ff0dba596a08dc1a5023605f42b682a682370d44a6481210236127c12f82ca86a30484253825f0236048424f8a448243505c09094c7040e046c12f802d06a216cc422884f0f161d9c0a98201a216080410c4351a98e))) (q (ReplayFast.packedGroup 6 0xc621a9c76b15ed0d46003818506a216cc193833f140e2bdc1d48a1886a3210c445856b109e1d9c4228adf128a2aaa09fc007030a0c64008813f15ce1eb4586413f800e04fc07289fc827f001c0c2813f15c6272457b413f992e001c42040f981f24b9c039813e867f127c5714327893e2aca18cc1ef01262afa182c2cb17150bb64228db9109d0b4e24780f101de206c26a85190d7a13020cac01103290ab62cd8b0a854b0edca48414d8cca0532151cd8f08210a1e2f1885e85070f2c500425d873a0dca11fc3cb14d508be0bf8bf28403071c08c41ef85f616320c2c1c7050d05a61d485b8829b1a74469414593ce0c9a094c60d047d0416259810482372294807410b89460612073d4a30a525832053c3f32ac901d603a808d9eda0ac46a54075a1261fac8594007a82e001a01dc4d3040500a607580a6800f1964014803b02362e5c4ef802d005200ec60a800700ea30ec27880bb187101d62b381b50216180c5528ad900ea171413d917e80531964003802901ce44d43648129023600ec04683a723e2233446188b281cf00ec094811b0052023428481c7028a039c54d4145805a071c01d80290236023409481450252046c01d8029011a0e9ca2786d310fa07bc8f8888b119a00e453341458a12039c5404129805200ec0038145007600a408d808d025205342b38483036a2b642e2414d8a1205342a8944f10fa334c1418bfe829b071c18c4129805a30940168509038e0c642a88c1c811b04a4046414582fa346493a805311e904a65ba836d014228c2046c80114ad00a6014811b0076043c061897d075249cc3f3880d178a22045cf40298052030c046812900760a9c549408d8076046c52b8901107500a601480bb000d00a601d802d011a00a432c8c2718a2513c6698c0914f22f7a014c659005104a619591a6805300a42418c07021b174c48c408d823600ec016808d0b6604345038ba8821b0434b6084a9174104365c684f1174d02ee1ad8a20811b211488d91a70e6a22a45c6403b800e0234016811b007602ec6b180bb1086445cabe88452236167c5c4944f0e6a2e64364817d0ada44d42808503172a2e6c25d83e7095e0d6c203854b1092200c42188270a3a472c21e40bb94a602ec083c87d110e20342b085b2817723fc39a86c9151244d415380c2811b02344be80ba81cf0b9c1d3875f0cfa1c643ef91f1222e08bc0739109111651543a186b7001902ee01d808f011a00ec003859f005a02ec2b6810705c2043424d87cf06b606a433482a714e60264137830f0fb62a3a086c2a72d4619a45324107874e0f143ef911711160c1448f40bb80520a9c54a4029874e0824014408d800e00ec400808c811f2364061408d823600b4528808d14b205f44a985b3108a213c88d87670e6a1f5c3648a4f149a023c1b6866904de3394149408da89e221c40681fe8077001c642808d023658a41bf826102da576c06a802d096a316401d80e5138202ec5b8810700de2fe2083d44f10fa445c353822e81770f245c4408d800e58a41bf826102da576c06a8c850b3e046c04683a7017603944e096230936050404a943f021902ee963802f012a04da046c11b000e58a41bf826102da576c06a84b518b200ec07289c113922db201dd2c7143e04e2003c11b0076041c046814d000e03941d786492c450236046803b020e097405d408d8076041c05d81290546001c08380bb0252166c25a80e501ee03ec04683af13da52f43cb85430f16086405c92d907f200bc263862a825302ec01d8107000e0394103802d075e27b4a5e8797222e1e2c88d821902525684a8887368253051460b40bb8076046c083802d171202ec25a8b95094616cc422878b2236086439b9567017219d42c54107823600ec58c800701ca0ebc28a96228077001c072803b020e0e9c0b44107820e00ec08d81290fc21f9c3c5880d297207fe4a985b28253046c083803b000e03940168129023653244a9412982520804b43412994a20b9c09484af1715041e01d8007020e0e9c0728169845e445c3ef83c50a4e1e5a083c03b020e046c2628378820f046c01d8107090205a43f0878b2aca07fc2cd84530cc612b20ffc507170505a608d87d705d6128c5bf41078076001c08381690fc21e2c885911b040e55b41d483510e6906a60d386f882d3046c2d5950b0a4e21142d98a7908b9041e08d802d16de0ea407d84b5005a0ba4334946305a61abc2dc95fb0a860a9400b8055020d00ee01d800701ca05a41d3822f0f2e445c88d87df03521f5c1b041a981ca0e9c117879d112a445c42187df140e541c9fe94790686183c59641698076046c0d441538a96325a01dc00701ca00ec0a983a7045e445c3ce87df112a1c6451d87d7007228f20a9c1690077001c0ff84b501ca0e9c117879d112a445c3ef8797223600ec3eb9479164a1a1c33482ad0d5d00ee07280f701f60e9c11791170fbe00b401d9507068612d43cb911b27fa1b9c0a9856d011a0edc60081070349054e53c944f165d00ee1d3822f0f3a22545938039a8f21a1c16b400785da046c01c8007067e00ec05d85b3108a1e2c3ca815285db046c01c8007007602ec12ec795023602ec0168a7d07e65594546859b0ada06142518824830b0ebc12e403b94821e5458c4007830a0d4c01c802d00760e9c0e3837709a21ecc2d9915f000d) (q (ReplayFast.packedGroup 6 0x614018809302ee05fc0cd8019096a03e40f7859b120e15ac447878b27ea16c4165854316ba0b7426188af037226b40698981028107be483802b0b62155c2b5888f0f164fd45ad419b920e16cc2b5888f0f164fd44a6417f81c605dc018818504ba51b44b080ae82ef038c018809302ee02f448385b10aae15ac447878b27ea2d3a0bbc03102ee092407180310126241c2d885570ad6225c3b388e9151105de07181c70062024c48385b10ad6225c3b388e92d35042e0e3867b06bd038e3fe8507000e0b2c57a40a7835a4b42018c007014e00c40bf8abd01c62c549fa878b108a23bc2d840e3814e00c40bb8007157a05fc1a88b7d07520d1447786d68063029c00381ef060a038c018810b014e0b2c58d410b814e001c0f7830502ee0d4407180a7017a0bfa018c03127e902f634780bc81c7001c05382cb1585029e0bb806f02fe029c1b9817700de042c1d780a710ce05fc0718b3f0336231c59b419b827e12d42af87491672155c25190f481c705dc09f806f0216166c053817f06a2035418684b501c6130c5fa855f0aae347c2d886750336210a186c17706a201bc1d780a710ce05fc5fd834506ed042e1d780a710ce05fc47d813f181a0fcc9fa8b3d06a203542cf80e317f1029e09f8007061a2aac053859b00322b9c570855f02150c36003835115be0c3400c8ae70792157c57084a32d4619a456643c982fe2b9445e871086ef300c2ab8520814f05fc00380a715c9066e9088ce081c71bdc071417783360ddc52783c9162a05dc5bf43c986ee066c0bf8007157a293c5bf887b109e1d9c4748b7d073a1d24ac78b6c86f3289452893f50f1621142d8855714a90dde430819b059629521b9c3f327e9066e1b9806f0f2a001c2688209116a28a41bb83af14e6155c68f94bd297627cc8cc86790cfa066c318848f09424c6a1bbc89b14510dce3ca800700de05fc53b88fb14510da60bf8adf11f62fe21b0c867145506760ce80f104550cae1958a5881c70d141d395070d2e038c36b87e7033219d42a1880d297e0f342d9435f945a23ec5464011800e00421a9c007299a2aba1a8d46d027d0cfe104877c84e7046451541e98abe0da4334872d0e5649ac36e827303d10626340824128660622195c0ed17050c9e03981c48633102c9fc85eb0dc90bb690b93c304410b761da93aa85a3462c2df42b386fa5a3a03ed181276a01f411a42a7a596460403e813683430fa44f04121888e526440289ba82030484a4f4045888e12f433f94390201006600c8045034208042a6813f096a16c44219117056651b41538d5f17110ace00c8045034204fc25a82a7003201140d0854d0b62211488d878b040204fc25a889b17122c5c3a4895f04321cd439b8b8f0d9219d444c8d2d0566339484642a78a9a16c4421911704025a2c4568168834304fc0228093003215342d888450f1603f425a831300321534022813f012604e401685b11086222c07e885b164d011600c854d0bda16c4427876703420114422911b0e6e19d409f946d01aa0bec25a889b11d22e542518291914a162a022c8e90089068600c854d0b62211488d87350d921cdc33a84cd0bda04fc25a81a1043e1d2435a86b10cca1a1c2a685b11086222c44d873d18ca2c7c3738b15262a07aa10fc54d0b62213c3b384cd113623a458c41a1803215342d8884522361cdc33a813f096a06843a4907505a202b20d0c0190a9a16c442787671086222c26681a101fa00642a685b1109e1d9c421888b099a23a442d8b28834323a4148410d868a1482022c13f28da04e41248bf9043e30ca00cc7fd000e046400c813f021a011409c8abf054e2bb2022c00700890436003811900322bac1d48aad021a068455f833f0a490686003801902322bac1d48aad021a03f4292888b28aa1b9cafe8ace821b001c00c804587920c6200cc019000e011456082a715e9011600c8045021a001c08c813f03420a9c163c15315a5068609f80070232065655d81538cd209bc1ac82930fb6339444f410d82a6043400382a715c1054e00385071579011600c83a9008a068400382a7156101162848007154e0bb434585b0803304fc25a8019008a04e607e8584803304fc3e8800702722abc56f829d027e2a84072868f0ad60b1c00c4139800e04e41758507000e128c57041398a0e2aaa022c13f2c520dfc1bd826102ae0354003804502a64b1c11a813900920aa20a9c0e508c62be44e48ae4827f001c0c282dd000e061409f8153054e2bfa0a9c153027e0ec4a03835506fa495c4dc4153800e06140a9819515ee0cac09f415382a6001c09f8011030a0c9c584833f108616c42a58afe864f001c0c2832705b90cfe23a95e106861482193c13f093e0ebc104835082a7001c0c2813f02a60c9a195c32b2ac5054e0038185027e054c09f83af00de001c09f818500222b9c104833f06a316cc4d284471086206c88b851922110c9e0378ade82a701bc571413f8ffa001c09f818500222b245628153158504fe1938283064e092409f4327800e06141938ac1000e06145538ac5000e04642828abe864f001c08c818506a20c9c55687ef15dd0c9e07e8007030a0d4c008818508d20c9c1af820705d60ea424285252b560bb43a0881b0a1a16c2193c18515660c9c5038687108a52d43ff435f830a23dc193c3272cdd0d46003818506a2) (ReplayFast.packedGroup 6 0xc42a1802b01f2042c0618005022a154c2ab8b5b0b36130c6b18795108a043458d4115800a150c0158ab10aa212bc55a85b30f2a166c2618845154e043688d820d0b4e1cd43bd86c90892196c46b410b8056153463840f98062001c0158997144500460038031030a0044061854b01f2042c49f8afe8217001c01880112c2103e60c2802b1561038e0158b5a810319a4595403386b60202018c033006216c43fe8027040e210c422878b2aca442c0b3815b011a4fd400380e3003232a43ad8afa81c71d6c560408d9116445c1d789ed1bf251e4667824305a500c63fe803080cb001c0158027154e00646548ab6806300cc003802b004e00c40328ca901c5019603280310abe00cc09f84b50b4241a2018c08d000e00ac0188b5480cb001c01880650b61038e0188b18811b006401940758cd21ca2019c7fd000e00cc2d8875b0b6221143c593f500560d4c5164033800e00c4003807500562abc68f85b1108a446c39a86d10d9a19e401980c3021a537c58c4033805616c44248803004e00cc10f4081835a20641a64075805600c45204065805603e45574031875200ac01386250a4246643738343068a17cc554402b804e00c40c2820100ea00ac032855702a62f02032c0650062061401580d500ea167c1008027003212d409c83a90b62466442188450d0e446c68f81690e6a19d430f847d24221ac44a789cd088a1c6c3e5406580560d4403a803104020194040802b06a201d40188201030a009c2d88843003204e460c89ab17110206015835100ea00c4100818501aa009c60b85531a3e19d425a81391712168414840658aae304a015c07500620804032802b0aae29fc3d9882c805701944928027006200ac03a8201043a2982032c02b13fe00c4015802700ea080410e8bbe805701d40188201005601940408d99124a2e22040c557171501963ca802b806201d410081c714a20ebc6cc8a7d00562a0c1b080c30abe29fc3d985572d4641a4354907480570ebc01385530056019436b4075806206140138075068a038c040813901260ea447487df0fc21f9c445911b101a515437386d70e6a1db42a186c90186578c26181bf00d6214a040c0e3011a01d40188345030a042c06a8019096a0ea4474953b0fbe1a1c44594550dce1b5ca7885430aae19d48c992110d5e2e8c3e28081230d042e03a803111d21f9c4068d6300ea00c447487e7101a02340ff40e3804e00c40c2807501c604e447487e7101a358c1d483bd038e42fc08540e3811a01d40188345038e124c290409381fe5542046c075118e00c203acd99006206142cf802700ea043c04685430a9a155c06180e30986358c3ca884522361cd436496b70a022e541fc81750b4e024c46d408d80ea043c0138031030a167c0e3820b0b62211488d87350d920454002808d094e0464061855f098653cc2d396b7030e05d41d1877b12fe096c2328fa8823301d401880271a3e16c4422911b0e6a023436686d11092200c33c8033843a129c5e5897b00650236018818500ea045468f85b1108a446c39a86c9021e080408c80c30abe130c25390692d6e3394237808c823300c403a8d1f0b622124401877511362e5404484af080e046422180e50ca6043c0e3802716e209bc1ac898d2b11046604484a7024d045647d8027021a2e6410e8bce821b09ac2d840758062061401380750a8615342ab8a89019a04e40868c35172a045433a8737135621f208ac4c3096a03542cf889f08fa48441fb844919c2045443e808102fe1cd2086c03101c7071cb4d4075806206142d88d1f1086211433a91171116446c39a86c901c601d406a84b5113e464c1fb84490062061401381390402054c0a18b71262a2a140f8407581c616c4422911b0e6a1b2468f8675004e00c40c2859f04022a24531810d0186157c26184fd09460fdc672807510aa41a2086c89b043a294a071cd1f0cea16c442180270062061447d8201038e0d7c06a84b50272227c5cc8ce50ac2046a018c0311002038a083c6e71429038e01880e3095e36640038af481c736640038031004e0f8c481409384b655440914031804e00c40038093027e046409c8194812700c4003811901c6009c09f82090752024c16384a3134a59bcb1285b3091e03c442188451036445c88d86bd1bf21cdc45d873481c7024c0188351000e009c57d8ca91582038c57a84a30b6626ac42140e3800e04645758af9020e513a049c019006336640038a2d006202bc049855f145e128cb518669144d024e1398a33217e1c42018c007004e00c4512821d144d00c600385092c220962013c7fd0336038c0188093004e04341a283a911d21f843c593f508c21b5a013c031021a009c0b582490336071c07188bd03dd009e0cd80310126009c474416b875200c4049819b068a038c36b855714e50436086819b038e038c0188bfb09ba0da2086c19b0062024c2a6810d0336153401880930032038c4ce816b14e216d468f8845109219f433c911b10061cd45fa86cd0067101c18f825d0f0e1bac3f8803284bb307c31441ef8336071c0718031012604341b4419b81c6066c0038ae729be00c20cdc0e30032066c0f794171556532451441ef806227fc0cdc01901c6001c514880115bd038e43080e282ff1b242fd4177925a0c3a07cc845109e1e2c3b393f511d223ec5a940e381c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa601680330b3229f460a89f9171200a4609407b9d8a2e32019c02d005651fc04c802d0e8e1b3c2c0856f0b9a12c4080865f005614241ad827100f6027c01980a3111a41d2051cec51889027e5348a650a8e101c8744099805a1d1c36785810ade17342588101093616644fc802b013209c45b8809f187230cc014c9e30051027e25e86d3013e151c0d08bcc813f260c61840999516294c5468a89011b19fc104812081031bc43b8402d805620e4003802b03560204046802d013225f45bc4099800e00ac046802d14d9023601581ab010202644be808c8133001c01581ab153e2974104867f234e32b443e8885222e222c4059455088e206ca4c84bb0a322a8c115859d02fa15b424589bf09fd02360038ec5175502060038a9100563b1461e802d17a501ee2058641063100b62cf835b01324fdc137866929fa0c3c14987db013e3394aa880b508fd00ae016802b073a0ec4a3e402b805a5234015807b14de16645f4897d13f22dea03dd417005a16644fc94d5005a52340158a7d07ba2942016c007005600b41178a7b00b7001c129402d9b32001c015805b225a00b42bb86e7226e306c1d2807a80b700ac040839f02f622fc364805b0e6902060038a87172613d460d407b800e2a1c076868f0e8a224c3e0850e80c74b3c11c803186f637f2015c02b0ea2001c018807b17fa29ec0158ec5181624f40168c0f0dce018a03dc36b005500b6896857706b653740d683b90059018eb5d944e806300c44fd802a8063001c015836b15220ee40d694dd225a0d6c072857705c60a7442c86e7005b029c19d807b06fa47bc112402b805a00c42b787470d9e17342c084b10202197c0158b8316fe23845c0402b805600b401887470d9e16042b785cd09620404031865f05ca0ea40848f9b20ea41648f884d70655018e36785810202197c2b78a5914aa238452b4031800e00c42b6817d005a2e1c52e948317560d6c0d48063293d00c60168007175e1eb45c3402d805a15b40408007006200ac4be8a7a806300b42b6802b006202063a386cf0b9a16042588100806313d4003856d02fa527c05c8991153e0d6c040402d805a00c43a387588063001c015802d0062303c019c6d32a3d00c601587f7005b0824016856f00de29dc25e944f10fa206c3a384470b9a12c453a402d800e2a8c3d68a7a805700aca0a802b0e8e15bc36785cd0212160425881010cbe00b40468959006200cc5fc403189361b4c0188bf713420952018c7a718620b8c018408d94e22a245458a8d0a8e0fa40798fa0805b04245298b95172e2e644ac802c80671e9c61c40318a8e3e72015d417000e2e745488bfd041203a41d582e3053a0d6c015949f188212f4369920d187a167c96e822502ae0df41bd80310da6208415b87d913961392015c007173a0d6c019802b188205f42b680818352018e0d881fc8057001c06795db0b3e02e45fe8a9101d20b8c1ad829d097a1b4c015815702da0c3c16480071042138c2a1912717a500ae14e83ab041244341be837b005600c63cb87bf046100ae3698821006200ac2718f810a86018c0fe4033800e02e45fe829d15220b8c5ce83ab01d2082461e8e870cfe48343da86d306020c1c620817d1f0100c614e87b7056900b61f485471f4100ae3db8374804f1bdc96640198ada00ca008c37b0471001e01687fd0062009c0408ca90056001c4af8031004e04fc04080fd096a00640088c1918560ea410d85250d0e222c2a09455071a0a84373957700ca19844e986af102a0362032c08300be199435740078062009c0408019000e0044032408180620064015813f000e004404080a312be02343e68b8f0b36198c1788b8a811b00ac00880a312be081c5c483f32216304c0af81590aae023464a40a3805600c409f8011000e12d455f8aeb07e6086405c813d01ca2814b12408197222bc43e68c1880cb32a4578402b802200ac0138031027e00645a580cd0dee2c9c3348cff06b209bc498890e80631ff401894c90062001c008827314fa06144af8a830b36286c06186630f665a1a018c011005628fc5a1882d095e2d12008c02b004e00c42a18011000e04fc03284b50102166c051855727ea058431787890f263b2488b888b11121b2439b867501c6130c181850109fa196c02b8349031a2e5400f87490d6a1ac48c386910de614f2071c0190ffa30d2051c13f0a86166c01380070146130c315888f0f2e21142d98303094632a456140a38032001c58184a30b662114427956d0ece1ff430b82228103004401380652b5e001c01880a301c64fd41f9808081c7004409f80652b5e12d40038b01094616cc175884515f21e2c88d874904321cdc15890b081470064003969716190206654849280cb004409f80310056009c032854d0aae038c5ae8081169e1d240f48b2a810312d404080a281c7155c2a980e281470ea405140658062004409f80070a8600ac0138019156e019439a944f0d922ad42cd84c3156253ccb5b865b0946015c2d9834910862a9c88b888b03e22354667406590fa221c40685b30ac20192008c0f9299203e40188007002256bc2a1802b004e042c061810d0aae4fd40b0862f0f161e4c764884511121b242d98737093619d485f8a890b36130c3a4865b0d620fcc34888d706f10436519859b0cc631fc517410b8a12584207cc011000e) (q (ReplayFast.packedGroup 6 0x1c18383bd07660f0cab6879723b20c34221c8d9013510f6642802c8767166c1de87df0fc2445c3c5911b23b20c3464281692b16026a0d1c307000e0d142f281670e26541c15b87df0abe445c116819924ee48dc48a8359021905d62b58306811f1ff417f808f02ea0874283830c82ff08740ba408f834605fc129941705fe042c04741a384a605fc0b8843d07660bfc31782010346542c0ba821700f50ece22183ed2d4a06641d980c28887444c100443d875e094a122c24504451046208819a87b30b9c04c4213838e084c0b083d880b3263c02c8324881f111c29540f981f2066c17f840f0b3610463f78222881f016c221417b82f606d437d40f98b3e03e417f44099182103a134c26900cd0f7e204841107be10f479a448ba2fa45fa242c19109d24f52134c19112e1040608082688907469c10d448184b2061410d8bb529fd0be636382f9038911fe1db941e88ef04543f7817c88eb0b3c9594469876e1eaa230c4611afa03045ac446393aa16bc02b911c88c303146be4331852a0cc414d445da55217221d6c3a9075a057a22bc6690155114e33086650201113e0d88153068a087a224c153043e1c4c16e42e5845e0b940f844458c7e05a2221c1f1033656bc16343b1986a0ec45a7443d8822107c7a0441188120f7c21a841d1e6d0f7e21c843707bd102634290f10876109487043cb8796237c41f887087e734041d143e3874e46d20edc1db1fd50f3631f811483af2f8c1e681c903ae3faa1e6cf09039a3bda1e5c8df079610b420a8f3687973cb421090cc879315ec97641ed86b207b21e3c3a913dd05e627b85a50b3223440bc89ad0bfd068e1a782ef0fbe068c3f041df8a92077a1d8c19f2d4d077e1a2816503bd0eae45880c116750e961f08ef703aa3eca0ecc3a50dd2076c0ec8ee6874b3be47fc81d71f690e8e6918c730392354a1ced4d506090de61dc9591004a23221bbc21d01310dd6129805b2b5e09621b9c30501e60c621b5c3b704de06b4ae3958912420bdc07f946f10ea07aa1b4c39f19c5016612b805886c3185430d86b4823304640a9414d84ce05321afd1ab02bd0d4e0cf883c800f001c7334337800e0cda1a8c0070f41019e0038066848b001c122434d800e20ca1a4c0072bd10c7e0038dda8633001c565430d800e29ea183c007170d0c160038ae88603001c4d842ff800e2a42178c007153d0bae0038c5685bb001c62642d3800e2a8a168c00718a50b2e0038bae8593001c58742c7800e310215bc007181d0ad60038c4e8563001c5d84291800e2daa139c00718a909c60038c4284d7001c5d2425d800e2c8a12dc007175509660038b9284ab001c5ce4253800e2972118c00715f9088e0038c3c843f001c61b421b800e30a2100c007150d07fe0038af283fb001c61641f1800e306a0f7c007162107a60038ab88363001c58241ab800e2b6a0d0c0071791066e0038b56832b001c5af418d800e2d920c2c007169906060038b6882ff001c525417d800e2f820bac00714d905c60038a3682d7001c6054169800e2d020b3c0071821057e0038bfc82bb001c624415b800e2a620a9c0071845053e0038c0482230ebc088888f0f2e333c11686e70cb904fe07f86b8824f0aa48a3412381b6548a090c1eb04ce0b6a080c72f0e62017a073c10f0059031e04d83a1000e053c5e9409b818e01d408081212892049c0738139289e221c3b993db0172048c25a8141027a026c1e589ad06b60bd452d4123a892048a09cc00717c9039e00380a128c60ba4334920501ce47e42a1891d189e23cc6264127a8920e840a7811482435124a6e83cb01ca27241174101a8920ea403a8101024256bc0038c5702162eba090c00716d2513c43e835b11161d0ca2a856b0d0e1b9c5a0891b0229031ea248075089e04840638123906a53741ad81ad0796094452d80f505ea00bc2ea809b03f24684046891d0e12546405340c7800e57a406387ef000e2dac0228b68818f001caf489d1169a30bc5c98c2d088e12f4a4c87d90f1221f444787971026442c10c845728aa36d431b815d01e2031a090c007089e0284a3182e90cd24e24902891d189e308c5af8c4d040e011208cc00716be56bc6264115800e2cca080c00702322d3203ac56d04a2001ca248101022a01d408d810b16f1046e0038be6823330bc0858b92822b001c59980758ada189c56c81570332046c03a83a92d4e001c08c8baa81cf001c07384b5022a312208dc00716ca046625a80e682031fbc08040758ada189c050836d02ae05c40c089ad026e02e410a87890f26222c44494550e6a1b9c3648074822b028456c94630cd24ed4168410d800e2ef2080c56d04a2001ca2481011645039e31380e715b10406003944916d604045a08a791665042e1d482070a4a445c4458df913da333ca3c8519078d035e60080d682030824223856b111e224c44a87d90ec61e7462e868f01e61262018c0290186536c01894d681bb02cc06e40f9800e5502071c46f271501ee03d80cf800e549204fc00716f102660038bd2811b001c5ed407b800e2a441708a7a8067001c61b8a9905ca3012016c029011d00ae0038bfd00de2e72014c029029200aa014c02b005a51fc016856f122600b42b780330b3200a44fc87470d9e17342c0849b0202023403d907508ea1f7c38c408d9502294453f808d1505) (ReplayFast.packedGroup 6 0xcc0938105172a02340ca8c33043e081c0a98af5130e330c3c9849882a71ff4019856f043d049e01987fd01fe054c0938c3082a71ff40198ec51511049e01987fd12b6087a082c7fd006603fc5448229020a1e5c05141058ffa00cc046819501fe384c54440ff8ffa00cc07f8b95075e087c0468195096e51243a3810515ea30d437b856306de07940cc883d18650416284808d032a00cc3fe821f096e51243a38af507625a941a981571826110c61940ff80661ff410f808d032a081ca0185a527ae0ee4a6f8af5223e2fd425b8c3501ca1a3ca148747130e0bf42a18c311866111c0b18499097a526440e8793103e1d8c10a84e108aa125a046cd99006602340ad8c32811b00cc0938b95043e023407f84b30b3e52a41d78c3504c2055c4b28c130da618140a9810515e9056e019821f28a603fa0a9c033043e15a42b78c330c0a2bd2093c033011a261c10f40ff8066087c046898700662a2405187990ec21e5c5ca821f005a2bd407f80c3033e03ac104808d27f6049c6198549097a1f64246851e824f1d1c25894a481ff00cc10f895b0119028e019957d1729023601980a3186203fc04680331512520c5fa408d8066028c04684b701fe2fd461894ab0e8e50a4a248569186a26140338c33097a2e540cf833e81ff00cc051808d01fe4f5c5ca8209295650a4a248569186a019c6198d5f0f3e126207fc03301462a240198ec51861028e4fa808d8066366410f4033811a0ea401980a3024e1d04447911b234e2a4c07f898714a903fe093808d0752028c3a08a65111614940ca850714e603fc10b8a7e824f028c1d4910f24e5028e1d480a302b6054c93987df11161d0c343950d16fe1b9c04683b702ba57cc0d7826f28de0e3414f8127068106be051815b16e50576a5a8b7282b725f40a9c0a30dce02341d4803314aa0f741048a7302a60654292810b222e222c06189ed1bf21d0c2d180e5091e0664343914f103648dcb054153811a00cc52a8495152603fc53f948d145e3ad4019948d1b1e0a8c6938493121e09f207fc08d006600b4517871301762a52051c08d075200cc051850714e6054c2cc8657113a03fc18d8a7f005a28bc1a2843f130e2a4a0a9c08d00661d1c4c380df08c23d9a051c033075249cc3f0878b2972065488d8df50b4a1ec40a9944f0f7600cc4c380a282a700cc4c38c1c829f1844061411992b6030a05dc3a90ea61f7c44583450bca333c1458696811b0234a558032811b00cca14808d0a2200ca046c033011a02ec5ec811900ce261c5614119806615a43a38543096e2dcc5eb8987130a2f540ca90710502330a05dc11901762f6208cc08d15a502ee019856907522f5c1a981df09260652046d449006702ec1a68033005a06c41d487530fbe222c046856b029d023622480bb069a056c019802d03620ea43a987df222e55f413540338752065405d834d006656b40d8403381760d340ca835b02b6016c1de81192b561d043a186e70d0e054c36491f10066246c046415381760d34ad587410dce15b41ad87290cd2023205dc30301760d940a98347032a057415a810b04d5057646c830282a70c0c11f80bb8606113c0a983bd035e0ad404d846b001e0b740ae84bd0da619fc05d8db30ae636f20d7c05d035e0462227c08d04d60c0c53c84a08893087404643038606023410e8507029d0c0e1d481b104d60c0c15a808d0bca319c0a99117042e1f7c3eb814e860706c413583bd00de053c181844f042e0232181c26b00de053c37b83a9077a0f0c34b87df0332445c44585390892157c18144a180de053a03ac1af08d601d2145c1990dce0a2c061449fa6262a2224ac3a9092a10fa24ccc311cd630d2249c493021e127c06144938942124c5ec8c2106c625943a384992091124e0cf8d0d241e1a1c2498bc112ca1262250c22914fe29943a38217021218cc7cd449f875e182463344438b2a15a42218c9a8933043c24c849517a912661a18599058609d40378217122a26e45ff4495868619fc8d389a9195a21f434395e1176e29cc249c4b70a5d110e2bc96b286df168c1b7401f881617ac2f4801e887b58b44e38a5687cb03140608b60803f460400e801f0bcd075e0eb806687c30f8448583a4877f160c2e443b381320d140d043558cc21bd4349827b0ca100e601c83a713d21f7c3a9403980b647643ce889506aa00e40d0435584520ef4087805b021203ac1aa82e51f110d561d3835501d608a41de810f02120d147c58359063d0d5694383be832b0ecc5a781950e960d541d980ad169d0ece1d98b1b088610f459c83e5165510f621e950d14850ece21e8a4305ce10f4a8587df222e0eca221c43d14860b9c1d483c50fbe445c0ca8ec516b2165c3a38443156218041d98b1a8887065421e8a4316ba3b145ac82e707520f143ef91171abe261c58d443d8752065425b8747165614bca5786870cea0f6a1d9d1d9148507e61d4843e83470ffc6a283fc8177111ca1c9468800f068c182835b000e0c1c17d83b302d607e415b856d01760c3401681690e0256ac3c9810d111219a466784cb0e6902ee1de80bb088507e60d1830506b6001c18395af289e1b4c0b4887d110600b488b8823021a02845528167097a08b40cc8ad903f2150ca3543b383460c141d982b72b5e05a401680d5021a12d4a5143b385f6068c182843d02d2))) (q (ReplayFast.packedGroup 6 0x4645df82ef121a10a41a780c32a86152425e84e122d2023c0d884b10239046620d94b90f1a208c06781e5021e4f7450b8119036102fe17380cf03ca106c18f810f0f6216645df94df0cae04fc17680c3002e322433f80bf061e06c2067c0cf0641079606781ab021e024c20d81e50131106e1ec831f019e169420d841d09ba043c06185690156193c17f8089079510761738bce8837019c3778ad6863f033c18f841b021e1d1c044933e8837585456842f385e61b64309441783ae105a20ccf45067e3cc220bc08f1e551056793833f1e6d103e19f8f02880f3d0c7a282dd1e710fd678282871e050fc61f883f5068e0b941408f9f230e3e8a1facfa106820a8c7d691871f490fc69ba88550bbe45fc1f88fad05e23e921f8c2e505023e9a1f4d417063b043c03d82e701ce066c067825506b6578418e43e7ab7a55921efc1eb105d0c0e01480c2816702cc18143d1a0d60d0482640bda40a02f21e6cf8f05e23e5208ec1c90316416a067d403019d03fe784811d1ebd02d62ca84c3283602d42c940cfa82e033ca0180ff282e0f621e5c18b1e690c0e233844c856b0ad478d82e521490ad615a83031e310efe25a80668763004c20043ab8ad250ea0e8cf01208207447f342cb87a647fc67842ab811206aa130c59900525044061417782b20aac5cc415996ee0b2c3a3866902b22e9c25881770752542cb5f87df0fc21b9c445911b06b21c943a186c90d0e264c399415982b23b1452c417782b20b9c52c415984c20b2c1d5922d173205dc5d383a912ca2c7c0ac8b8316ee149444593cd04090eae130834b16ed09861658747171e0aac5cc8177174e0b2c2cb84b728922b1c3178b1f01aa12ac13042aba7820b2a0acc2e102b105de0bb91a710fa222c2b58b83059612dc3a3893b175a193c0c5831b21c505661d481590eba29620acc2cb0756081c1d489630c5e0f148f8875f0a4a1f84303867911161e2c885821902b20aac3ea87410e861afc3aa868d07e90eaea248ac6874b191cb42435f86be09521bac56b056d0dc6064867f08bd0dbe2e486a10b8d0dae1b5905f20e60a1c828436b86d60b7419f904a86d74174145904e86cb01341fe85952b6d0d862bd83be869b54341174033888200ca1a3c43100650d062198032867f10bc019431b893a00ca186c42d00650c2e2158032860710dc01942ff8a9e00ca17ec54700650bc6213803285cb109401942dd884600ca169c42100650afe20f8032856b107401942a3883600ca145c41900650a1e20b8032850710540194281887600ca13ec439006509ae21a803282f3043c1d54027876e009a0b6c16d02f1026e1de809a827f04fc44e4253a9ba27f2023c12f008d093e2f88286845314c4362421f875e1cea10ac25d06ea0b2a100c259063256b412e41fba8ce0a6a0f2c7130341070e0e180fb04f211a20efc67f04b50766003822e817b47e405e41d78aaa00ca0e6c5a308b9022604480328393129401941b984aa086492c835e83630b9c5e64097813a025c0174195840625c40334141828206541d241af83f6075a0a0c1d9115607340e88eea807700ec0a041958396074c0e78ef280d301a42e2418b880e00ca0bfc18b032a173c0bf41958e9205fa0c5c05b034105fe02d81f102fe00e412c417f80b605fc172821d034105fe02d81f10752043ca8592070ebe4c7c3f087e50d9219d410d878b2236200c6618219221607f405c81570b36562c1b8803301860f9c04484a50a9e121a0bdc3bb22fa122c327922528c105de3f78b1e82e31a7495c812682bb3c8c7fa81c91f9d056e1e6809882a71b7c36c8120828b0ecc0d5412787be00ca082c361080103f648e803280a34f5c07e8aa100a20a0c23b40ff86ae0daa05ec3cb0065028e2df80328127016c046408f87d200ca046c093011e0bbc1cf820b011a1b2439a887d111615ac18683b70f85023605182ff011a0ea4049834f05de023c1cf952d064a093c05e830d00f60a7407f895d01721da417840ff8146062c17f40bd81260d3c047839f05de0c9400081711b1e0b4c0b78145076e0fbc05788c5037a09e42a484bd0332094c1e88034811b024c047817b011902d605a88a68127023c05182ff040200b40b88345017a024c0578d0d02fe094a049c0a3011e0bfc01681710402024c38982d28127028c17f83a9017a0804047802d02e20d1426180ff03320f0c21f87df05e2445c6fc8253037e06e4049802f00d60fe42af916a81ff023c05182ff075208040168171068a0f0c21f87df05e2222ca2a86e72b46028c17f8201011e00b40b8834507520f0c3ef888b28aa1b9ca9d8687222e02f412989ed01ca203caa883f100d605da05ec30d01460bfc100808f005a02f40b840a39b32023a046c08f005202ba019c0330ffa087c0828569024e1b2408287fd006603fc544821f011a06540a986ef0b021694429830b0145054e0468195024e1b2401987fd043e04142ca80ff1512081c61887a30e02111c3c787930aea202c25d944b081d049e093808d032a04143fe803301fe2a2410f86ef0962169405187970f16446c10c87390172284a093c7fd006630c43fe8033043e041407f808d032a1d1c9ec85a5172a0ebc24f41058ffa00cc10f8105172a500c04681950ffa00cc0a98127043e04145ca85a51866081c57a8cc30f260afc24c41538ffa) (q (ReplayFast.packedGroup 6 0x12404980290772018c07c8073001e0d6410e806d01860704ac886f724f200941bc9367056609d4058822680db018c16380490462059436994a7103e1ef40148073001e08740364073858e01d4a6f80c3051a23ca036c15f011a01eca724063809200a4046806d059218bc03a800f2a1a087415b40498092023402ec0e700ea0fa43ee404981260234073807503e20b1c46c8119018500a6049808d0052030c024821500ea018c16381fd0c5e0172031c07500c607c40bf81ff07d2159c90383e309b640c2031c3e700e9012602482c703e20234073823102ca095401480c301f2018c886822106fa0dec04c86f706b20ce4013827502be47b40748f7e80c70124031815f011a039c118802901861bdc08e83b70cd20d6413789310325018e04680e710ae01241188255057a03a4081808924f63b72024c08d01ce01ca014c0490052018c046807380e6096401c81fe80e701cc0bb8713063101ce0468039059201b6369841680c707c416382550462357c3cb8821142d01260468075009207c416383e704a9012603a808d00c609640fe817f00920792031c075011a18bc10a95af00bb0b24024c3e912ed01160eb82ff05d5008604f82090041006e170822e80234fc4046400f8022006c00789650125003e00d8011001e06ac00889ff0036023405f800f006302ac1558efe801f003c073808c8037261c008c01b008a16942cc803102da470c88680d101960a1400840458036039c02282af0119011600d80e7011a11ac11b805d1b1a00860d0817d0272011408d401b803600840498051055e094c08680e5051100863d8801b80ce006c0108089021e01b44ff80bf1dfd00864ff809900ce27fc1d981f902f9006e024801b050606aa00dc01b0092019c04685a50b3201b40108053009e018c03987470b92103439080fc80e740a477f81d51f79008604687a50091006e4ff83c100920abc00d80730475006e02481c9010e034415780cb003601cc967401b8b32443400d823300410abe02882ae839301240e4805105060abe1a88316850703443d241c9811a01b42cc804913fe485c8bd96131dfa22741dd88172baa3c0c24580fd1e0a0a0c78386a5055e3c32024c9ff009207241e0c06714ce298c22d8a6083930724024806d00ce27fc05f80891dfd07264ff8049011a02fc25c81c9205d012602481ab83560c5a024c5a50b324edc8e185ff06f603d400d8049288501ce09889bc80c716642d2806280e33c5c78c828b1e3d01b6038807300da4e6c8e140718b4a4b3c11c807106f64eb20d5c05113fe09241d68351078206ac09c83b30eed0f060ff822f07660f0215cc59d23c60ae218bc9ff01310c3617282dd050e3bfc81992f120550c2e1fa834705ca412a0d8c1b1214d07a62e089f0803b186427c85df03d200748bf43099e060c2c78542cb861a414215ad3f9256e4ed48a742918522435c15a90ca85230a4415a834105950a46148828705463d02165c4151e690ad616e82f105163caa148d0cd21ca0d1c79b425d862e0e844b741e98bc20fdc22641b587a23c1a0cdcf0905ba3c120c6cf0b081e3c220c2d05920e20a0c83340358dee00d20c1c2cb03064144141905e83070c2c15f904a8303027c037810c82d3441c3cb4115858e023c11140a786a2026204dc09b078a1f843c58cc3040e1f7c12191f10c0e1fbc33c829d04e61f54b5f86bb10dd026e73c816a80eb01d40c2809300ea0614053809b0306045204dc075030a029c11f825d0ffa026c0cd40a78ffa066c05380510a0e05a2053c7fd00ea06140cd825d014e0b840b482170229029e3fe825d03d201d40c2819b2a161f7c3f091171116446c1a7968b28f2469c48a811505221a1c0c6866904ee50bc25a83d481370f740b440758ffa029c0cd83a900ea07a43a987df1116026c028856b02d1026e3fe819b00ea07a41d487530fbe222c88b825d13da51e403780e50d0e05a4a5a811480eb029c17d87fd0336026c0da80750686045437b85670cd20284a7b81fa80eb1ff40cd80a707520f0c0fc87df0fc2063488b911b096a513c0c08075035209746da80e50a7d029e3fe819b011a0f643fe819b011a0b9ca6f82912a161f8c29a80a703d20d141dc808d056a06640f0c2ff0112078215ac7fd033608d4072808903921d92053c7fd03360234173950b0fc2446ca27818129be0a44b5f86e71bea06340d6835b014e15b420d86c906121ca439392050d524b8c15a84ee88371ff40cd8417aa3e02321ecc97d04b90c86174831fa46e049a17ed4ff279e0dc2176c2e7011905fe0bf81848597416c826828b20d5079604995af03fd06c678e82a3213d062617282871e2d053e1bd9266827f47d4055411d813200e404f40cf819e0b9c05f810f2cca2b441d780e71c362ca208cc2fd11e5033e05f810f2cca0f6417383af019e0d3c5df8119179e059436986050186256c75d8bcc82330f6405f810f2cca15a4abe8797100e372c48981b0819f0f643a380bf021e599417383af2c26033c2ac85692afa1e5c4038dcb036212c40c496b1097e0fdc0f540cf821e2f3c06786e70dee053a067cbcf0e8e071c08780cf12b6158c5e6872b232e02ac0448416819f071c1db80c318ce0d4c3cb8b291042285c5df839f0a7200d413c82ca817f106c17380bf165252e43c68823019e058c0f2831f021e) (ReplayFast.packedGroup 6 0x860798a74801f12dc3fe800f096a008411185fd02bd00860078021096e12d424d8029006e05ac22391a7110a202c1b880751b1e076201bc9a905c200a425b84b51cba096a010c7fd0041008e12a80190a2d008600784b7096a126c00180170cfe469c43e88851116202c1ba808f284d005e0b5822307ba096a007c051096e12d400b800f14f2236423b81490041003e25b84b500a21ff400b80470936003c350802302ee096c047804480470ea401183c3068600dc8d395e110f900de16b817c80471f7c3f09117223636d48d380e5296a05f2007c4b7096a01443fe8017001e011c24d80230cea19fc356825b0d0e54ec9fd920f068603940cc958902f9008e033802305a2096c39b871310fa0f5c10d4023806e023c0bb91a710fa008c0fc40478936088c08a80458cfe00de2238946801f12d400b84b70d4a1aa48cb866902fa003c6474017876e005c0238017008a10241db855906aa04842f08037035201240a384de806f005c022840906aa0edc2ac8121096e00dc25a847700a2019c03a810f04de213446e809d06b2053c1c68cbf080a066467b848102c2084c7dd8fbd1f8e3dfc1a29338809315b41ad81f2808b005c01b83b7096a04dcb468bbb008a038402980fd008f1a7c16c82db04f60e341bf83930ab219940804045802e12d401b84b7053e213423b4017806e0edc023838d059a012400b80450c965672024c4b7096a19a423b404781f600dc1db84b7096a122c00b869f105e11da00bc133096a01141378016808b00dc25b84b508ed00de2ce8037026227141104037806e0edc23f82d505b621343488047008a130c09b80d10196243c0358060808f167409a949f0442061c054404580a212dc2d4859d04160ae409b8383016649bc1c040378b3a082c02884b5096e0dfc1ca829f0542113402281350262034488682b9136a09e434f8037056a16a427484f9014501161bf95fe806f070c4879265010900c6a9d81f0802f005c14a4029896e000a00cc68f02bd005e8c580fc801f04e4047817c80071ff400b80030052003c00c807b049201d417087ef02d5006600783ad003200a40338003002e1374018808d049201d44cd809b0ebd00c60018029001e37d401b400f8032003a014c0190052003e028821d011a024c007814500ea03040ad4029803200a4046803101120e72018c019005200c400b8003011a024c03d83ad078a1f847098075001e0d6426e83b9008a011c02493b505363394038404986b2166c19e833b056648dc13a82f5061e089c0c381fb09e601c2022c045002e000c014808d00f60eb41e287e50eea156437a824101da04ac2ed8124808f003c1ac859b008e0cf41598275272a07da023c00f06b2166c2ac81bd0ff64e54052822707f2012c1be80490d0655a2022c0190052005c001808d012601ec1d683c50fc2384c03a800f06b21f8c29a84dd0186166c1178305068a078417f80892d7e06640f186e70a360cf41598157246e09d4113939502b900c603d808d0cd200c2014c003002e12d42ac804706b219a401482ef18fa21cc9b989ad01a60ab401792c704820e140414029802e092403a83ad00060064283822f2b5a0c12001c099005201140f8809300a2057c00b84d1075a000c34784b50b3631f41a782ef0dc2006411884dd065a4dcc62d89ad005e034c1569181066e112c23c92c70d322f441bf81168007057c14e8075040e091411182190cfe1e243c793bd0faa1ee435d82bb0c1a04a436a80030f8e21a2014c00f043a00a40af4049801e0ee49b98339067609dc0db805f01060c3c4724045803208c403a93f50f12222c1bb856b02bd01060f881610fe500dea86816a8033006400b856d04a213741818075011a03041f482190f121e2c3de87e12a1653940af40198032005a014c017049253540464025858e17b40f840178ffa00dc0148017058e07c411885ed29be09c200bc02500a20eb400b803700ea0104ad68507045d01060128051006e00a416483050f5a07fa01bc02922260094020805129be0d3c01b8199008a011e283810c808b0b1c0af828d04e212f42b588910ec2062c28f40378052444c020802500a20114177801707724fbc9af8037240a4de4009955d008e1bf419440478ae2049c0a083be808b0ee41cc4041a9be0d2c1dc804127de009417780170052481433488730ae208d411c89ad0b0205540248127008e01141b54049896a04ccb2880a2808306dc0148025069607043348873135a01041538571154259441b54041804a00a41a581c10cd206dc1779373002e0ee40698041002a063c99984030ae201f41b5404186960aa43348872802f0ee400789ff004a094c41a80f5002e0b0c4a181b70081005e007835913fe009412980f5106a537c00780290cd2005c0db82a9012e0a6c08f857100aa065200bc9ff004a20d41dc82390b0215dc00b822125be0e0200bc9ff004a0ee411c800f0cd2094ca6f8017013a04bc09982a703060116a1d92112341005e007802913fe19a401294df0772012414c8017240a064c1988ce52bf6227c0338571008a0a42024c9ff004a0ee411c8577106a094c0078381135a089402a82b30cd20cc2014c3b9035a535c0248029001e0c0c050835704c5012611f835d004900a63fe80c7004b024c01281f10052023402481ff02fe003c10e834c804b)))) (q (q (ReplayFast.packedGroup 6 0xb40468055000600641278559009650bc3a4827104aa08c41d68353058d006617783590046009c8ee8018804f0d64334800700460a4c13b808304de005c03a800307360112011c2ef06b2001c33a800304ae00641bd839b04aa598439b401985de005c03a802d011a001c33a808b00aa000ca0382310032008c8858789222e0d7a011c15702c600e45084019876e47140f6401786b2001c33a808b0cd2005c177839f00320edc127826f238a35ac0f640198c7a000c12a80070cea32b431e8018802f00b404680550c7a0d6400386690046005c00c826f0fb5008e016808d0c7a009a003c02d011a003ca578749000e008c013c00304aa00940af86f706b20a741324023805a02340038023004b1bdc1ac802704de57f417a89351381008e012802d011a003ca5780550e9219a435786870091001e016808d00aa003ca5787490cd21abc34380170752001c34383da800f00b4046800f295e01543a486690d5e1a1c00b8007004600ac024cd81001100ae1ac82ef033232fc012c00300b5008e016808d00aa003ca5787490cd21abc343801707521d0c44b876711221d8444580070006483c15880230a4a01d2011c02d011a0154001831905de0d646778159227a1b9c10287d7060d005e0018255046209c40cf920e800f00b4046800f295e1d2402a8003000e066400b82550462067c1384017875200b4046800f295e01543a486690d5e1a1c3a188970ece22543ce8003002e1c1467f8022802f0ea4016808d001e52bc02a87490cd21abc3438743112e1d9c44a879d06b2000c030809d002e008e0ec80652356012200bccbf0f065622003c02d011a003ca57874906b219a4357868700aa000c03183d3000e0edc348869304de2a7414982990c4611441938cf705ea567437387050a06005c1d4873f112a00243ce80e5025e08ac23d81de802f08c40128270800f018c016808d001e52bc3a486690d5e1a1c02a800300f2001c2c28067002e01ac01140078006001c0154063805a023400794af0e9219a4357868700aa018c3828cff00060194015806b875a000c0ec8743112e1d9c907804980921fa2032c00304620c141b989c880c700b4046800f295e1d241ac86690d5e1a1c02a800300c24b2c0328063241e0c62031c063241e0122032cff71ff609ac7fc406384e20cdc0c58ffc80c354040b84045848a06e2004c0030012011402dc507060d011600480070006011403083a90e86223c88d953b05de0e7c1a1920f03324fec001802d011a01bc1b9819f02ce043465687350dee49e433492f504ee09d433a86c926be016435783ef070e19c406580b6808b002400383a9005a0234343804500b61abc33a8063069e0da475a81730ebe1cdc16280a680c7000c030405b800600b4046805b00c301bc0ec405b8cd2363c1cf834f1d6a5934179823d113d0116033800d801a1a1c10483a900061a34344844700de0c040ec8d8f056e011435786750e6e21f444291171116158440d880b1b6a08b40ce8ccf284e1af40a580ef07d50116001866903010036037816a8013001c0068045076e0ea41e187df22ee1f8488d802d011a087c1bf824b04f209bc00480d519c64a0409d4009805a023410f834f05420edca9d86871772092c13c827b00ce120c686871303f209cc00482d0808b0edc105834304be05141cf82ef085201144e7816f02a61e04a8789230c2600bc35787f51189003600383b700060c6400686870d261a44a9d83430092054c1cf82ef013e0c9412b8a9c801b000ca5a809e800f000c016808d00ea001c09e80b904321e24445809f10b605d2003c075005a023418987890f161f8426c802d011a000c003813d01720ea43c49117045a36d48d5888b06e6357c22281d30ac251e40b3834320d21a1c29688ca800f1e2488b8db501e20ea411691ab0f26222400183490486222c0e3805b199e51e439a8737000e1adc3468689091e181c00694990e9d016e1ad95e10f11015605080550ace016a02ac00f014219a4174805528c501763328661047a07ac32a806480b7003c334832080ab0c7c2b680bc80970d3c37886d9285e15642ad40398dc20b1a016c7fd007200b404c403980ba000c025811d005b000c02a805b005a01d41d48039063a0db41e287df0fc2445c8ec90292ada096201cc04b00720802016c05500b6043c016804b00720124001950d2a760f1c083830680ab000c12a802b01d64ff408393fa80a3099c1ef404b8096000c18c404b8ffa08c408783af13d21f7c17683c480930d140018258808f021c0e881cf03b501163988395072e0e0c1a7826d0669008601080450c760d0487e404585020d1c86d402188323d0a008c047150200840088a8a8043011c540804514ae0bbc1a78049222e495c4f683b7004101260238a81008a295c1d383bd0fbe0f1453382172c65011e0228a57011a011c033856f075e0124545874704c22914ad58ccf0dce0d6c395866914cd0126a0a808c808f011452b808d008e2a2c38980bb1535011e0228a57011a011c057862d148a0444ad78a9a808f011452b83af011a067c1f689f51489011602287fd15150116a6f80c3008a2a0404685a5008e019c2f687bb1535011ea01808c808b023402287b1148901161d48a670a4a222c10e89950e8500de533808f14d100a617f81d7015e168c9e9886d148d) (q (ReplayFast.packedGroup 6 0x4ae4359404f800200b402a937700ae13cc2378465121202542f1807b02a2013c26740c58c2a006c02083fa818300b402a8593017217742f183fa817f00b402a83fd07f600542f185e10bba113404a407b80ae054443c9670803b276402c801d00fa0054009917f007a177c1fd84eb00f502f602580bc803b00748d040bd8036460420585df0761029e053954a817743ac13e8f388173012402a84e7012902de7c7828b1f2902d602c804909860252052c18d014a0d04140904e8163062c8334095812a164c01a800187060002054c3f300cd029e00a866e814b0634839834720a102860cd828105e2417204fc059009225fa04ec4fb0405026e7c68f93067e3e5202fc05f03d6065a04cc28b050e43f204bc2dd21b50086006803a8007008400140298052000a04ac1e90005024e1d5800281230dbc001408f86ca000a046c0b5000502161b0800281070c8c0014081839a000a03ec1a3000501ee231800280f3121400140758792000a039c93b000501c632f800280df21fc001406d8a66000a035c523000501a6676800280cb4edc0014063a7a6000a030d3d900050176a01800280b7470c00140598b46000a02ac5b7000501462ae8002809f1594001404b8ac6000a024c595000501162d28002808312c4001403b8b9a000a01cc5cb000500d62e480028063170c001402d8b7a000a015c5990005009e2cb8002804b15bc00140238c8248dc91282d8803715a400140178e96000a000c0170002008c00d80030ade15a40c885630962114c25b803f259607d46a38d37051634ea00dc0030046000400b856f0ad2064408784b100ce25b4692801b0629008e00180230ade12c4033808918e9008e0018001002e15bc2b48191096e07d4692401b818a32e2000c003002e00041c88311096e000c2b785692aba000c93e85630962114c9bb801a802f000c2be8225002e52346c7856301c612c422984b722f6573c00dd18101f9006600c8002802f000c2b480030afa44342e1800f04c2215c2b19181000615f411280e3221a013c2e1800f04c247dc42b927d002e03f200cc4b100cd005e1c583910e121c8419d400d8e8e000a003c1b1000e062484e400986163c2482e82a3209d001e0d88189068e3c62001c009000e000c0c040098ffa00b40468009000e000c00b80190d0e006c0068319046207bc1d494790216225c03a876712ca05141e1400d803600b4046800f001a0edc1ad8023004a1ad438280d6804b0d6c1db800f00ba1c54040892708e224a2011c01b005a0234007835b0eae006434883b70046114c332869d00ba050c39382f70db2249cb018475074211c40f34023802e00b4046800f0032006c327835b0eae033400383b7024e025426f8005034e1a6c167825d0121006e00c8687002e001c327801b0316008c18d817c804700b4046800f20b5006e00182b10a2e09ca00cc02d011a003c00683b70d621abc5dc87030e361c7433286610032300426f801b0076048200dc02d011a003400786af00461ac4381871d054a09e41db801918022ee40d280810af2006c1c08a48803700b4046800d001e1abc01186b10e061c741528279076e0064600801b000e11da00dc00f00ba034c4948080803300b4046800f001a1abc35887030e3a0a9413c8023076e002400180670036017200bc02d011a003c00686f7038600943438009000e000c00b88d9063208c40a283a9258251e200bc6f70012001c0018069069e4d1c4718318801300b4046800f000e071c00c80170f520edc37b834f13ce00d40e193470376009c8a68009027a034c2084027803200b4046800f001a1bdc0e180258d5e461c3308665005a0234007800d0dee1ac4011871b09921f140a64019805a023400c81c7001e001c3fe8017069e0bbc01283a9001203dc07d8027073e1222013c00300ea06cc04f40258032005c016808d0852003c00687fd0006095413883af1abe1e5c3c5802500ea0d4ca7f8219058e088c05c855906cd0096016808d0ffa003c006800304aa0ebc177834f000e082c6c7839f058e0cd430986110d5e1b9c23a40178ffa071c00383b3002e1ff4016808d001e0ea41e187df222e001c001800901ca36d404f40198032003401186910d0e001c3fe826d076600c200cc00d00461a4434982c10d0e071c016808d001e000c1db87fd00320594163804902ed008e016808d001e1ac438786ae803300b4046800f05f6001c1d981c7000600641d483c3013e1f7c004824b059a45da00cc0070766000c12a8271066e0ebcb04400d801a19d400380190e6d006e17b82f9124d0066001887d2bc2027a00bc7fd000e0262006c3430ffa19d400382df0131001e016808d0cd2001c1ac800d049e09bc012864f05260d5430e8050801b005c1ac80070cea003437a8277067a066400c891510fa1cda00cc0230031003600b802d011a01541d480070cea003418282e10ebd0036006801707520364003400d802e0ea400386750ebe009c00b80070cea072c3f98075068a006c011819f0056005c1de802d011a0154007800d009100ae1cf82ef002e0ef4016808d00aa0d64003800f04821a0402c80490d1e059a013c017000e19d400c802302d237e2011c00305c20c1a00cc0032a161f7c88b888b1bf205d200bc0070cea00b40468055002e01d400c91f5008208c200cc01700ea) (ReplayFast.packedGroup 6 0xf3c1c1862101be0114106801900ce00d4042804900f207d409f8ef31d9e0324014400380020ed400b83cf06fe0104007806900da02b400c80030d3e4dac197948512924d9c97780130011000e00083b5002e0f3c1c1837f0c420104007806900da0064001840d000a04fc07e400580020ed400b83cf070601a4036820d0082030405389170d59000e06f8045041a019c01a80850af2012403c800500060f940eb80ff1e3900164a4808f02f60daa001ced91dae31a416e833f1daa00747694001802600040028003003e1a7c0118008803f004c052401580b2004c34f80230cca1984ae9805e8003005410580050006010400c800f007201c41ff85e10002007c276802500b202d4013919d00c9009e1c1837b001e01040158817041602442c9891105b500960028015001e00640208067000200e49778024803f00e403e805b0bde06ba000c04100e2003c000805526ee139c0634015800a01040138675248611b40458015003e19bc05c4027801e01048c580df051d009606189d905fe0284839401f801e57cc02b80030032010403381af12e20f4c1978333134601640418081006a15f400e40058032003c0558669001a004c001866d08120104833818b004a00ec06140038062003c00f80030ffa58aa001c00f00320104033802d005e00c400f8027001a004c044820b0cd20014001801d080d009e00c80ab23ea589a00fc7fd00620104017801f00960104018802f004e006403380890936004c00683a92a1600f490387df0fca04b43af86c91116200c22c87430e82124437388090065012e01780190082019c044849b025600f63ba87e52a1500c601783af003201040338089093631dc17387fd075e006402080670112126c075879b18ee0b8c4d0402f801e00b401780311b32294a018c00f005e141c527402f801e0104016801900ce00c4007804100221ff401789ed222e1f7c3cb911b27fa541c37383430e6a1b24009800d0e4d00c6009800d00e641d417f8094805f003c24d824d14e100b6017800f008200b400887ef131500be016800f14720104008844709360bf2016c00f00320104033802d005e02240098f0912da3d7c0899030805f0bfc0eb8095019a0034031402d801e042400c804100ce00bc016808919ea33cc76e801d133e4b2c03b8785002a026c01e806a805b00bc00781090082006467a8cf3003a3e340188f4b01b625b48c3802d06823e52018ccf3008233d400e8f8d001e004422c8f970d4a004c04d402f806200bc007810900320104033804b015e0bfc0098f9280973e3c01d8edd079a0b942899196807700fc028809e806300ec00c804100ce003c24d8089087a00c41d78c76807700bc0078109007600640208067001e012c7a580db01c654acb2d85e1016602e405a83f1015e0bfc770404b80820064007896d1e9500ee00781090032010403380891e9625b476e402f805e003c084804100323d2c7c78f8d12da0a8c76e402f801e0424025800f021200bc01d80b71f19012e020800f00223e3422c80b70d4a3e5a018c041001e126c018843d00220934458403b803201d2018c04105c605e2017c0190082019c044800f02123b72016cc6b18da010400e917f2302461c76f85e91dc602cc19f806b1dc1007e5cb948316f900660098019001e23640618019005a010400f92f110ba175a00fc02d282e19a401880cf005e236400c800f06060104091802d2d421a7c352801100ba452400f403191b2006401696a1008240b41869030805f236401696a1001100b646c800d005a0d6c395872d27f20274051402d86b6003400c80410e5a00b40269422805b2364965836a804b0264012402781da2e02012c09721b1008600686690e56104c051918b0535007e0c5827f1eb61164830401b802600ea00cc0210027012c00f801300621c8438f8019003601dc03d401980621c8400c801f8026009a00dc1b501960c2200cc1830027012c012801b00aa00b40008019259601048c08013003e0844105820f015255740174019801e00c439080250032014c07e9141009d014e0188025003602ac1b180528033003c02580c3003600c4390807f01fa038c02d8025069e0d640c580191f8501fe018802506b202aa029c85724f900c6029804b00624fe4902833c80a71034018c04b00a6003c01880b1018501d6007845680a7014c0c1871b0309014e03f804b004a006c013804f00a601d40208067007e0f8203ac001005a01541e9840107fa178c232895080a7009c000802d00aa00c403f804b00360ee411c80c5017e1194068403980a6015c02d40278036003403a80930e2a1c24b26919700a6009c01c847d0b021dc411e4093801a02f4049804d0175024e006801b020900660ee801880ff083c106801b23f2012c01280d707a60c9c0e2964d07fa01fc14b80410125035e01291410b0e0e242bf838f0036164419d87090e0a193406b824700720e8c00c40d7802609e4200943b07fa178434a80410d55035653486d314c1034e0508f0a819b03ac19540958fda02ba049c04b01260e9406692a7001a02ea049c025001a006c06686ab012611cc04a40d18b261b0c1148724819b10340c140cb836a09f416540c78092082c93a859300a6037205dc0cb0176031c1698f44819743dc87182f11e7d031e15f80ba812b0f4c022803880f7))) (q (ReplayFast.packedGroup 3 0xe00980410006001400392cb13b20292003c0190082003c00280c30006004c0008045000e01240068034800f019c17f800907950016001801300020114020800d00c200140038009807e0daa003c0130006034c002c00d0002010400280070d5a06fca9e917e800f010c0008045041a010400c800f10ca1dbc8cf864b12924d9c046853b2ce206ba002c001008a4e9cb4092ae8007004c0008045000601043548035010a01248cb800500121a940078669002a001a004c00126d64d944324007803202acb098006800b0104009801900ce003c06196a105fe19a405583ca80070004020800f0006004c00883b5002e) (q (ReplayFast.packedGroup 2 0x11400c80670112021c0068061069e011cb288021006e4162002c001008a010c00280190082019c0018089010e0834007800d00c2021403c826903ea06bc00480070e2e002c7ef83411fad002604481d7050229a43348fc6800f00347f080d50cd23f7c39182f108263f6a001c003000b004c000800d00dd) (ReplayFast.packedGroup 0 0x3400d8013001e01040008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40728 : (runProg 6 (evenMask 217) (s40728,get4 s40728 0) p40728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s40728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7382 u64 64),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4567 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5544 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3875,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1018,Z4829,Z1018,Z1018⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u120 Z2763 120),Z6584,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z343,(R Z4084 u100 100),(R Z7829 u64 64),Z343⟩,⟨Z1311,(R Z5014 u100 100),Z1311,Z1311⟩,⟨Z2185,Z6130,Z2185,Z2185⟩,⟨(R u124 Z3082 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z500,(R (R Z4274 u20 20) u100 100),Z500,Z500⟩,⟨(R u93 Z1487 93),Z5226,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R Z6292 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,Z7042,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7415 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),Z4676,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1825,(R Z5611 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R Z6460 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z184,Z3975,(R Z7646 u88 88),Z184⟩,⟨(R u93 Z1083 93),Z4883,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2034 39),Z6020,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2874 120),Z6624,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z369,Z4134,Z369,Z369⟩,⟨Z1353,Z5067,Z1353,Z1353⟩,⟨(R Z2212 u47 47),(R (R Z6173 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3098 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z525,Z4379,Z525,Z525⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5270 u100 100),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2381 u126 126),(R (R Z6316 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3488,Z7130,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7437 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,Z5733,Z1841,Z1841⟩,⟨(R u113 Z2604 113),Z6508,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4006,(R Z7704 u64 64),(R u22 Z261 22)⟩,⟨Z1155,Z4926,Z1155,Z1155⟩,⟨Z2107,Z6052,Z2107,Z2107⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4167,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1412 91),Z5110,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6863,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4431 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z5342 u20 20) u100 100),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2475,(R (R Z6340 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3540,(R (R Z7192 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R (R Z7456 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z933,(R Z4786 u20 20),Z933,Z933⟩,⟨(R Z1949 u46 46),Z5914,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6552,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z298 u86 86),Z4032,Z7770,(R Z298 u86 86)⟩,⟨(R u22 Z1203 22),(R Z4969 u100 100),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2158 u46 46),Z6086,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z2988 124),Z6741,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,Z4220,Z471,Z471⟩,⟨Z1453,Z5158,Z1453,Z1453⟩,⟨Z2272,Z6254,Z2272,Z2272⟩,⟨Z3333,(R (R Z6940 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z590 u16 16),Z4526,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R (R Z7400 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4594,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,Z5553,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6432,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z159,Z3879,(R (R (R Z7488 u16 16) u64 64) u80 80),Z159⟩,⟨Z1029,(R Z4849 u100 100),Z1029,Z1029⟩,⟨(R u39 Z1984 39),Z5994,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6592,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4094,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1321,Z5023,Z1321,Z1321⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u124 Z3086 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z504,(R Z4286 u20 20),Z504,Z504⟩,⟨(R u93 Z1491 93),Z5236,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨Z1829,Z5620,Z1829,Z1829⟩,⟨(R u49 Z2576 49),(R Z6468 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3980,(R Z7654 u88 88),(R Z191 u100 100)⟩,⟨(R u22 Z1101 22),(R Z4905 u20 20),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2041,(R Z6028 u64 64),Z2041,Z2041⟩,⟨(R u120 Z2883 120),Z6632,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4139,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1357,(R Z5077 u20 20),Z1357,Z1357⟩,⟨Z2222,Z6180,Z2222,Z2222⟩,⟨(R u124 Z3102 124),Z6840,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z542,Z4386,Z542,Z542⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5279,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6321 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3496,Z7145,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4762,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),(R Z5756 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6528,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4011 u100 100),Z7733,(R u22 Z267 22)⟩,⟨Z1172,Z4931,Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z420 1),(R Z4190 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1440 91),Z5120,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2246,Z6216,Z2246,Z2246⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6880 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z567,Z4436,Z567,Z567⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5347 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3555,(R (R Z7197 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R (R Z7461 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R (R Z958 u20 20) u27 27),(R Z4792 u20 20),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6560,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z308,Z4055,(R Z7781 u64 64),Z308⟩,⟨(R (R Z1226 u20 20) u56 56),Z4974,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨(R u63 Z3011 63),(R (R Z6749 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z478,Z4228,Z478,Z478⟩,⟨(R u124 Z1457 124),Z5173,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2280 124),Z6260,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩,⟨⟨Z595,Z4531,Z595,Z595⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R Z7298 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R Z7405 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4603,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1815 u100 100),Z5572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3883,(R Z7538 u64 64),(R Z166 u20 20)⟩,⟨(R Z1036 u88 88),Z4854,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1996 39),Z6002,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),Z6602,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z354,Z4103,Z354,Z354⟩,⟨(R Z1330 u30 30),Z5042,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R u124 Z3090 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z508,(R Z4293 u20 20),Z508,Z508⟩,⟨(R u93 Z1495 93),Z5241,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R Z7074 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R (R Z7427 u16 16) u80 80) u88 88),Z35⟩,⟨(R Z750 u47 47),Z4742,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1833,(R Z5708 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z6478 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u20 20),(R (R Z7666 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1111 22),(R Z4911 u100 100),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u120 Z2070 120),Z6036,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6648,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z383,Z4148,Z383,Z383⟩,⟨(R u91 Z1395 91),(R Z5082 u20 20),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2231,Z6190,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6847 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 Z546 91),Z4401,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5298,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6328 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3505,(R Z7157 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R (R Z7447 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u22 Z901 22),Z4771,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1925,Z5796,Z1925,Z1925⟩,⟨Z2626,Z6536,Z2626,Z2626⟩⟩,⟨⟨Z284,Z4022,Z7741,Z284⟩,⟨Z1190,(R Z4941 u20 20),Z1190,Z1190⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u62 Z2964 62),(R (R Z6716 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1444 91),Z5139,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2253,Z6228,Z2253,Z2253⟩,⟨Z3319,(R (R Z6932 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z574,Z4449,Z574,Z574⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5367 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6356 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3582,Z7241,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z968,Z4815,Z968,Z968⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z6566 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4067,Z7797,(R u39 Z318 39)⟩,⟨(R u93 Z1286 93),Z4985,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6108,Z2176,Z2176⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6756,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z489,Z4235,Z489,Z489⟩,⟨(R u29 Z1474 29),(R Z5197 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u100 100),Z6268,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3392,(R Z7008 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨Z1734,Z5515,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z6402 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4655,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z6452 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,Z3894,(R Z7611 u64 64),Z175⟩,⟨(R Z1040 u88 88),(R Z4863 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6012,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2868 120),Z6612,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z360,Z4124,Z360,Z360⟩,⟨Z1347,Z5062,Z1347,Z1347⟩,⟨Z2205,Z6162,Z2205,Z2205⟩,⟨(R u124 Z3094 124),(R Z6820 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z512,Z4369,Z512,Z512⟩,⟨(R u93 Z1499 93),Z5261,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,(R (R Z7079 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4751,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,Z5718,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6496,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3995,(R (R Z7677 u64 64) u88 88),Z247⟩,⟨(R (R u22 Z1119 22) u30 30),Z4916,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z6044 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u49 Z2901 49),Z6664,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4156,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u91 Z1408 91),(R Z5105 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6855 u64 64),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5331 u20 20),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2467,(R (R Z6334 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3531,(R (R Z7188 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z929,Z4777,Z929,Z929⟩,⟨Z1943,Z5874,Z1943,Z1943⟩,⟨(R (R Z2651 u20 20) u56 56),Z6542,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z294 u86 86),Z4026,(R Z7753 u64 64),(R Z294 u86 86)⟩,⟨(R Z1197 u88 88),(R Z4946 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6076,Z2151,Z2151⟩,⟨(R u124 Z2976 124),Z6725,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z460,(R Z4215 u100 100),Z460,Z460⟩,⟨(R u124 (R u91 Z1448 91) 124),(R Z5148 u100 100),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R Z2266 u60 60),Z6240,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3325,(R (R Z6936 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z581,(R Z4516 u100 100),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5376 u20 20) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6364,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3595,Z7257,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R (R Z7476 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u91 Z979 91),Z4820,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1972,Z5976,Z1972,Z1972⟩,⟨(R u62 (R u22 Z2743 22) 62),Z6574,(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨Z331,Z4079,(R Z7814 u64 64),Z331⟩,⟨(R u93 Z1299 93),Z5005,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,Z6116,Z2180,Z2180⟩,⟨(R u91 Z3041 91),Z6768,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z496,(R Z4262 u20 20),Z496,Z496⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R Z5203 u20 20),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,Z7017,Z3399,Z3399⟩⟩,⟨⟨(R Z612 u80 80),(R Z4556 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1756,Z5535,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,Z7346,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7394 u64 64),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),(R Z4568 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1763,(R Z5545 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6424,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3876,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1019,Z4831,Z1019,Z1019⟩,⟨(R u39 Z1978 39),Z5988,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2772 120),Z6586,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z347,Z4086,(R Z7831 u64 64),Z347⟩,⟨Z1315,(R Z5015 u100 100),Z1315,Z1315⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨(R u124 Z3083 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z501,(R (R Z4276 u20 20) u100 100),Z501,Z501⟩,⟨(R u93 Z1488 93),Z5228,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R Z7067 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R (R Z7418 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),Z4733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1826,(R Z5612 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R Z6462 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3976,(R (R Z7651 u64 64) u88 88),Z188⟩,⟨(R Z1091 u86 86),Z4884,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u39 Z2035 39),Z6022,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2877 120),(R Z6626 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,⟨Z1354,Z5068,Z1354,Z1354⟩,⟨Z2217,(R (R Z6174 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3099 124),Z6830,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4380,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1553,(R Z5271 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7438 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4758 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1843,Z5738,Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6516,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z4007,(R Z7711 u64 64),Z262⟩,⟨Z1158,(R Z4927 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2110 109),(R Z6054 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6688 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6868 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4432 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5343 u20 20),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2478,(R (R Z6344 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3542,(R (R Z7193 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z934 u86 86),(R Z4788 u20 20),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1950 u46 46),Z5918,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2661 120),Z6554,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z299 u86 86),Z4050,(R Z7775 u64 64),(R Z299 u86 86)⟩,⟨(R u22 Z1204 22),Z4970,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨(R Z2159 u46 46),Z6088,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2992,Z6742,Z2992,Z2992⟩⟩,⟨⟨Z472,Z4225,Z472,Z472⟩,⟨(R u124 Z1454 124),Z5159,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2274 124),Z6256,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3335,(R (R Z6941 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z591 u16 16),Z4527,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5397 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R Z7277 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R (R Z7401 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4595,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5554,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3880,(R Z7505 u88 88),(R Z162 u20 20)⟩,⟨Z1030,Z4850,Z1030,Z1030⟩,⟨(R u39 Z1987 39),Z5996,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u63 Z2802 63),Z6596,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4095,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1322,Z5024,Z1322,Z1322⟩,⟨Z2191,Z6142,Z2191,Z2191⟩,⟨(R u124 Z3087 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z505,(R Z4288 u20 20),Z505,Z505⟩,⟨(R u93 Z1492 93),(R Z5237 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7071 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4738,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R Z6470 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3982,(R (R Z7659 u64 64) u88 88),(R Z192 u100 100)⟩,⟨(R u22 Z1105 22),Z4907,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2043,Z6030,Z2043,Z2043⟩,⟨(R u120 Z2887 120),Z6636,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4140,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1358,(R (R Z5078 u20 20) u100 100),Z1358,Z1358⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨(R u124 Z3103 124),Z6841,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z543,Z4387,Z543,Z543⟩,⟨(R u29 Z1567 29),Z5280,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z6322 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3498,(R Z7151 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R (R Z7444 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4763,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5768 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z6532 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R Z4012 u100 100),Z7734,Z275⟩,⟨Z1174,Z4932,Z1174,Z1174⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2952 62),Z6696,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4197,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1441 91),Z5121,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2247,Z6218,Z2247,Z2247⟩,⟨(R u124 Z3309 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z568,Z4442,Z568,Z568⟩,⟨(R Z1654 u88 88),(R (R Z5363 u20 20) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2485 u80 80),Z6350,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3559,(R (R Z7199 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R (R Z7462 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),(R Z4793 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1961,Z5958,Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4058 u20 20),(R Z7786 u64 64),(R u39 Z309 39)⟩,⟨Z1254,Z4980,Z1254,Z1254⟩,⟨Z2170,(R Z6100 u64 64),Z2170,Z2170⟩,⟨(R u63 Z3016 63),Z6753,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z483,Z4230,Z483,Z483⟩,⟨(R u124 Z1458 124),Z5178,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2281,Z6262,Z2281,Z2281⟩,⟨Z3352,(R Z6974 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨Z1729,(R Z5511 u100 100),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R Z7300 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7406 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z671,Z4604,Z671,Z671⟩,⟨(R Z1817 u103 103),(R Z5598 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6442,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3884,Z7547,(R Z167 u20 20)⟩,⟨(R Z1037 u88 88),(R Z4859 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6004,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2820 120),Z6604,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z356,Z4104,Z356,Z356⟩,⟨Z1336,(R Z5057 u20 20),Z1336,Z1336⟩,⟨Z2199,Z6152,Z2199,Z2199⟩,⟨(R u124 Z3091 124),(R Z6805 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z509,(R Z4294 u20 20),Z509,Z509⟩,⟨(R u93 Z1496 93),Z5242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R (R Z7075 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3730,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z767,Z4744,Z767,Z767⟩,⟨Z1834,(R Z5710 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z6484 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3988 u20 20),(R Z7668 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1114 22),Z4912,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2071,Z6038,Z2071,Z2071⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6656,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z386,(R Z4151 u100 100),Z386,Z386⟩,⟨(R u91 Z1396 91),(R Z5083 u20 20),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2232,Z6192,Z2232,Z2232⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6848,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R u93 Z1581 93),(R Z5327 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6329 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3506,(R (R Z7173 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R (R Z7448 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),Z4773,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨Z2628,Z6537,Z2628,Z2628⟩⟩,⟨⟨Z286,Z4023,Z7742,Z286⟩,⟨Z1193,(R (R Z4942 u20 20) u100 100),Z1193,Z1193⟩,⟨Z2139,Z6070,Z2139,Z2139⟩,⟨(R u62 Z2965 62),Z6721,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4203,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1445 91),Z5141,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2255,(R (R Z6234 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3320,(R (R Z6933 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z575,Z4451,Z575,Z575⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5368 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6358,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3585,Z7248,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,(R (R Z7468 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z969,(R Z4816 u100 100),Z969,Z969⟩,⟨Z1967,(R (R Z5970 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u39 Z320 39),Z4070,Z7799,(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),Z4986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R (R Z6110 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3033 124),Z6757,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z491,Z4236,Z491,Z491⟩,⟨(R u29 Z1475 29),(R (R Z5198 u20 20) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6270,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,Z7009,Z3393,Z3393⟩⟩,⟨⟨Z606,(R Z4553 u100 100),Z606,Z606⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,(R Z7336 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R (R Z7412 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z714,Z4656,Z714,Z714⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6454 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3918,(R Z7617 u64 64),Z178⟩,⟨(R Z1041 u88 88),Z4869,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨(R u120 Z2869 120),Z6614,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z363,(R Z4126 u20 20),Z363,Z363⟩,⟨Z1348,(R Z5063 u100 100),Z1348,Z1348⟩,⟨Z2209,(R Z6168 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3095 124),(R Z6821 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z513,Z4370,Z513,Z513⟩,⟨(R u93 Z1527 93),Z5262,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R (R Z7434 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),(R Z4752 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1838,Z5719,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6498,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3998,Z7691,(R u22 Z255 22)⟩,⟨(R (R u22 Z1120 22) u30 30),(R Z4921 u20 20),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u49 Z2902 49),Z6666,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4162,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1409 91),Z5106,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R u63 Z3229 63),Z6856,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u91 Z554 91),Z4427,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1593 93),(R Z5334 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R (R Z6336 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3534,(R (R Z7189 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R (R Z7453 u16 16) u80 80),Z88⟩,⟨(R Z930 u86 86),Z4778,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1945 u46 46),Z5886,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6544,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z295,Z4027,(R Z7758 u64 64),Z295⟩,⟨(R Z1198 u88 88),(R Z4947 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨Z2982,(R Z6730 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z465,(R Z4216 u100 100),Z465,Z465⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5150 u100 100),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R Z2267 u60 60),Z6242,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3327,(R (R Z6937 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z585,Z4517,Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5377 u20 20) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2503 49),Z6366,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u91 Z980 91),Z4821,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R u62 Z2751 62),Z6576,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z332,Z4080,(R Z7816 u64 64),Z332⟩,⟨Z1307,Z5006,Z1307,Z1307⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨(R u124 Z3079 124),Z6772,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z497,(R Z4269 u20 20),Z497,Z497⟩,⟨(R u93 Z1484 93),Z5222,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6280,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R Z7021 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z613 u80 80),(R Z4562 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1759 u100 100),Z5536,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,Z7347,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R (R Z7398 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z618,(R Z4571 u100 100),Z618,Z618⟩,⟨Z1765,(R Z5546 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z139,Z3877,(R (R Z7486 u16 16) u80 80),Z139⟩,⟨Z1023,Z4832,Z1023,Z1023⟩,⟨(R u39 Z1980 39),Z5990,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2785 u86 86) u126 126),Z6588,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4087,(R Z7847 u64 64),(R Z348 u103 103)⟩,⟨Z1316,(R Z5016 u100 100),Z1316,Z1316⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u124 Z3084 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z502,(R Z4278 u20 20),Z502,Z502⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,(R (R Z7068 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7420 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),Z4734,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1827,Z5618,Z1827,Z1827⟩,⟨Z2574,(R Z6464 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z189 u100 100),Z3978,(R Z7652 u88 88),(R Z189 u100 100)⟩,⟨(R u22 Z1098 22),Z4889,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u39 Z2037 39),Z6024,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2878 120),(R Z6628 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4136,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1355,(R Z5074 u20 20),Z1355,Z1355⟩,⟨Z2219,(R (R Z6176 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3100 124),Z6832,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z539,(R Z4382 u100 100),Z539,Z539⟩,⟨(R u29 Z1555 29),(R Z5272 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3493,Z7138,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R (R Z7439 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4759,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,(R Z5754 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4008,Z7718,(R u22 Z263 22)⟩,⟨Z1167,Z4928,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z6056 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z6690,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4171,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R Z5117 u100 100),Z1425,Z1425⟩,⟨Z2243,Z6210,Z2243,Z2243⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6873 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z560,Z4434,Z560,Z560⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5345 u20 20),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2482,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2482,Z2482⟩,⟨Z3545,(R (R Z7195 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z936,(R (R Z4789 u20 20) u100 100),Z936,Z936⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6556,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z300,Z4051,Z7776,Z300⟩,⟨Z1209,Z4972,Z1209,Z1209⟩,⟨(R Z2161 u46 46),Z6090,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2997 u126 126),(R Z6747 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,Z4226,Z475,Z475⟩,⟨(R u124 Z1455 124),Z5160,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2275,Z6257,Z2275,Z2275⟩,⟨Z3337,(R (R Z6943 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5398 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R Z7291 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7402 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5566,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3881,(R (R Z7511 u64 64) u88 88),(R Z164 u20 20)⟩,⟨Z1031,Z4852,Z1031,Z1031⟩,⟨(R u39 Z1989 39),Z5998,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z6597 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4099,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,Z5036,Z1323,Z1323⟩,⟨Z2192,Z6144,Z2192,Z2192⟩,⟨(R u124 Z3088 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z506,(R Z4290 u20 20),Z506,Z506⟩,⟨(R u93 Z1493 93),Z5238,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7072 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4740,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R Z6472 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3983,(R Z7660 u88 88),(R Z193 u100 100)⟩,⟨(R u22 Z1107 22),Z4908,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2045,Z6032,Z2045,Z2045⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6640,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4146,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1359,(R Z5079 u20 20),Z1359,Z1359⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨(R u124 Z3104 124),Z6842,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4395,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5292,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6324 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R Z7445 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4768 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1920 u103 103),(R Z5769 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z6533,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,Z4015,Z7735,Z277⟩,⟨Z1186,(R Z4938 u20 20),Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2953 62),(R Z6700 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1442 91),Z5122,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2249,Z6220,Z2249,Z2249⟩,⟨(R u120 Z3310 120),(R (R Z6902 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z569,Z4445,Z569,Z569⟩,⟨(R Z1655 u80 80),(R Z5364 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2486 u80 80),Z6352,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3566,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3850,(R (R Z7463 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4794 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4059 u20 20),(R Z7790 u64 64),(R u39 Z310 39)⟩,⟨(R Z1278 u27 27),(R Z4981 u100 100),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R (R Z3023 u27 27) u60 60),Z6754,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z486,Z4231,Z486,Z486⟩,⟨(R u124 Z1459 124),(R Z5194 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2284 124),Z6264,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3357,(R Z6975 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z600,Z4534,Z600,Z600⟩,⟨Z1730,Z5512,Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7304 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7408 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4651,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,Z3885,(R Z7551 u64 64),Z172⟩,⟨(R Z1038 u88 88),(R Z4861 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6006,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6606,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z357,Z4122,Z357,Z357⟩,⟨Z1341,Z5059,Z1341,Z1341⟩,⟨Z2203,Z6154,Z2203,Z2203⟩,⟨(R u124 Z3092 124),(R Z6817 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z510,(R Z4295 u20 20),Z510,Z510⟩,⟨(R u93 Z1497 93),(R Z5258 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z7076 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4745,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1835,(R Z5711 u100 100),Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3993,(R Z7671 u88 88),(R u65 Z233 65)⟩,⟨(R (R u22 Z1116 22) u30 30),Z4914,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨(R u120 Z2072 120),Z6040,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6658,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z392,(R Z4152 u100 100),Z392,Z392⟩,⟨(R u91 Z1406 91),Z5102,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z6849,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4403,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1582 93),(R Z5329 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3527,Z7177,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R (R Z7449 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z923,(R Z4774 u100 100),Z923,Z923⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨(R (R Z2649 u56 56) u60 60),Z6538,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z288,Z4024,(R Z7747 u64 64),Z288⟩,⟨(R Z1195 u88 88),(R Z4943 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,Z6072,Z2144,Z2144⟩,⟨(R Z2970 u60 60),Z6722,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5142,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2257,(R (R Z6236 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3323,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨Z1659,(R (R Z5373 u20 20) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z6360,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3589,Z7249,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u91 Z970 91),Z4817,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1969,(R (R Z5972 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2734,Z6570,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4071,(R Z7802 u64 64),Z328⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5002 u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2178,(R (R Z6112 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z6763 u64 64),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z492,(R Z4258 u20 20),Z492,Z492⟩,⟨(R u29 Z1477 29),(R Z5199 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6272,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3395,Z7011,Z3395,Z3395⟩⟩,⟨⟨Z607,(R Z4554 u100 100),Z607,Z607⟩,⟨Z1736,(R Z5532 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7344,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R (R Z7413 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z715,Z4673,Z715,Z715⟩,⟨Z1823,(R Z5608 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R Z6456 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,Z3954,(R Z7643 u88 88),Z179⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4870,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨(R u39 Z2031 39),Z6016,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2871 120),Z6616,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z365,(R Z4127 u20 20),Z365,Z365⟩,⟨Z1349,Z5064,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6170,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3096 124),(R Z6822 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z517,Z4377,Z517,Z517⟩,⟨(R u93 Z1529 93),Z5263,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R Z7111 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R (R Z7435 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z776,Z4754,Z776,Z776⟩,⟨Z1839,Z5720,Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z6500,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z3999,(R Z7696 u64 64),Z256⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z6048,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2907 49),(R Z6672 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4163,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1410 91),Z5108,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6857,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),Z4428,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z5335 u20 20),Z1606,Z1606⟩,⟨Z2472,(R (R Z6337 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3536,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R (R Z7454 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z931 u86 86),Z4779,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1946 u46 46),(R (R Z5894 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6546,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z296 u86 86),Z4028,(R Z7762 u64 64),(R Z296 u86 86)⟩,⟨(R Z1199 u88 88),Z4966,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨(R u124 Z2986 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z466,Z4218,Z466,Z466⟩,⟨Z1451,(R Z5151 u100 100),Z1451,Z1451⟩,⟨Z2269,(R Z6246 u88 88),Z2269,Z2269⟩,⟨Z3328,(R (R Z6938 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u16 16),Z4519,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5383 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R Z7271 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R (R Z7480 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z985,Z4827,Z985,Z985⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R u62 (R u22 Z2752 22) 62),Z6578,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨Z334,(R Z4082 u100 100),(R Z7822 u64 64),Z334⟩,⟨Z1309,Z5007,Z1309,Z1309⟩,⟨Z2183,(R Z6122 u88 88),Z2183,Z2183⟩,⟨(R u124 Z3080 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z498,(R Z4270 u20 20),Z498,Z498⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6282,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z7030 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z614 u80 80),(R Z4563 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1760 u100 100),Z5537,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2522,Z6418,Z2522,Z2522⟩,⟨Z3651,Z7363,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4572 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u39 Z1770 39),Z5552,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z141,Z3878,(R (R (R Z7487 u16 16) u64 64) u80 80),Z141⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨(R u39 Z1983 39),Z5992,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,Z6590,Z2787,Z2787⟩⟩,⟨⟨(R Z349 u103 103),Z4088,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1317,Z5022,Z1317,Z1317⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨(R u124 Z3085 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z503,(R Z4280 u20 20),Z503,Z503⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z722,(R Z4735 u20 20),Z722,Z722⟩,⟨Z1828,Z5619,Z1828,Z1828⟩,⟨Z2575,(R Z6466 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z190 u100 100),Z3979,(R Z7653 u88 88),(R Z190 u100 100)⟩,⟨(R u22 Z1099 22),Z4904,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u39 Z2039 39),(R Z6025 u64 64),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2880 120),Z6630,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4138,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1356,(R Z5075 u20 20),Z1356,Z1356⟩,⟨Z2220,Z6178,Z2220,Z2220⟩,⟨(R u124 Z3101 124),Z6839,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u91 Z541 91),Z4385,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1556 29),Z5278,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R (R Z7441 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4761,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5755 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2613 113),Z6524,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z265,(R Z4010 u100 100),(R Z7722 u64 64),Z265⟩,⟨Z1169,Z4930,Z1169,Z1169⟩,⟨(R u109 Z2116 109),Z6058,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),Z5118,(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6877 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z565,Z4435,Z565,Z565⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z5346 u20 20),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R Z2483 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3553,(R (R Z7196 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R (R Z957 u20 20) u27 27),(R Z4790 u20 20),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨(R u120 Z2667 120),Z6558,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z305,Z4052,Z7778,Z305⟩,⟨(R u22 Z1215 22),Z4973,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨Z2999,Z6748,Z2999,Z2999⟩⟩,⟨⟨Z476,Z4227,Z476,Z476⟩,⟨Z1456,Z5172,Z1456,Z1456⟩,⟨(R u124 Z2278 124),Z6258,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3339,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z594,Z4529,Z594,Z594⟩,⟨Z1712,(R Z5403 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R (R Z7296 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R (R Z7403 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4602,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5567,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z6438,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3882,(R Z7530 u64 64),(R Z165 u20 20)⟩,⟨Z1035,Z4853,Z1035,Z1035⟩,⟨(R u39 Z1993 39),Z6000,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6600 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1327,Z5037,Z1327,Z1327⟩,⟨Z2197,Z6146,Z2197,Z2197⟩,⟨(R u124 Z3089 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z507,(R Z4292 u20 20),Z507,Z507⟩,⟨(R u93 Z1494 93),Z5240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R (R Z7073 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4741 u100 100),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R Z6476 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R Z7662 u88 88),(R u1 Z195 1)⟩,⟨(R u22 Z1108 22),Z4910,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2048,Z6034,Z2048,Z2048⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6644,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨(R u91 Z1394 91),(R Z5081 u20 20),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2229,(R Z6188 u88 88),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z545,Z4399,Z545,Z545⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5293,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6326 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3503,Z7154,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z7446 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z883,Z4770,Z883,Z883⟩,⟨Z1924,(R Z5774 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6534,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z4016,(R Z7740 u64 64),Z282⟩,⟨Z1187,(R Z4939 u20 20),Z1187,Z1187⟩,⟨Z2133,Z6066,Z2133,Z2133⟩,⟨(R u62 Z2963 62),Z6714,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4201,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5138 u100 100),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2251,Z6224,Z2251,Z2251⟩,⟨Z3318,(R (R Z6917 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z573,Z4447,Z573,Z573⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5366 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),(R Z6354 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3581,Z7239,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3852,(R (R Z7464 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u91 Z967 91),Z4813,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R Z6565 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4065,(R Z7793 u64 64),(R u39 Z315 39)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4982,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨(R u124 Z3028 124),Z6755,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z488,Z4232,Z488,Z488⟩,⟨(R u29 Z1473 29),(R Z5195 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2287 124),Z6266,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3359,(R Z7000 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z601,Z4535,Z601,Z601⟩,⟨Z1733,Z5514,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R (R Z7305 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4652,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1820,Z5601,Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R Z6448 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z3886,(R Z7604 u64 64),Z173⟩,⟨Z1039,(R Z4862 u100 100),Z1039,Z1039⟩,⟨(R (R u39 Z2001 39) u47 47),Z6008,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2867 120),Z6608,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z359,Z4123,Z359,Z359⟩,⟨Z1345,Z5060,Z1345,Z1345⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨(R u124 Z3093 124),(R Z6819 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z511,(R Z4296 u20 20),Z511,Z511⟩,⟨(R u93 Z1498 93),Z5259,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7077 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4746,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1836,(R Z5712 u100 100),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6494,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3994,(R (R Z7672 u64 64) u88 88),Z244⟩,⟨(R (R u22 Z1117 22) u30 30),Z4915,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R u120 Z2076 120),(R (R Z6042 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4155,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1407 91),Z5104,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2236,Z6196,Z2236,Z2236⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z6850,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4404,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5330 u20 20) u100 100),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2466,(R (R Z6332 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3528,Z7181,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R (R Z7450 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z924,Z4775,Z924,Z924⟩,⟨Z1940,Z5838,Z1940,Z1940⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6540,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z291,Z4025,Z7748,Z291⟩,⟨(R Z1196 u88 88),(R Z4945 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,Z6074,Z2150,Z2150⟩,⟨(R u124 Z2975 124),Z6724,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R u91 Z1447 91),Z5143,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2260,Z6238,Z2260,Z2260⟩,⟨Z3324,(R (R Z6935 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z580,(R Z4515 u100 100),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5375 u20 20) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3591,Z7250,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R (R Z7474 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),Z4819,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u62 Z2742 62),Z6572,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z329,Z4078,(R Z7807 u64 64),Z329⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5003,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2179,Z6114,Z2179,Z2179⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z495,(R Z4259 u20 20),Z495,Z495⟩,⟨(R u29 Z1480 29),(R Z5201 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,(R Z7015 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z611,(R Z4555 u100 100),Z611,Z611⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,Z7345,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7414 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z4675,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1824,(R Z5610 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R Z6458 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z181,Z3974,(R Z7645 u88 88),Z181⟩,⟨(R u93 Z1082 93),Z4871,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2032 39),Z6018,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2872 120),Z6620,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z366,(R Z4128 u20 20),Z366,Z366⟩,⟨Z1350,Z5066,Z1350,Z1350⟩,⟨(R Z2211 u47 47),Z6172,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3097 124),(R Z6823 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z519,Z4378,Z519,Z519⟩,⟨(R u93 Z1532 93),(R Z5268 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z7128,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R (R Z7436 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1840,Z5732,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6504,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u22 Z259 22),Z4000,Z7699,(R u22 Z259 22)⟩,⟨Z1154,Z4924,Z1154,Z1154⟩,⟨(R u45 Z2089 45),Z6050,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2908 49),Z6676,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4164,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1411 91),Z5109,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2240,Z6204,Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6862 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,(R Z4430 u100 100),Z556,Z556⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5341 u20 20),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2473,(R (R Z6338 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3538,(R (R Z7191 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R (R Z7455 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z932 u86 86),(R Z4785 u20 20),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1948 u46 46),Z5910,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6548,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z297 u86 86),Z4031,Z7769,(R Z297 u86 86)⟩,⟨Z1200,Z4968,Z1200,Z1200⟩,⟨(R Z2157 u46 46),Z6084,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z2987 124),Z6738,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z470,Z4219,Z470,Z470⟩,⟨(R u124 Z1452 124),(R Z5152 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),Z6252,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3331,(R (R Z6939 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u16 16),Z4520,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5384 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7272,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R (R Z7481 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1017,(R Z4828 u100 100),Z1017,Z1017⟩,⟨Z1975,(R Z5984 u88 88),Z1975,Z1975⟩,⟨(R u62 (R u22 Z2754 22) 62),Z6580,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z340,(R Z4083 u100 100),(R Z7826 u64 64),Z340⟩,⟨Z1310,(R Z5012 u100 100),Z1310,Z1310⟩,⟨Z2184,Z6128,Z2184,Z2184⟩,⟨(R u124 Z3081 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z499,(R Z4272 u20 20),Z499,Z499⟩,⟨(R u93 Z1486 93),(R Z5225 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R Z7038 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4564 u100 100),Z615,Z615⟩,⟨(R Z1761 u100 100),(R Z5542 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2523 49),Z6420,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3652,(R Z7376 u64 64),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40728 ok40728)
