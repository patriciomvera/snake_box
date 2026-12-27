import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s22601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080963976328511542) (lf 57349) (lf 57349)) (node (lf 135802505322663) (lf 1130512368188047382) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 936856485773213734) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 11610988677) (lf 9298059827641410191404) (lf 11610988677) (lf 11610988677)) (node (lf 1630403) (lf 1130533264412213352) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1071971073811923014) (lf 15906676901) (lf 15906676901)) (lf 3482023)) (node (node (lf 12617678988) (lf 1135012671294242868) (lf 12617678988) (lf 12617678988)) (node (lf 13758980235) (lf 1098986070345678916) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140) (lf 954858789453594670)) (node (node (lf 846771849111306380) (lf 1008922878185996360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771093) (lf 972878684111962168) (lf 134704738771093) (lf 134704738771093)) (lf 135805928259798) (lf 1080976073842098252))) (node (node (node (lf 1597587) (lf 112160387219532) (lf 1597587) (lf 1597587)) (node (lf 12953526453) (lf 1130511269750145062) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 7305793459875714990136) (lf 16980353229) (lf 16980353229)) (lf 3277113)) (node (node (lf 945853788350218387) (lf 7379508373079091216430) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 117111747289221) (lf 91268995678246) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1062968273274765400) (lf 16577798375) (lf 16577798375)) (lf 3408255)) (node (node (lf 88255274414894044026257412) (lf 963875885588070454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306960629957) (lf 1044953869933412440) (lf 130306960629957) (lf 130306960629957)) (lf 1974385) (lf 105565331415094)) (node (node (lf 7583686701) (lf 9298239993616737894484) (lf 7583686701) (lf 7583686701)) (node (lf 12618104419557713788950) (lf 127557308629096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1693418338862825560) (lf 1135023662652096579))) (node (node (node (lf 2617434119) (lf 1135024764043100246) (lf 2617434119) (lf 2617434119)) (node (lf 2056363) (lf 1130538758749208632) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 9003056044246666379320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 7822230218758660702340) (lf 1080969475363045422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1035945575395639430) (lf 1062930885047582740) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 9003056061838852423768) (lf 15638257865) (lf 15638257865)) (lf 117660831645782)) (node (node (lf 127005875364007) (lf 1135030263614505014) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353741) (lf 13959807116) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587536) (lf 116561118781524)) (node (node (lf 93091568025198314593337364) (lf 138004682309742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 140753461428334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212) (lf 105564660236332))) (node (node (node (lf 13490004103) (lf 1008906383632285740) (lf 13490004103) (lf 13490004103)) (node (lf 12953575599) (lf 1130537660177088582) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1071971073677705284) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 84122774184073) (lf 9298122879135705120814) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107132035269) (lf 114360350474278) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 1153056760375722092) (lf 139104396091627) (lf 139104396091627)) (lf 123156846370860)) (node (node (lf 1044936279761125512) (lf 117660629778510) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 64327403610181) (lf 140753864065140) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576213) (lf 109956397858883)) (node (node (lf 31339772698647) (lf 16846028942) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493337) (lf 1153049058022850582) (lf 123709622493337) (lf 123709622493337)) (lf 3293443) (lf 123156980498478)))) (node (node (node (node (lf 1138821) (lf 12886147150) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 1130534358420930582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967398977738) (lf 9002902911963730853926) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3260711)) (node (node (lf 95667109314694) (lf 1135001672419491884) (lf 95667109314694) (lf 95667109314694)) (node (lf 46734412161093) (lf 140754334580840) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 8560262136579375169606) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539321)) (node (node (lf 120958896734348) (lf 1008922876843819060) (lf 120958896734348) (lf 120958896734348)) (node (lf 1495245658989871172) (lf 972886380290703430) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 7584211023) (lf 1080971124630487086)) (node (node (lf 1433647) (lf 1135030264822464584) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 114362363789380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805122822326) (lf 116553870327875))) (node (node (node (lf 4630683653) (lf 1080976070956417100) (lf 4630683653) (lf 4630683653)) (node (lf 864792845495992472) (lf 1130531060959739942) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123710025179345) (lf 7969885253729721565240) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 99516071190675) (lf 864791195690647598) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412670170696942895236) (lf 13959807112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 140751985573976) (lf 16040911047) (lf 16040911047)) (lf 3539327)) (node (node (lf 15369412773) (lf 7896107283534492270646) (lf 15369412773) (lf 15369412773)) (node (lf 8117504253868195217548) (lf 140751984984152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194665) (lf 123157517459510)) (node (node (lf 3691421747) (lf 1135039062526099568) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 135253890023542) (lf 122610110881991) (lf 122610110881991)) (lf 2056427) (lf 131956429054064))) (node (node (node (lf 10134560903) (lf 6715398563727063498796) (lf 10134560903) (lf 10134560903)) (node (lf 8389107757) (lf 1130522266879852612) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 9076897063737167347768) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 100615582834835) (lf 1008916279371300910) (lf 100615582834835) (lf 100615582834835)) (node (lf 57730333745223) (lf 1062931984559210518) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1153051261475323992) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 131954482806896)) (node (node (lf 11208532105) (lf 954873085050912840) (lf 11208532105) (lf 11208532105)) (node (lf 131956429430988) (lf 114360216289316) (lf 131956429430988) (lf 131956429430988)) (lf 16577896691) (lf 117660629778499)) (node (node (lf 134702591025331) (lf 137999716286500) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 936857584076898324) (lf 1777753) (lf 1777753)) (lf 3129454) (lf 954857689203769388))) (node (node (node (lf 13490135177) (lf 918839888643194924) (lf 13490135177) (lf 13490135177)) (node (lf 141300197728441) (lf 138004280246376) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 8781623064364780814404) (lf 7047258149) (lf 7047258149)) (lf 3490139)) (node (node (lf 119307280507017) (lf 864791196093300788) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595131529) (lf 140748629540902) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091621) (lf 1080971124496269356)) (node (node (lf 11745468587) (lf 963886881375436884) (lf 11745468587) (lf 11745468587)) (node (lf 102762089264516544363790356) (lf 891795199121473558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513849524) (lf 123158725681224)) (node (node (lf 11437512781245968695334) (lf 17181925518) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1008925627905540248) (lf 1153012775078117412) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3383707) (lf 900818891721736244)))) (node (node (node (node (lf 1138823) (lf 131954281480304) (lf 1138823) (lf 1138823)) (node (lf 1515577) (lf 1130504672546062372) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1071971071664439334) (lf 8389369933) (lf 8389369933)) (lf 3211569)) (node (node (lf 11678113926) (lf 1008923975818592300) (lf 11678113926) (lf 11678113926)) (node (lf 97926681115941660810297348) (lf 1130537662861443182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 9003056051943247773766) (lf 7047274567) (lf 7047274567)) (lf 3391869)) (node (node (lf 1351843) (lf 8855401024664405458996) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 140750777024582) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090799) (lf 105565196410932)) (node (node (lf 131403384938639) (lf 9298113888429124780108) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834291348) (lf 140750642856004) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913337) (lf 131954482479182))) (node (node (node (lf 11074084997) (lf 15033630798) (lf 11074084997) (lf 11074084997)) (node (lf 1548467) (lf 1130511270958104632) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 1062963873617641528) (lf 141302345474265) (lf 141302345474265)) (lf 3293509)) (node (node (lf 10268876933) (lf 8855256906177794457646) (lf 10268876933) (lf 10268876933)) (node (lf 98531217821732469624815622) (lf 130851414278254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1071986467645800556) (lf 15503777959) (lf 15503777959)) (lf 107214598766646)) (node (node (lf 10847144912193109418018) (lf 9298077847537477845046) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898083468) (lf 1099008060578234476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363561) (lf 109964049014856)) (node (node (lf 16308953267) (lf 137999850471462) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1108004265119367256) (lf 135804116164807) (lf 135804116164807)) (lf 1711436585662906428) (lf 138553498501187))) (node (node (node (lf 11208351879) (lf 7895990184446622285868) (lf 11208351879) (lf 11208351879)) (node (lf 16980123837) (lf 1130537660042870852) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 7969885260326791331908) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 118209782161559) (lf 1008918478394589230) (lf 118209782161559) (lf 118209782161559)) (node (lf 110514274869385) (lf 891802895300214820) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1153056759033544792) (lf 15772246187) (lf 15772246187)) (lf 783720897659125804)) (node (node (lf 15637733513) (lf 1135017070146060360) (lf 15637733513) (lf 15637733513)) (node (lf 5704933395) (lf 1098987170125742150) (lf 5704933395) (lf 5704933395)) (lf 16577880243) (lf 15033983168)) (node (node (lf 134702591025301) (lf 138003205947480) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 1153029266813255702) (lf 5973385289) (lf 5973385289)) (lf 141304224555201) (lf 1135001674298916908))) (node (node (node (lf 11476770955) (lf 123158188621868) (lf 11476770955) (lf 11476770955)) (node (lf 140750441922748) (lf 138005219770486) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 9003056050843736145988) (lf 7852564517) (lf 7852564517)) (lf 3309923)) (node (node (lf 119309428007049) (lf 9297978767246163886132) (lf 119309428007049) (lf 119309428007049)) (node (lf 8560262142083443769540) (lf 972878683709308984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091565) (lf 810743601377476654)) (node (node (lf 15772016811) (lf 123159665180758) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400518164) (lf 114360216305700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974963) (lf 112155421147203)) (node (node (lf 135802102669491) (lf 1130511268542185492) (lf 135802102669491) (lf 135802102669491)) (node (lf 680011) (lf 1153030367264423972) (lf 680011) (lf 680011)) (lf 3408159) (lf 1080962876816883764)))) (node (node (node (node (lf 1204363) (lf 954873082366558280) (lf 1204363) (lf 1204363)) (node (lf 101717107974297) (lf 1130537657895387172) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843421) (lf 1153040263003439142) (lf 1843421) (lf 1843421)) (lf 3424565)) (node (node (lf 10134659219) (lf 1135030262943416364) (lf 10134659219) (lf 10134659219)) (node (lf 112713432342661) (lf 140754334679156) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 1153052359779008582) (lf 7986798663) (lf 7986798663)) (lf 3506557)) (node (node (lf 1351717) (lf 900825490804768822) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 130855843463278) (lf 121510062301381) (lf 121510062301381)) (lf 1080995317913796782) (lf 123157382455348)) (node (node (lf 1071961176664260750) (lf 123159664312398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 1098987170259959878) (lf 65426915254295) (lf 65426915254295)) (lf 7852597337) (lf 123159530078275))) (node (node (node (lf 13221601413) (lf 1080980469002928212) (lf 13221601413) (lf 13221601413)) (node (lf 1564843) (lf 1130531062167699512) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 140751448506424) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293511)) (node (node (lf 117110136316053) (lf 105564793847854) (lf 117110136316053) (lf 117110136316053)) (node (lf 1035945575462789314) (lf 747678911131074580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161865) (lf 1108016364176457838) (lf 7584161865) (lf 7584161865)) (lf 112160387203139)) (node (node (lf 11745419399) (lf 9298113876334496874550) (lf 11745419399) (lf 11745419399)) (node (lf 183625824460870) (lf 140753461379182) (lf 183625824460870) (lf 183625824460870)) (lf 132507057856721) (lf 112163071557699)) (node (node (lf 64325255864357) (lf 16846028936) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976533143) (lf 1108015260235645036) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719037) (lf 1135039060579942512))) (node (node (node (lf 13356032135) (lf 7379508371979579588652) (lf 13356032135) (lf 13356032135)) (node (lf 1548461) (lf 1130522267014070342) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 1153030369411907652) (lf 1925283) (lf 1925283)) (lf 3408215)) (node (node (lf 963870386017198226) (lf 8855392014166615818286) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 128107668906183) (lf 1071946880395362340) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 9076870070726705397868) (lf 68727060930605) (lf 68727060930605)) (lf 918828892922937388)) (node (node (lf 15637880969) (lf 123158994092108) (lf 15637880969) (lf 15637880969)) (node (lf 16309215443) (lf 129756331868268) (lf 16309215443) (lf 16309215443)) (lf 8389566549) (lf 138551351337084)) (node (node (lf 9002857885867424759956) (lf 137998776778774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 972891878788366358) (lf 123709622509769) (lf 123709622509769)) (lf 141304157438144) (lf 918829991696367662))) (node (node (node (lf 13624500363) (lf 7822320301741961707564) (lf 13624500363) (lf 13624500363)) (node (lf 581699) (lf 1130534362850115672) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1153055658179723332) (lf 15638241477) (lf 15638241477)) (lf 3228009)) (node (node (lf 972878684850667656) (lf 954868686199095348) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8560262142083443769480) (lf 972885280779075652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298240007368016167116) (lf 105564794544174)) (node (node (lf 7315234853) (lf 138553499058300) (lf 7315234853) (lf 7315234853)) (node (lf 117112149942421) (lf 114360350523430) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575) (lf 123158993141827)) (node (node (lf 101717107859607) (lf 140754333892628) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 7305739406784581795878) (lf 1810635) (lf 1810635)) (lf 3178789) (lf 918834389742878774))))) (node (node (node (node (node (lf 155653) (lf 1135007171857055798) (lf 155653) (lf 155653)) (node (lf 135801968320663) (lf 138002669158422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1153029267886997542) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 13758472325) (lf 7822338316140471222316) (lf 13758472325) (lf 13758472325)) (node (lf 1663171) (lf 1130534363923857512) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1098992671576195142) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 14765162636) (lf 1008916279773954100) (lf 14765162636) (lf 14765162636)) (node (lf 15772246155) (lf 1107993269600436292) (lf 15772246155) (lf 15772246155)) (lf 9298240007367613317292) (lf 123156980588590)) (node (node (lf 1062952877763674276) (lf 8855392028460266979400) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007206597) (lf 1044936278150021176) (lf 134705007206597) (lf 134705007206597)) (lf 135805928259766) (lf 1135019267223158860))) (node (node (node (lf 7158066364012550996100) (lf 954875281389813836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106115288703129) (lf 1130512369261789222) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810637) (lf 936856486981173304) (lf 1810637) (lf 1810637)) (lf 3359035)) (node (node (lf 1220629) (lf 7822230230848925761582) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 101164600328248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 1071975472529522776) (lf 15638257863) (lf 15638257863)) (lf 3441023)) (node (node (lf 12148121765) (lf 123158188703798) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 1062968268442927192) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946281) (lf 900827140072210486)) (node (node (lf 925743) (lf 1080987070233444438) (lf 925743) (lf 925743)) (node (lf 12618104419557713690646) (lf 129756331884652) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1693418338862694456) (lf 123159664312387))) (node (node (node (lf 4764917767) (lf 131956428963952) (lf 4764917767) (lf 4764917767)) (node (lf 1126004373065187498) (lf 140754334187576) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892581) (lf 9076843020541638803512) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 1237015) (lf 1135012670891589678) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 1071938084302340116) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 9076843038133824847960) (lf 16175145189) (lf 16175145189)) (lf 15033630787)) (node (node (lf 127005338427527) (lf 9298239977124063477814) (lf 127005338427527) (lf 127005338427527)) (node (lf 132506252353737) (lf 118756786405464) (lf 132506252353737) (lf 132506252353737)) (lf 1153054011597586640) (lf 116561118134339)) (node (node (lf 93091568007182266614972436) (lf 138005084962932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 1108019658282156148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700) (lf 900814493675225132))) (node (node (node (lf 10268778629) (lf 8855256905078282829868) (lf 10268778629) (lf 10268778629)) (node (lf 12819292335) (lf 1130538759688732742) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1098992671441977412) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 101715094462613) (lf 1080987067549089838) (lf 101715094462613) (lf 101715094462613)) (node (lf 114912455598217) (lf 972868788104658982) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 9076897093423981297774) (lf 132507057873101) (lf 132507057873101)) (lf 123156845584428)) (node (node (lf 127555698213000) (lf 15033958478) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933972254741) (lf 1098959682469265428) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461525) (lf 109964249645128)) (node (node (lf 65424767508519) (lf 138004279705704) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307448473) (lf 9076861016248450646038) (lf 119311307448473) (lf 119311307448473)) (lf 3350935) (lf 1080959578282000430)))) (node (node (node (node (lf 1204357) (lf 116561118691412) (lf 1204357) (lf 1204357)) (node (lf 9076626847213796245654) (lf 1130537656955863062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 1153030367398641702) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 9597698182) (lf 1008922876306948140) (lf 9597698182) (lf 9597698182)) (node (lf 55531042054213) (lf 1130534364192292972) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8707836089169320017990) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 2342934) (lf 8855392017465150701620) (lf 2342934) (lf 2342934)) (node (lf 1495254455082893380) (lf 1044943974328762438) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 7584210991) (lf 1135002774548742190)) (node (node (lf 7449468967) (lf 9298239987019668127816) (lf 7449468967) (lf 7449468967)) (node (lf 8117540287063797563540) (lf 972885281181728836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1112522164304265398) (lf 117653516173379))) (node (node (node (lf 4630814725) (lf 1135019266484961356) (lf 4630814725) (lf 4630814725)) (node (lf 417835) (lf 1130537658029604902) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 8560181064089500958776) (lf 141302345490649) (lf 141302345490649)) (lf 3547567)) (node (node (lf 117108257235091) (lf 7379517380278345973806) (lf 117108257235091) (lf 117108257235091)) (node (lf 8412670172895966150788) (lf 118756786372696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1099005866386817128) (lf 16040911015) (lf 16040911015)) (lf 94568939978796)) (node (node (lf 8412526040113556504708) (lf 1008916279908171830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 1062977064535949416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192107241) (lf 123157516673078)) (node (node (lf 12282405043) (lf 137998642511892) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 17181573262) (lf 135804250415303) (lf 135804250415303)) (lf 2072701) (lf 131956428636227))) (node (node (node (lf 11208302727) (lf 864786797509853228) (lf 11208302727) (lf 11208302727)) (node (lf 12953559221) (lf 1130531062973005892) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1153055657374416952) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 118207768879251) (lf 8855337970971087274030) (lf 118207768879251) (lf 118207768879251)) (node (lf 57730333745221) (lf 140747555799062) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 1153052360986968152) (lf 7449976939) (lf 7449976939)) (lf 138549405089916)) (node (node (lf 15637733541) (lf 963880284305670216) (lf 15637733541) (lf 15637733541)) (node (lf 131956429430984) (lf 1098979473544347704) (lf 131956429430984) (lf 131956429430984)) (lf 16443662547) (lf 117660831973462)) (node (node (lf 103916265447589) (lf 137999850504230) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 9076770943156391444500) (lf 48934106603593) (lf 48934106603593)) (lf 25636552814) (lf 963864888458526764))) (node (node (node (lf 900803497552822404) (lf 105564659630124) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115624304824) (lf 138004548681836) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 9002983993249698086980) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 101715094446217) (lf 7822239241346715402292) (lf 101715094446217) (lf 101715094446217)) (node (lf 119311039013001) (lf 882806691161735224) (lf 119311039013001) (lf 119311039013001)) (lf 132507057823949) (lf 1135001675037114412)) (node (node (lf 11611234443) (lf 123159530963028) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632852) (lf 114359276781590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292) (lf 1080973874818842696)) (node (node (lf 11437512781245968695318) (lf 1130493676355878932) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1008925627771322520) (lf 9076626836764408348708) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3277077) (lf 918833290231250996)))) (node (node (node (node (lf 1204359) (lf 138551351246972) (lf 1204359) (lf 1204359)) (node (lf 3825655861) (lf 1130512369127571492) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 1098992669428711462) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 95667109314694) (lf 8855401020266358947884) (lf 95667109314694) (lf 95667109314694)) (node (lf 97926681115943859833552900) (lf 1130538762373087342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1153049061244076102) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 1368227) (lf 1080987067951743028) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 118761215557720) (lf 114912724082829) (lf 114912724082829)) (lf 132507192058031) (lf 107215270084660)) (node (node (lf 855780147877691534) (lf 1008923977966075980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 114362498007110) (lf 1761367) (lf 1761367)) (lf 7986815065) (lf 138546787237955))) (node (node (node (lf 13221568645) (lf 131951596798030) (lf 13221568645) (lf 13221568645)) (node (lf 1548459) (lf 1130512370469748792) (lf 1548459) (lf 1548459)) (node (lf 141302345474257) (lf 1071971072872398904) (lf 141302345474257) (lf 141302345474257)) (lf 3342661)) (node (node (lf 12147957909) (lf 9297978763947629002798) (lf 12147957909) (lf 12147957909)) (node (lf 98531217821735768159698950) (lf 134149949161588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1099008065410072684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 12886237336)) (node (node (lf 10847144907794593103878) (lf 1080963973643878454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1504262753983479878) (lf 1108015259832991852) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 132507192074449) (lf 109964048269379)) (node (node (lf 8929043885775664726162) (lf 138001058431032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1099005861957632104) (lf 118211661586583) (lf 118211661586583)) (lf 1711436585126035516) (lf 138553499082876))) (node (node (node (lf 13355835527) (lf 1008901985585709100) (lf 13355835527) (lf 13355835527)) (node (lf 12685058221) (lf 1130538759554515012) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 8560181070686570725444) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 118209782145171) (lf 9298077843139431333934) (lf 118209782145171) (lf 118209782145171)) (node (lf 119311039013063) (lf 114360216256548) (lf 119311039013063) (lf 119311039013063)) (node (lf 9224444023324234301610) (lf 9076861061328427384936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810742501865848876)) (node (node (lf 12416491657) (lf 112163071574092) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 140750777057350) (lf 14430150867) (lf 14430150867)) (lf 16309182643) (lf 131954281570416)) (node (node (lf 134702322458773) (lf 138004279689320) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 936857584211116054) (lf 123709622509781) (lf 123709622509781)) (lf 141303419248833) (lf 819750799894036526))) (node (node (node (lf 13624254603) (lf 1080969475228827692) (lf 13624254603) (lf 13624254603)) (node (lf 140750441922744) (lf 17181925584) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 1153049061109858372) (lf 6778560549) (lf 6778560549)) (lf 3342691)) (node (node (lf 828746454143238280) (lf 900825490670551092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7969930299079227113608) (lf 1098979473275912248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057627309) (lf 819750800632234030)) (node (node (lf 15771984011) (lf 1080981571198910550) (lf 15771984011) (lf 15771984011)) (node (lf 119311307530437) (lf 1107975677817045028) (lf 119311307530437) (lf 119311307530437)) (lf 974951) (lf 112163272900684)) (node (node (lf 105015777091751) (lf 1130512368053829652) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221686292554) (lf 1153040262869221412) (lf 190221686292554) (lf 190221686292554)) (lf 3440927) (lf 1135006072345428020)))) (node (node (node (node (lf 1335435) (lf 123158725328968) (lf 1335435) (lf 1335435)) (node (lf 12953526455) (lf 1130538757407031332) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 9076861025044543668262) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 12013707411) (lf 9298239971626505338924) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 140754334695542) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 1153055658313941062) (lf 7986798631) (lf 7986798631)) (lf 3539325)) (node (node (lf 10773348927599370608674) (lf 918839889314283574) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130306155323589) (lf 134154378346612) (lf 130306155323589) (lf 130306155323589)) (lf 131957436268718) (lf 123158390014004)) (node (node (lf 1071961176664227982) (lf 1080981565829988430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 1107994369514717254) (lf 65426781003799) (lf 65426781003799)) (lf 7852597305) (lf 123159530987604))) (node (node (node (lf 11074183301) (lf 1135023664531472468) (lf 11074183301) (lf 11074183301)) (node (lf 2056383) (lf 1130533261190987832) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 8560262128882793775160) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 12147925125) (lf 954868685796442158) (lf 12147925125) (lf 12147925125)) (node (lf 963880284776317062) (lf 882786899952435220) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040712) (lf 140753461969006) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 10201186371)) (node (node (lf 15503581351) (lf 1008923976489680950) (lf 15503581351) (lf 15503581351)) (node (lf 1504262753983479878) (lf 1108019657879502964) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 141303419347153) (lf 112163273834572)) (node (node (lf 64325255864341) (lf 138003205914712) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 140753327210604) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653533) (lf 783720903363379244))) (node (node (node (lf 7305658333200028598407) (lf 1008905284120641580) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16980091053) (lf 1130531063107223622) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 972891881875374148) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 9298113871936450363438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 119310502125705) (lf 1098968478159634468) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 1153052362329145452) (lf 62129722466349) (lf 62129722466349)) (lf 918841537910636588)) (node (node (lf 101166211170440) (lf 1080976073640771660) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134419) (lf 134154378379380) (lf 14430134419) (lf 14430134419)) (lf 8389566517) (lf 138551351017539)) (node (node (lf 9002839869819446395028) (lf 137999850520614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 1107999867609726998) (lf 123709622509721) (lf 123709622509721)) (lf 1157563658807279808) (lf 95667712802862))) (node (node (node (lf 909820592747806859) (lf 7896107278036934131756) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 614467) (lf 1130537661385048152) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 972891882009591878) (lf 15638241445) (lf 15638241445)) (lf 3195245)) (node (node (lf 972878684850651272) (lf 963875885453852724) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8560262142083443753096) (lf 1044942874817134660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298240007368016167084) (lf 918829986596020270)) (node (node (lf 95119232770189) (lf 1135039060378615920) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1107976777328672806) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575) (lf 123158994116684)) (node (node (lf 135802102669479) (lf 1130494776001740822) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 936849888703348774) (lf 2056413) (lf 2056413)) (lf 3195173) (lf 100065759313974))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109964048924744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010591510958326464662) (lf 1130522263792844822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 936857585284857894) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 13758734477) (lf 1008918478260371500) (lf 13758734477) (lf 13758734477)) (node (lf 1728707) (lf 1130537662458789992) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1107999870830952518) (lf 16443547813) (lf 16443547813)) (lf 3424633)) (node (node (lf 14765490324) (lf 8855337974269622157364) (lf 14765490324) (lf 14765490324)) (node (lf 1053954476615417994) (lf 140750642806852) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1957999) (lf 123156979802158)) (node (node (lf 1062952877763674252) (lf 9298113886230101524552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 1098979473678565432) (lf 121510330671253) (lf 121510330671253)) (lf 135805928128694) (lf 1135019264605519939))) (node (node (node (lf 1089541) (lf 963882480644571212) (lf 1089541) (lf 1089541)) (node (lf 12416622745) (lf 138002669289510) (lf 12416622745) (lf 12416622745)) (node (lf 2072797) (lf 8560172056890246201400) (lf 2072797) (lf 2072797)) (lf 3391803)) (node (node (lf 10182981059645083369476) (lf 1008905284254859310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7822338331541218279556) (lf 107761670094916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 1098997070293794904) (lf 15638257831) (lf 15638257831)) (lf 3473791)) (node (node (lf 15369347237) (lf 1080969475899916342) (lf 15369347237) (lf 15369347237)) (node (lf 130305886822541) (lf 1071975467697684568) (lf 130305886822541) (lf 130305886822541)) (lf 7584211053) (lf 100060793167926)) (node (node (lf 925741) (lf 1135030265761988694) (lf 925741) (lf 925741)) (node (lf 119311441748167) (lf 130855843512430) (lf 119311441748167) (lf 119311441748167)) (lf 2072827) (lf 123159665205334))) (node (node (node (lf 4765048839) (lf 138553498730620) (lf 4765048839) (lf 4765048839)) (node (lf 4094074925) (lf 1130512371275055172) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 9076861034940148318264) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 5838921751) (lf 900815588220796974) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964805) (lf 882787999464062998) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 1153049062452035672) (lf 15638241481) (lf 15638241481)) (lf 15033983128)) (node (node (lf 8486322024707295297670) (lf 918844288031883336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329734856) (lf 114359276765206) (lf 123159329734856) (lf 123159329734856)) (lf 1990771) (lf 116561320345684)) (node (node (lf 101716973740197) (lf 138005219180662) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 140753864081524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552814) (lf 918828892184739884))) (node (node (node (lf 110511187370117) (lf 9297978762848117375020) (lf 110511187370117) (lf 110511187370117)) (node (lf 105565935550638) (lf 140754334302278) (lf 105565935550638) (lf 105565935550638)) (node (lf 7852597349) (lf 1107999870696734788) (lf 7852597349) (lf 7852597349)) (lf 3440987)) (node (node (lf 119307280507029) (lf 1135030263077634094) (lf 119307280507029) (lf 119307280507029)) (node (lf 128107668906181) (lf 1062940780652232742) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 1153056760509939822) (lf 132507057873069) (lf 132507057873069)) (lf 123158389948460)) (node (node (lf 127555698196616) (lf 131954281152590) (lf 127555698196616) (lf 127555698196616)) (node (lf 64327135043605) (lf 747680011045355542) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980628) (lf 963880277192015939)) (node (node (lf 65424767508503) (lf 138004682358894) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622395033) (lf 1153052356557783062) (lf 123709622395033) (lf 123709622395033)) (lf 3449251) (lf 1135002773810544686)))) (node (node (node (node (lf 1335429) (lf 117660630319190) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651826838) (lf 1130538756467507222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 972891879862108198) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 95667109314694) (lf 8855392013067104190508) (lf 95667109314694) (lf 95667109314694)) (node (lf 97926681115943860034904130) (lf 1130537662727225452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 8781623065464292442182) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 303139) (lf 9298113875234985246772) (lf 303139) (lf 303139)) (node (lf 1495254456089550922) (lf 1062958372838277190) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 7449960527) (lf 1135002771931029550)) (node (node (lf 96218744414351) (lf 7896161338824648720460) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 1098986070748332100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913385) (lf 117660831105102))) (node (node (node (lf 9463472261) (lf 116558433779790) (lf 9463472261) (lf 9463472261)) (node (lf 172627352502314) (lf 1130538757541249062) (lf 172627352502314) (lf 172627352502314)) (node (lf 141302345490641) (lf 972891881070067768) (lf 141302345490641) (lf 141302345490641)) (lf 3178821)) (node (node (lf 12147925139) (lf 7896026214343152943150) (lf 12147925139) (lf 12147925139)) (node (lf 1630279) (lf 127552879394920) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1108013065641574504) (lf 16577781959) (lf 16577781959)) (lf 95668451606574)) (node (node (lf 1368103) (lf 8855337975369133785142) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 140753058725992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419363565) (lf 123158390030390)) (node (node (lf 12148170899) (lf 137998776729622) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1044953870336065624) (lf 119311441649815) (lf 119311441649815)) (lf 1711436585663037532) (lf 131956429316208))) (node (node (node (lf 13355786375) (lf 7379481350381815316524) (lf 13355786375) (lf 13355786375)) (node (lf 12953559213) (lf 1130533261996294212) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1153056756886061112) (lf 1925351) (lf 1925351)) (lf 3539279)) (node (node (lf 100615582834823) (lf 9298059828740921819182) (lf 100615582834823) (lf 100615582834823)) (node (lf 114912455614661) (lf 747687707224096804) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 9076897081329353392216) (lf 16040960235) (lf 16040960235)) (lf 138548666662979)) (node (node (lf 12416508041) (lf 123158725656648) (lf 12416508041) (lf 12416508041)) (node (lf 1080987069898653896) (lf 114362497990726) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662515) (lf 15033958563)) (node (node (lf 101716973625493) (lf 138001997987910) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 9076861015148939018260) (lf 5973401685) (lf 5973401685)) (lf 141304224686305) (lf 123156846280748))) (node (node (node (lf 1138699) (lf 954868685662224428) (lf 1138699) (lf 1138699)) (node (lf 1153027620231151800) (lf 138004682899566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 9076770969544670511172) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 119307280490633) (lf 1008906384169156660) (lf 119307280490633) (lf 119307280490633)) (node (lf 128107132035209) (lf 891813890416492600) (lf 128107132035209) (lf 128107132035209)) (lf 132507057823917) (lf 1135001672419401772)) (node (node (lf 15772000427) (lf 1080980471687282772) (lf 15772000427) (lf 15772000427)) (node (lf 102762974708232082422267924) (lf 972859992414289942) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1135041811574325428) (lf 1135017065582231619)) (node (node (lf 101717107957927) (lf 1130494775867523092) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 1153029267752779812) (lf 761939) (lf 761939)) (lf 3277079) (lf 98966247686196)))) (node (node (node (node (lf 1335431) (lf 918844285347528776) (lf 1335431) (lf 1335431)) (node (lf 171527639580724) (lf 1130522264732368932) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101305037) (lf 140751448358950) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 1204243) (lf 9298122878036193493036) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 140754334629998) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 9076861042636729712710) (lf 7449927751) (lf 7449927751)) (lf 3441021)) (node (node (lf 1400995) (lf 1135030263480287284) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 127557308579944) (lf 112713566560397) (lf 112713566560397)) (lf 131957436268774) (lf 954862087988478004)) (node (node (lf 1071961176664260774) (lf 1080987069562355788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 972886380693356614) (lf 65426915254343) (lf 65426915254343)) (lf 7986815033) (lf 138551552344142))) (node (node (node (lf 10000375941) (lf 138548666662990) (lf 10000375941) (lf 10000375941)) (node (lf 2056381) (lf 138002669436984) (lf 2056381) (lf 2056381)) (node (lf 141302345441489) (lf 1098992670636671032) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 14295441557) (lf 900825490267897902) (lf 14295441557) (lf 14295441557)) (node (lf 127008023060679) (lf 17181032584) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1108015264664830060) (lf 1908841) (lf 1908841)) (lf 12886147139)) (node (node (lf 10847144912192639614982) (lf 1135007169977630774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 183623744045126) (lf 140753327161452) (lf 183623744045126) (lf 183623744045126)) (lf 141303419363537) (lf 109964250579016)) (node (node (lf 1482805) (lf 138001863737412) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 1108013061212389480) (lf 135804116164759) (lf 135804116164759)) (lf 14020088509751603462204) (lf 1135039058432458864))) (node (node (node (lf 11208417415) (lf 8855220876281263800364) (lf 11208417415) (lf 11208417415)) (node (lf 1548469) (lf 140754334285892) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 9002902928456405270596) (lf 1990891) (lf 1990891)) (lf 3473749)) (node (node (lf 118209782145159) (lf 963865983540903982) (lf 118209782145159) (lf 118209782145159)) (node (lf 128107132035271) (lf 972867688593031204) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9076897090125446414440) (lf 1941613) (lf 1941613)) (lf 819749701120606252)) (node (node (lf 15637880997) (lf 954875284074168396) (lf 15637880997) (lf 15637880997)) (node (lf 16309199059) (lf 118761215590488) (lf 16309199059) (lf 16309199059)) (lf 2007157) (lf 131954281152579)) (node (node (lf 6936804533563976614036) (lf 138004548124780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 7969885235038023893014) (lf 119311441764553) (lf 119311441764553)) (lf 141304157569248) (lf 105564794454062))) (node (node (node (lf 11476787339) (lf 1135012670757371948) (lf 11476787339) (lf 11476787339)) (node (lf 140750441906360) (lf 1130531064315183192) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 9076861041537218084932) (lf 15906709733) (lf 15906709733)) (lf 3178857)) (node (node (lf 972861642219094152) (lf 918839889180065844) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8560226109437932765320) (lf 891820487486259268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127590573) (lf 819750794189783086)) (node (node (lf 1417261) (lf 1135024766727454806) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 140748495372324) (lf 134704738771155) (lf 134704738771155)) (lf 974935) (lf 954875276826345539)) (node (node (lf 105015777091735) (lf 1130531059751780372) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 9076861023945032040484) (lf 1827037) (lf 1827037)) (lf 3490079) (lf 105565331324982)))) (node (node (node (node (lf 1597579) (lf 1080973871933161544) (lf 1597579) (lf 1597579)) (node (lf 106115288719513) (lf 140754334023716) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 9076897053841562697766) (lf 16980353237) (lf 16980353237)) (lf 3506487)) (node (node (lf 14161191059) (lf 6715425586424339398702) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853765) (lf 129751768432748) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 1153056757825585222) (lf 6912794663) (lf 6912794663)) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 105565330718774) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 135253889974390) (lf 114912724033677) (lf 114912724033677)) (lf 131957436235950) (lf 1080962877555081268)) (node (node (lf 8781505959233624260750) (lf 1080987070099226708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 140750777073734) (lf 65426780905495) (lf 65426780905495)) (lf 7852466233) (lf 1080980466318344259))) (node (node (node (lf 13221666949) (lf 123159664853078) (lf 13221666949) (lf 13221666949)) (node (lf 1466539) (lf 1130534360702631992) (lf 1466539) (lf 1466539)) (node (lf 1153045214564909264) (lf 9002983986652628320312) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375437)) (node (node (lf 14295408773) (lf 963875885051199534) (lf 14295408773) (lf 14295408773)) (node (lf 1035937878814244998) (lf 891794099207192596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 140753864622196) (lf 132506789404873) (lf 132506789404873)) (lf 116558433779779)) (node (node (lf 12282290311) (lf 8855401025763917086774) (lf 12282290311) (lf 12282290311)) (node (lf 123709085556937) (lf 140753864032372) (lf 123709085556937) (lf 123709085556937)) (lf 141303419314385) (lf 12885540931)) (node (node (lf 64324987297813) (lf 138004279656552) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1099009160492515438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224653501) (lf 810742501127651372))) (node (node (node (lf 10268778631) (lf 8855247897879028072492) (lf 10268778631) (lf 10268778631)) (node (lf 2072765) (lf 1130533262130511942) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 1044949475913433156) (lf 1990819) (lf 1990819)) (lf 3473751)) (node (node (lf 963870386017198214) (lf 1008923975952810030) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 128106595147913) (lf 140748495323172) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 9076897092324469669996) (lf 68726792233005) (lf 68726792233005)) (lf 954857689941966892)) (node (node (lf 127555698213028) (lf 1135019269169315916) (lf 127555698213028) (lf 127555698213028)) (node (lf 8929188018558074372242) (lf 1108015260101427308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852433461) (lf 138551552901244)) (node (node (lf 9002857885867424645268) (lf 138001058480184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 140751448227862) (lf 119311441666201) (lf 119311441666201)) (lf 141303352131776) (lf 954858788715397166))) (node (node (node (lf 11610988683) (lf 1008916279237083180) (lf 11610988683) (lf 11610988683)) (node (lf 680003) (lf 1130538760896692312) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1044949476047650886) (lf 16443613413) (lf 16443613413)) (lf 3244397)) (node (node (lf 12684796045) (lf 123158188687412) (lf 12684796045) (lf 12684796045)) (node (lf 1663051) (lf 1062957273326649412) (lf 1663051) (lf 1663051)) (lf 8855504637150434525356) (lf 95662746656814)) (node (node (lf 130303739125901) (lf 1008918480139419720) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771141) (lf 140748629590054) (lf 134704738771141) (lf 134704738771141)) (lf 135805995245751) (lf 1080976071694614604)) (node (node (lf 135802102669463) (lf 1130504671606538262) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 7969822193439333613606) (lf 1827027) (lf 1827027)) (lf 3227941) (lf 963870386016665654))))) (node (node (node (node (node (lf 1106053) (lf 112163072180300) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925158) (lf 1130531059885998102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 7969885243834116915238) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 918828891447050372) (lf 123156845674540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1613893) (lf 1130538761970434152) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 140751448621126) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 14765490316) (lf 7896161325630509187124) (lf 14765490316) (lf 14765490316)) (node (lf 1679437) (lf 114362497957958) (lf 1679437) (lf 1679437)) (lf 7584211051) (lf 1080959579020197934)) (node (node (lf 1062952877763625100) (lf 1080987069293920328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470204565) (lf 1107986672933322808) (lf 134704470204565) (lf 134704470204565)) (lf 1112522164304265398) (lf 1135019269370642508))) (node (node (node (lf 2483200005) (lf 123158993764428) (lf 2483200005) (lf 2483200005)) (node (lf 12953526425) (lf 1130522264866586662) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 936857586492817464) (lf 15101321431) (lf 15101321431)) (lf 3522875)) (node (node (lf 10268876947) (lf 9297969756748374245422) (lf 10268876947) (lf 10268876947)) (node (lf 8412634141899923931268) (lf 108861181722694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1108004269548552280) (lf 16577847527) (lf 16577847527)) (lf 3506559)) (node (node (lf 12148056197) (lf 1135012671428460598) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132676) (lf 1098997065461956696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211049) (lf 963877534855512118)) (node (node (lf 167133283991596) (lf 9298239994716249522262) (lf 167133283991596) (lf 167133283991596)) (node (lf 135804250415315) (lf 134154378395764) (lf 135804250415315) (lf 135804250415315)) (lf 2056435) (lf 1135024762163740739))) (node (node (node (lf 9597689991) (lf 1135039057694261360) (lf 9597689991) (lf 9597689991)) (node (lf 8389107765) (lf 138002669535300) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 9003083065844430651448) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 10256777044238822162438) (lf 7822320302841473335342) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 114359276732438) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 9076861052532334362712) (lf 16175145161) (lf 16175145161)) (lf 131951596798019)) (node (node (lf 12416508069) (lf 109964048318536) (lf 12416508069) (lf 12416508069)) (node (lf 131955422757064) (lf 140747555831830) (lf 131955422757064) (lf 131955422757064)) (lf 7986913395) (lf 117660630409302)) (node (node (lf 101716973740181) (lf 17181925512) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 140753998299254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3129462) (lf 94568201175084))) (node (node (node (lf 13490004101) (lf 900825490133680172) (lf 13490004101) (lf 13490004101)) (node (lf 141300197744825) (lf 138003206504536) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 140751448604740) (lf 7047258181) (lf 7047258181)) (lf 3473755)) (node (node (lf 101715094462601) (lf 9298239972726016966702) (lf 101715094462601) (lf 101715094462601)) (node (lf 119310502109321) (lf 1098969577671262246) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 1153056760912593012) (lf 139104127639725) (lf 139104127639725)) (lf 1080958479508570156)) (node (node (lf 3154485291) (lf 138551351017550) (lf 3154485291) (lf 3154485291)) (node (lf 102762974726248130400632900) (lf 828744804338171926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513980596) (lf 123158724673603)) (node (node (lf 65424633159703) (lf 138005219229814) (lf 65424633159703) (lf 65424633159703)) (node (lf 977398781112287384) (lf 1153056754604359702) (lf 977398781112287384) (lf 977398781112287384)) (lf 3482023) (lf 105565197107252)))) (node (node (node (node (lf 1597573) (lf 15033958552) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 140754333909014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1062963872409681958) (lf 8389369941) (lf 8389369941)) (lf 3178801)) (node (node (lf 11678113930) (lf 9298113870836938735660) (lf 11678113930) (lf 11678113930)) (node (lf 97926681079912863791333380) (lf 140754334613612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1153040265150922822) (lf 7986815079) (lf 7986815079)) (lf 3375485)) (node (node (lf 319523) (lf 1008923976355463220) (lf 319523) (lf 319523)) (node (lf 1495254456089550916) (lf 1098987169857306694) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 7449731119) (lf 105565197197364)) (node (node (lf 105015105872015) (lf 8855392030659290234956) (lf 105015105872015) (lf 105015105872015)) (node (lf 9002984002601856041108) (lf 1107993270003089476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913369) (lf 131948912164931))) (node (node (node (lf 10000343173) (lf 117657945423950) (lf 10000343173) (lf 10000343173)) (node (lf 1564861) (lf 140754334040102) (lf 1564861) (lf 1564861)) (node (lf 123709890961617) (lf 1044949475108126776) (lf 123709890961617) (lf 123709890961617)) (lf 3195205)) (node (node (lf 14295408787) (lf 1008906383766503470) (lf 14295408787) (lf 14295408787)) (node (lf 47834058006599) (lf 129751902650476) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 140753059315816) (lf 16577781927) (lf 16577781927)) (lf 98966986489908)) (node (node (lf 10846928735012479320070) (lf 8855355989767643299894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 1071986462813962348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107217) (lf 1080963977066709046)) (node (node (lf 12282388627) (lf 137999716253732) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1098997065864609880) (lf 135804250415255) (lf 135804250415255)) (lf 1711436585663037500) (lf 138553498820732))) (node (node (node (lf 10134610055) (lf 7822203208151649861676) (lf 10134610055) (lf 10134610055)) (node (lf 1581245) (lf 1130534361507938372) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 936857587298123844) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 118207768879239) (lf 7822338317239982850094) (lf 118207768879239) (lf 118207768879239)) (node (lf 128106595147973) (lf 882795696045457444) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1153055659521900632) (lf 15906726091) (lf 15906726091)) (lf 783720904101576748)) (node (node (lf 15637880999) (lf 1080973874617516104) (lf 15637880999) (lf 15637880999)) (node (lf 5839167571) (lf 972886380559138886) (lf 5839167571) (lf 5839167571)) (lf 16577880275) (lf 15033958467)) (node (node (lf 134702591025317) (lf 16846028940) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 9076897043945958047764) (lf 5973401673) (lf 5973401673)) (lf 141304224686273) (lf 1080958478770372652))) (node (node (node (lf 9597722763) (lf 963875884916981804) (lf 9597722763) (lf 9597722763)) (node (lf 1153027620231151800) (lf 138005085552756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1153040265016705092) (lf 7852564549) (lf 7852564549)) (lf 3162467)) (node (node (lf 119309428007061) (lf 8855256909476329340980) (lf 119309428007061) (lf 119309428007061)) (node (lf 128107668906121) (lf 114361558433848) (lf 128107668906121) (lf 128107668906121)) (lf 139104396091597) (lf 1135014320024813612)) (node (node (lf 11745452171) (lf 1135023667215827028) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726246480931749908) (lf 1107967981235650582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023543) (lf 1135017070347386952)) (node (node (lf 101717107957911) (lf 1130504671472320532) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 7969885242734605287460) (lf 761931) (lf 761931)) (lf 3359007) (lf 123157383151668)))) (node (node (node (node (lf 1597575) (lf 109961363963976) (lf 1597575) (lf 1597575)) (node (lf 12416639157) (lf 1130531060825522212) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 9076770953051996094502) (lf 16980386013) (lf 16980386013)) (lf 3391797)) (node (node (lf 1543675923) (lf 1080987067414872108) (lf 1543675923) (lf 1543675923)) (node (lf 125907840344261) (lf 1130538762775740532) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 1153051260267364422) (lf 7449927719) (lf 7449927719)) (lf 3473789)) (node (node (lf 1466531) (lf 9298239976024551850036) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 129756331835500) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796782) (lf 123157383241780)) (node (node (lf 1071952929991475342) (lf 1135023662652096590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 1044943974731415622) (lf 48934106488855) (lf 48934106488855)) (lf 7986683961) (lf 963886874261880899))) (node (node (node (lf 11074117765) (lf 123159530635348) (lf 11074117765) (lf 11074117765)) (node (lf 1564851) (lf 1130522266074546232) (lf 1564851) (lf 1564851)) (node (lf 1013431976714764496) (lf 1107999869891428408) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211591)) (node (node (lf 117108257235077) (lf 918839888777412654) (lf 117108257235077) (lf 117108257235077)) (node (lf 118210990497927) (lf 738671711876317204) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274569) (lf 140753327751276) (lf 7047274569) (lf 7047274569)) (lf 13087801496)) (node (node (lf 12282355879) (lf 8855392018564662329398) (lf 12282355879) (lf 12282355879)) (node (lf 183625824460874) (lf 1099009160089862254) (lf 183625824460874) (lf 183625824460874)) (lf 141303419347177) (lf 112163072270412)) (node (node (lf 31339638464533) (lf 138001997955142) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 140753058775144) (lf 135804653068487) (lf 135804653068487)) (lf 141304224719085) (lf 1135039055815114819))) (node (node (node (lf 13355901063) (lf 864790096044785708) (lf 13355901063) (lf 13355901063)) (node (lf 16980091061) (lf 138002669551686) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 9076689904751377694788) (lf 1925315) (lf 1925315)) (lf 3359063)) (node (node (lf 963853893275631750) (lf 1008922876441165870) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 114912455614601) (lf 1062939681140604964) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 1153055660595642472) (lf 68727060930637) (lf 68727060930637)) (lf 105564660326444)) (node (node (lf 15637717129) (lf 963882483328925772) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 127557308612712) (lf 14295916691) (lf 14295916691)) (lf 7852679253) (lf 131954483134576)) (node (node (lf 9002857885867424759972) (lf 17181925516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 1153030366324899862) (lf 119311441764505) (lf 119311441764505)) (lf 141304157569216) (lf 900815593186852910))) (node (node (node (lf 13624270987) (lf 900814488709169196) (lf 13624270987) (lf 13624270987)) (node (lf 565315) (lf 1130533263338471512) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1153051260133146692) (lf 16443580645) (lf 16443580645)) (lf 3211625)) (node (node (lf 972878684850667668) (lf 105565196501044) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8560262138234951729288) (lf 114362363740228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127393965) (lf 878301994572759086)) (node (node (lf 3020251173) (lf 131956429291632) (lf 3020251173) (lf 3020251173)) (node (lf 134704470319301) (lf 828753600431194150) (lf 134704470319301) (lf 134704470319301)) (lf 974903) (lf 963882476215304259)) (node (node (lf 135802505339063) (lf 1130537656821645332) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 1153055656032239652) (lf 1810643) (lf 1810643)) (lf 3522847) (lf 900819991233364022)))) (node (node (node (node (lf 1335443) (lf 1135017067461705800) (lf 1335443) (lf 1335443)) (node (lf 12416639129) (lf 1130504672680280102) (lf 12416639129) (lf 12416639129)) (node (lf 1810645) (lf 1153055656166457382) (lf 1810645) (lf 1810645)) (lf 3522871)) (node (node (lf 14161207443) (lf 864790096179003438) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 90169484050468) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 1044953874765250648) (lf 16040927463) (lf 16040927463)) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 954868686333313078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323533) (lf 17181573256) (lf 130306155323533) (lf 130306155323533)) (lf 131407344877742) (lf 1135006073083625524)) (node (node (lf 385069) (lf 1135030265627770964) (lf 385069) (lf 385069)) (node (lf 12618104419557713788998) (lf 118761215606872) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7047159865) (lf 1135023665269669972))) (node (node (node (lf 13221798021) (lf 1080981568514555990) (lf 13221798021) (lf 13221798021)) (node (lf 2056371) (lf 1130537659237564472) (lf 2056371) (lf 2056371)) (node (lf 1153045214430691536) (lf 9076770962947600744504) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391821)) (node (node (lf 14295670933) (lf 123158188638254) (lf 14295670933) (lf 14295670933)) (node (lf 8486466154191170060422) (lf 114359142514708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 140753998839926) (lf 16175145191) (lf 16175145191)) (lf 117657945423939)) (node (node (lf 100617059360903) (lf 1080987068085960758) (lf 100617059360903) (lf 100617059360903)) (node (lf 132505178579145) (lf 140753998250102) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011731837160) (lf 13087801422)) (node (node (lf 93091568025198314593337380) (lf 138004548092012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 1108016359747272814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124) (lf 819749700382408748))) (node (node (node (lf 110511187370119) (lf 7379517379178834346028) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953575607) (lf 1130534361642156102) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1062963874422947908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135)) (node (node (lf 963870385950048390) (lf 8855401021365870575662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119311039013061) (lf 882796795557085222) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 1153055660864077932) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 954857684640227372)) (node (node (lf 127554490237064) (lf 116561118134350) (lf 127554490237064) (lf 127554490237064)) (node (lf 1744981) (lf 1108019658147938420) (lf 1744981) (lf 1744981)) (lf 68727329169461) (lf 918844280247222339)) (node (node (lf 1499191) (lf 138001863786564) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1153040261929697302) (lf 123709622493385) (lf 123709622493385)) (lf 3187075) (lf 963865987970154542))) (node (node (node (lf 13758472331) (lf 8855337969871575646252) (lf 13758472331) (lf 13758472331)) (node (lf 1614019) (lf 140754334449752) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1062963874557165638) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 14832279693) (lf 1080969475765698612) (lf 14832279693) (lf 14832279693)) (node (lf 5302231115) (lf 1071964472581406788) (lf 5302231115) (lf 5302231115)) (lf 9298240007368015970476) (lf 107214061289518)) (node (node (lf 130303739076749) (lf 1080973869248528456) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 114361558483000) (lf 119311307415701) (lf 119311307415701)) (lf 135805189939383) (lf 1080976068271767619)) (node (node (lf 135801968418983) (lf 1130511268676403222) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 9076626837863919976486) (lf 1827019) (lf 1827019)) (lf 3260709) (lf 123157517369398))))))
set_option maxRecDepth 524288 in
private def p22601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6522ddc5bb0aca36d62a48d7c9ab309846ac4db38a4e2e826aec25900ce018417182e71aba36c41fa810719de36b46d482e91b5d36c620c84369abb01a440741c984fe018403381c908b2111467782590556107c083810500fa357221fc27f0826105415541c985c60b9c0e4843d00d236c421f880e9b630b8c173843d00d2203c17182e705d20184033824d04e609c40a9826103060604192807d1b6110fe119823904e110f621f83f5087936c66d68db08d531aa4313c22d0c56189a30dc6870c3536c60468dae9b5b09fc24182ab083e0e1c0824dab8ace36ba6bdc56b1b5d16f620f81048393072403080670b7a33bc12c8105020e01f46d5818304fe121c6bd80af055536ae12c810519de09fc6d58169015e0aac221851e8b7b07242de42038b06160410183be9b2b07f41df45bd80ce09fc20f8cef0556121c24182e705d20b8c03082590306361c6d745bb844215b20e4c52d08fe0b9c17482e304fe01840338069039233bc15584f90b7616f46d6814d02a614542298d950ba210dc1fe8091071a05a40c08da90326098c05f82289b5f2e845cf8599174d36a6037808a9b2b16f42dd852d1b5236542d28181048601f4082809b004536b66a08d7c9b5704540b580229b53099c2ee4da7893e14526d2c1e30269368e130826a9b43005422f4c3f9b42166c2cc8c3e9b4331242cf8ccc9b3f12a428a4d9d84f201141584d9b808a2c3a6ccc1ab048530ee2c8858f18751a0e08984ab08bd184e34186129b2f12ec099851b0ce9183e345860e8d3b1a7434f864e9b2b05a40484d9382d2064a6c8ca3f036e27da6c7c6950ca71a1c3294d8984fe0b9c01982a88d0b117c2d3854f0811072623e852d0b6e13e40e483251b1213ea090c10d1a8a04822f2c5e50d090a3e13b828e9b1b1a2c31a4d8b821a0472680c04900d514660c9851886eb091c2d74317893e13220e4cd8b0a5a11f42db84fb09f216dc29685d5086210ac2eb824d08fa0c5c1948407012234d46808d2902d2072218bc47d062e152c2b2856706ea102411d8cf49b1714b423e85b709f613e42eb85d5049a10546c4843702fa10040488d351a0234a40e4c5670392090a6c4c5d7049a024469a8d011a5205a42b381cf0301361e0b480750111158e20d8295065115862b1856108bd0c3e12484dd0b650c2e18583ef061d361632d85f2884310842e042758b4a16fc2e0854908fa117a139c275045e09ca6c1c03d0549360600c801301152efe0398313010d0b0602b8281077612b4160448f891a123c5df438388d204721bbc377070610225ffc1b104852ff65fe859317fd305e2cf8595182d35fe01e80c09afb35f46168c2f0b2630da6becd7d193e165c6564d7d8b3e16546534bb59afa2ed45d8859f170d35f66be8bad0b2a2e026bec5970b262e0a310c67f0c410aee14082ba9af709fc088803f004535e61a98408864311fc19082aa9aef05a40c046318cd618c2169c68d0bf50aee1d682d3057535d616a8d73894635a26b8c09b0485180e04c803b03a603022f1c5e30c0535be03b808a9adb0a0415d4d6985020af2681c2811ad1192e681864a9ad7133428a4d6989620af26b3c1130289359619e84369ac710646764d6184b233a26afc0bd1abb02bc01140b7815602dc0114d5b88aa159a6acc169033133a620f8ce89aaf106c1c54d5585020b026a9c113096205126a8c24f04e1353e12882708c8b1a7c32245eb8cfe17aa33ec6830cf935362a485649a9716942e0462f8d1a18ba2f3c5e70c95195e32b869f0d1d197e336865e8cb7179432d4d498846351e12781069a8b18c4335860099df108c6774d31884a34c26a1c62f0d1a19da698c25d020d34162ad82470b6117a62f48341067a105468285d11a6134fe127826a9a7b133427d4d31849e09ac1088d3f19ea086c0d28cef020a34c442c8d3d10bd18562bb81a90c2934fe127826b042233d410d8d3e8a97169c2a584089a83129c28a4d3f9316241449681051a7b156c12385770352028c30ac5c703821a7434f86149a7705a40ca4d398942132269bc4430b0534d622784550a2934ce22184450a2934c60d288809a5f129c2c14d2d8b8e34ae67c868e9a5309341354d27844e09aa679c22319e534161a0833d082a3412692c20f047a0672691c083020d348608a81170485347e0b481849a3b1814345862c8c2f1a4c30b4d1b85060a142044d19879a0d3c1b54d1782d2094c1214d1584aa344e05981049a23041c08182550181343e0d481ea9a1b087c07c4d0789060aa228ec5f90a371a2c30240918a36113428e408f811e004404845e986820cf420a85e91a0b253c677866f834a219a2e2c5090aee17122efc5df0cde1102681c6810d4917a620a85d104c208bc2f48d030492341c4c54d0399de340c12388808bd317a44658cef033e21fa2f4cd071a0a17a434e8d09118a342e28585c89a1314242e44d0783462332682cd0503462312682c5090d1e172411786a519ee179c26c864b066e0fbc2d8855b1a0733bc08287c301662162680c2610bad33fe1a9838c8d231a4c3484cfd808e022a2f7c69f0bdd33ee35385f58cda17d267cc69f0d3933de34e86a50bd2179c347864b0b660fbc19b4cf5844233ce125826a99e3094c0c14cef810a33b612c810699d71154222825d084a041467485c3016615aa674c0b50209) (ReplayFast.packedGroup 6 0xaee02b82ba860b0a0c182412b822204aa152c27f05490aae13f82aa89a716a426945bf8b4a16fa15fc281057d06ce08b81b286bb0a141ae45c38b4a170a153c27f054d0a8e13f82a29b9312b46e44d5380b2354a705c31d054d37ae11e8239040d37162908514986b02646e2467f8082043c6f5867f186936d60148db49c130b6c703c04d1c0b12a46b44e03809a340a106c2db05020eac1064629899a13e2191c47f06451836314860c9c03077c1c980da9bff07b41214dfd894e16026cbc10f0316149c6cb4dfb801202326fcc403078d140e2118502968b12b45a246518d2619426dac27708ce36d26fbc2791bed0e1604e840884d30e14134429184ee0a4209ac10f026937de1cb82b09b77043c6dd4df586fe03bc1f34df380a635526f8c467091a149c25d4dd5890637526f7c4cf081137b629484ba9bd7025c06343b1876e0ec26f4c60d088218a433942d980ae0b626e4c28100ae0eec15f4c2f808230ba346c4a3057b0a0402682bc8cf71a3433d4c2d83ce0e746168dca95a711e45694b71806601aa569c37f1b91188e34f862304590b3e25182ce87230e44569804716e1379e0f08dca9bcb03b46f1c02f00d52d262a4858287232dc46d48b48871f0e3c1fb83908933011424c42a984fe0aa26f0c41f0205183e12781008c0b183c3024ddf8466064a6eec25f040a08c4135432384fe00e419144998932370c6d2c10f1b4932ae26584de85b3128c14082d91955376e0c4808c9bb309e40f38dab1b96370e6e1863886470c94153431586460c5420442cf88f20b3a1d8c3b10811375e2a68242840316dc2eb41ff83fe08041214dd5870e07442b54da5893636926e9c4cd09f90b3e16784c89ba314ac6b54dc984fe37226dccdb909f1373e1dc84089b9b15242c04dc9807a37226e5c10f093a04d26e4c2e50551126613c8499072a0ac26e3c3811b8b07440604dc38cd6182a6e0c3ff064d36fe253858b1b7b115428f4dbb831604ca6dcc4550ac90f1613b846f06c20a421e1c3c307fa0f126dbc0591a0536d61b182909b13120c1be8d889a0f09fc6834daf83ce35726d5c499073a0ac2106c4ad009a0afa105c20b046e08326c3c02d1b6535760878c3499570eb415f4ca5800e035a61ac493008204d215cc281057130be087809703c204d4616c0c70cff18242f6c67f0bd9077602982bc83b7077411881da9707104c5c0c427086d2d6605a8b57883e0e325a2c3ab0571170619e856c8b730b8423c84c881bb2404124885681b3037400980d88adb104c1ef84368ad315b422385688a07006403f8d1089ff140c22284fe887f156c2ae896e80eb175c21e406780ea01a4033824f101d0de6243812a852f0284011426986f2102208ec5490acd019e03a82e705d20b8c21e80670ba209a4125811c83ef15240c3c4830acd019e03a82e705d20b8c033825d04aa0476190811d1b6a159a08ec4830641019e03a818705ce0ba4171806100ce01a40a6811d16821064081808b003234441c385c0823b08cc1178da903260474408825d04aa36bc24185670ada113c22a82950a02147c2a0411d8a4236bc21e85b90bad01d617382e905c601840338069023a2d140a6807503ee148414b8483087e041c6d481051b5a0e1c0e883250ad634d46bd42978a4210f46d78da9020e105c2eb41f7887a09fc0fb8295052e10540838da90d662044082807f0b9a008c056856d1b5d07de20c81071b5a35720f8c1f703e2090a03acb45043608846d8843d0ba6174413383f5080234845ab8b590116006403a8243032a34d40d94b59833634cc69a8daa96af10f42e8808f020a36bc24183870ad92d165a2826b04be106421b84270b0a35f25a2c419020e36a45a288111b0e0c946d6832096ab098c1024b4588320414083843d04fe173419084831b5a0e1c2b6807f0aca02b422e80228bf716242fd468b8132035a31ac443088a145a2fdcb81170616645c245898b12167c2cd8bae8b132eb42ce8bb286430c846558c9f0b3a30ba190c321194a166c61643218b3e166461a411d85ce0b4417482e304fe019c03482c30b120404083841f08460c841558461090e2d5c5a48b55169a2d64248810d04f214a40bc84bb0cee19d4346868b0bf618d408e811b000206d415880c1072e02645a24b5b813203022e0cb5716aa16645ad4589830e0b9c17482e300c2019c03485c10b11361e5d18529174135ee5d28525174517064078261174e361c2e0801b02221174089844b010e057414a82211af5361e1918d86974f01bc04445c1820a08ec13f8ba7010e008c14a8297064a02b46d7856d0ad617042a482671af92e9e03f8d868b13061c17382e905c6018403380690b120c945d34db380de021a2c4c58904e2203a6c3cdad1b5d16262c4880e8b7716942ec45898b1216ec5d3c0871b5a01bc6d745bb99ea0a5414b8323020a030404d82430b4a361a2c4ccf504fe04540388023010e072414b83230b12360442185cf0b761fbc41b855d174d16260e4824119ea14842c485d50b8634d42b545899b0236ca2c2c585089e16226c3c5bb1abb36a46d745bd834a1f320e4c0af0b79061e6ae824d03920b9c17482e300ce33bc6d6818700fa361c6d7418799de09fc0808107070a0c841558487030d361e0308d871b6e02220a2c113095e05126d9cdb3174936de1308d29029a)) (q (ReplayFast.packedGroup 6 0x394272ec6250d4d0d9e32983669cb725fc28788ca9cb309841384e578146395620c8e189ca715ec2e34e518aee171a727c3fd0711392e2138e4a9c9b089c1394e4b87a610e2724c5771a5a341234cc4ad0579190e32186989aa3097c6a84e45870215a2721c10b0b8e030c2b782089c8304dc0c94e3f8bce0cd271ec4191a8d38ee20c81069c6f015c6b64e3184be08741374e1f81c21a2a6f3c2dd1bcd03fe07f84089c1312740994e078cc20dbe327836e9c0b026c0d94dfb80a238c26e7c191011936ee0298e0488df0d942374d438726077c70f4d078a420242681c48705be1a02680c4550ad532d62438cb499c314cc2dc4cdd80720a921dcc3b91aa93366243803f0555334e22a84450ad532d601f82a887530ea41d2840896670dfc6c14095812a2cca64ac47905c21a0263ac03d1a0d1a0601c8680988b0c34320866296bb125c6dd45eb837217aa2ffc0571ae50aee25182ba8bd711c408f40a58bd6029215dc2d503b902562ff8b5d005a025415d8c4501e201ac04a82eb1969306e6fd806a979b03a468042ef84be33d215dccb5057638dc5e6809505760bbc1a54bcd9c76025215dc09519a6166c66e8d8918ea0aec64a82c717990aee15d8c1b0096025465a82eb1a052f3615d8c1b0096334c6708095196a10d42cd8cdd1b1231d4703809505d6373c6f2834506962f34183852100522ee61478d4309750aee15d85ff808e2ee215dccd319c2025465a843505d6166c66e8d8918ea373c6f28bcd057632541638045182e336429a834a8577025465a82eb1c0e0aec2ff8dec9c0f02547038cd3091a124466c8e09192938de29e8ce09c0f025417781511836127424b8c951c0e3362719c029036e047a700c04103c204d26edc3ad1bd9373e04a846708ca31d46c48cdc998f194c1f94c3587ea0f025fac0cb014118ee1308cf48c6f0b4c33b84ba86c7104c1c5833187fa10da04acdcf198e025431d8c951bb60cc4669804906c60b0c162806b196a31d4070847905521a046f04363998e025431d8c951bb60cc46698bf506c611842398c7505d238da1b1c33119a62fd461a8e3d0c6e31d404c802b179a0d8c31985e3023e06dc7224c358662334c5fa81b5186a03840738bcd03b6009c23b811f0bf2180428d863119c20d8c63a82e902a2385460d8cd91aeb011424e8dba86c70d8c1484c35809201ac1768cb48c6f01246ba86070c6e38f463a802b1c6618cc2f1811f186a054460d8045093a372c70082b0986b03840738c349c7b0ba423c8e379c8632d26bac0490c5e0b4c7198c7505d235d4035811f01c2009c5e64e3380560a441af8363179a03840604d7580920ba4035815901c230d662281b717990cc65fa8dcf0662039c1648491009201ac0a68c1b008a166466e8c3518ea0b8c65a4c359aea0d7c1b18c35179935d601584691aea0a44316862f0a3619dc09981a10975376e7248cc68c7718ec6e7c02d16b935d61658e468c7702546638e370c752f8e1d98dce8c77012403580e7188a38f40248d72812b2ee45ae8be3198e025431d8c1b029a054471f463b858618ec71b8c948c7701040378047072e1274158863b0c1a38ca04accc717c62d747248bf5008e00b40358095188a05340ac82271836334c02084691aea32541e182c9072e252a6bacd75182e39026bacd7518ea32d4340844303b90256023802d00de2f8c2cf859d19a63374670815108ee306c02081e11bb618242f68095099214f465a409588a2114c2518023192a0254063c397018d385624f8e149bb7376c0974e4982a6055c71f4e4788e6362c6a282909aeb0b2c1628cb51aea334a722c1591889390e3408b5c9c83381466c4e3f8662334a6bacd75192917fe1c98c2f17c517ae2f585fe9c7b167c6694e3b886a338271cc0b304aa108c0824e3785ae32d2198c59f18890cae19583f9066138d628d8e339bb604ca718c1910956359a6fbc0431bed38be10e826a9c5b06ac0ea4387870e0aaa715c389018138a62118e189c4f12a46aa4e2588260e2a711c1e507321ff2710c415064d11be23782909c3f04d46e182b09c3b08bc1074e1b87fe10ea70cc24f0209385e1b18dc69c2b14c42644e1389423732708c4230205383e1c58403065138361ff84369c17040c21182a49a0f0e1c6834ded809a35b26f3c04d18753766180807a9a4b098c6924dc79b6a119c01486770c5e0a426dac467097536ae1308d3e862f34cc18b4d979a6a37f2691c5d304e533ae20c8102857f12c415f4c3b89460afa101c4af040530b60238d68982f124c6cb4bfd88c637b234fc04518591a4e60b8bfc8d0f16a4675468184fe382a339c0ef1b8d19c60228dd88cdb09e46d5466b808a379a334c58d18750e0e08683828ccf108c691411b821a046a08fc10d023d0a3613b828c852709dc149412f821e04ba158c279056104ce08781328263043c09842b384f20aca315c2cb1b69187e315861e8bef18ac2fb46258cda1892321c66d0c85001633580048c7319ac31c46418d02190230cc6870c31178634985e0845b1a4c116463f8d2618fa330c69f0cc1110633984408ccb19c422043f38cca0fca331c66707e5198633083f28c4b19a41f945e18cc60fca116c625045900162f0800497070f4c5c14dcb808a372a0eec28103b90de60888378884316942104d8384fe360a694c2611a51) (q (ReplayFast.packedGroup 6 0x15d44a583db1a2521ee2d785b509b225141a0894e8d3b106443e894b0aea171c35086a70d2217d47358949016a0f8407b80c30215152e4c2841904ba34c44958ce9014602c42a5887d129625241a7857511e615744a3887b0b9a1a742e3894f07de1a942848e7e90f7251c6a585bf08fa15ac2a4887b09de253c69a850919c921ee6d98ba88a972614479825d19d225242ae84191256028c698887b120a34c420c892b0162097443d8bbf0a9617341a34e99826e082a2a5c5a50832102449580a704ba33a421c85bf07b6152c1ae4e97804611641824e8d816a0e2a6f5c1371bd60652701c0cf01f135f623d812a9a2703441e180f91c06082a3f4c5750fd10dd61ba898588323452337c0b312550dd613784cf0cde0dd2496c575069e0bfc2068e5d0b8d24ae12e81048c4709743118d308cdf23cc20b821104ba041467480ef12921574337887d087a252c2e68947079a15d44a78e631a1119be20b855d04ba04140518d3110f624ac337894e9257105c2e68439120b35f4213894a90f717a4311c31f08410dd610f826f099e21ec43388f3123206a44a7895109b20924108855b06ea1a3c34a86230c3206fa43fc5d7087121ee108841910f60d0443e88f31232252c0f5c1a903d521f621383db086d21ee43388f312a224644a282490ab6394469585b49033156c2ae89848f87105c746426f8f86133c1378227103221fc691887c9033206443d824f1102067c464487b844e348c6898904903324ac72685d30ba209140da824f19d2220439a881910f624b2693c0a701430d6c050492b849e09144408735119224ac43dc1671cc109be267826f10f522061308d2690f7069443e487984a21744718426f899e1f0c0d2826e90ef09446a5485f84a217441384859844e34fa426c419087109be1278ce90832041443c80b310b221dc718826f10be0984426850b1036231c43d481b8af6206a43bc5d1110239cc3478cf91a1221da137c22704dd344e1258d129d2b089c6d54e93849e1cd2329c6530d2933de2848cf71a113a4605981009d1f09846794d018ba216fc6a587d788fa340427e47c3899e1f0c3eb4e8d8ba2352a744c4110b6539862bb81a90d52171a3e1c1a50f8520762d18e610b8d206e06285cb19f6042a3ebc4cf1036093c3e1881d0ba639640cf87d69d0f097c69f4e4b8826392a73ec137032938be2e782729313121424085c28b6b137420885b4930709746a5430f88220c3a115c25d19d106fe1158177037d0c3617f830c8fd30d3c1e683a08ccb109c21d46538ca60daa276c13f16a90016002866489cb13b4272845e8e6b097c7174731843609aa2f9c1a9042617ca267c4cf130620144a68d61129233bc12c87350e62106472d8105014602cc479898912a239f44a583db019e1fa273ece7d128935f61a78d7d128939f61a7855f1afb10341e6836b1d0e193a4c4c259083204140518cef128a35844a4840d13123a2473e8d7d12963a2e1a7869d879a15d41b5869d0b8d3a2612c8419020a028c67789451ac2252420683c907b63a244a5864f069e39f41b54e8987b6252c67c89869d0f198417f89469d0b096c4c44e8399f23422740c12303a939fe2f383369af715bc6bd4e7b88fe0aa2689c4191a25260e26789831cfe39ec4a64e7f84a6096c479855b12a139ee26789831cf6201473ecd61020a2524059855d11e539ee2098417129215644a84e5b8832358c082803500fa029c0114983899e25342678e5b100a33bc4a28d611292103412c82110832041405180b301de23cc0d481eb1296109c21b85f312a226241a345f3848e260a0f5c0c50af2042c0f5861b0be539e61ed843c9313105c4c44e7789060a9a734c4190209396e2678805043e24626bec427068e10da6bdc0d10781311e1ab80a09313173473b49878aea171a4c1c1c10c321a542d84817844e1fa602e80f8899f205c69487e9099e068c46449818246075a4bec24d1cb1240e1a983be8fd3133c3f4824d130e33a4677898112fa103472685cf131215644c1826b0472097c4958e510d421a4473985ad120613544c5c1230305260e10e82231256392448148c7884e0f6c21c48a19c1a0cb2267c7e9099e089c694481f80a2008a40cc8cd1142231c45588159cbe39ca267c24d0fd233a440a8419020a17442e98e3d00fa029c677881704d608ec12f8983103e13e422a844d099e160c2648818903f111c221844508ea207a4c1c81519de09343f4881719d2106408280b30ba617442b48091011e09ac12f89830ba60d1c6bd49838122260c482892d1316396c2af8213188d207e2c183051033206421583db06ba03fa40cc3471af9205e11387e8902b1fa420c824d020a09c4139826101d6023c55a47f7868e10f23f4c81b102e093440e8cef0832205473485d1103e104426b87e90d1e33e42e48e510a161fdc3eb821b1a511fa668285ad0fd2156473388189cd309c413081a30fad205e126881b19de174c40a8271102e098412f82ff0fae39a43fb4e7789e2352a73ac5771cc63942739c40f1a0919361288e588bef12b415c439b8a1e0cdc323864d0bce17842fb86a502160e6c2e5464b8c960cca734c5770a1e39a2738c2ff1cd939be28785c89cdb172432583369cd7103c2ac85b09cd30cdc32585ca9ccf02fc0824e659a5616c2731c5a31cc317943514e5f9a56) (ReplayFast.packedGroup 6 0x10742b085be8b6734ac2d94f81819a04fc10541ed848607b40c94f7f816a04227b8cce90ad53d6e2428566922b3dc47ad89149ee3156c7b84945883e25127bec0471835013e02780d69ef70de40958481064d3dde02e8ba68203020405881009e4f00247934f738012001c0454f638032004c0444ed39a363b4c2044f338366090a5bbc15d02b601a4264417f9ee63d8c799825b11e621ec433847d1eee19bc67488fd02fe248c2b585770a922ddc0758b3e82ff3ccc7b18d3100fa3dcc3a687511a26219c7bb80a7004621ec0bf819a9eef3dcc4074b7784262dda6f4c423016237a27a1c0c91e853d8e7b98f631e673ccc7b9c2731eee25f47b9822703461f827bbce4d1eed3de610e82729eef16f47b94f75819e011c07c4f7384e6089c42140bd883e096404080bc9ee315644844f6d89b23db26f4c0830205043e0878de902613dbe30b81be92a334c46898ebf1b662542342c4ad0d0917c61138e2e845b17c40b3824504593db62ad85ae9d8f13cc7634f6b85d637927b4c50f066d36f62278dbc9ecf002400c80c09ecb219c68980c09ec725e44bb89630a1233bc4ac834909ae32ec65b86299a6618a27b0c14703013cb600d80151e593d7e241856a9df7130c77d4f5d8036005404445a38af20f342d14d579aae07dc1c64f5b8aba267a2a6c54d0acd154e2a9835b03653d6647e821312453d5e09b8f5584c634ea398c25f0e613d4e1238e889ea30444089815c866f0bfc19b4209835e08227a7c24d04e13d3613087309e97128c22f4f498a92252c2c14d25826e34927a3c0c30ade3a627a2ce41047a3af27a1c1af1d79356e23e8d5a9e8334ac4c34f3f8886159a79ec4770acd3cee16b83be9e0715dc7814d4f84c2353a79cc0df01e906660cc819500a236a279bc011000e021a79ac31f09fd3cce43881a512ed3cc614a8d568d13258c32189588c3f187c3444f2f822a044c0ca4f2d8116374a795c0471b513ca60c68b549e233c440cb41db806a00dc0ed4d79883635e2793c00701193c3e78788f29e4b152469b85649de30d6c20440bb84aa02ec77840ad987e09542118e390cce140c0568eb09e47346c211877a9e43075424281d89e3f3c6445f4f1d849239aa78dc15d02ca012c6b34f19833e21c278bc4a51acd3c5620d83269e2712b42c143a18af20d3c1e680c507413c46257858286d719441b54f0f83a2219a786c4b502c13c2e212886703a2170a784c4bd0a8113b606684ec99b30aac66c803903013c1e22884570a2931362e784f110f52dde2bb8c4c96cb2ddc0f28b649e0b0fec7584f038aea24ea780c2c7160d3bfe0d582049dfb15940eb4efb897e117a77cc02d00d53bde0628b6e9deb12842c140db8092036a0a2c16502ba012c0a24ef3805e076a765c41f1d953bc609381d49ddf01a41a2442189de1082776c0cf056e0f0a775c23703a93ba615783349dc30f5c1a98b588c870c3c3218ee09dcf2e9c0038db29dcb15940ec4ee388363b42764c4c71d913b8620884dd06193b7e00e808a9dbb13340c147a98f521eb422f4edb987e25aa76cc41109ba0c3c34b8641061a258a056c0ad00453b5e0828107006a021a766c107020a00d46d9425384a63b3276ac03905553b4e2a7845e9da30a541934ecf852a0f8c1c74ecd830607160e282429d9702fc0844ec9826e01a40b14e8d87c63a32763c259010a0612762c259010a347a61fc255187d3a2626b8e889d8702cc12a81089d6309540824ea582d2060a288c5110a26117a6fbc49d1bed3a5e1418e96837f09140df45038012140a4a3c483128d11c62388eb0833701740cd494586a625124c0c2531301391e0158e469ccf129c7524e09808a3822237c02908dd0ee625483b89c3f012470f45b5849216d261fc41f1ccd2d161408b448cdb010c3364c3d987e16342ca859318793b061278ce89d77120475d438789060e1a3e1c2510f8523ce21288f2857f016415f4379807e0de275fc1071a26021a05ec0bd02113af609b8b54928f0a8c21189469cb7096472d4d4f8b9e353a720c2631c81262e11e82311315207e0ca819900de207a5b6c39516d93aee01b817f02550e1e01e83868d1b0ba43464eb98092026407080da9bef37dc6e18e009d6f0eac2c24db988fa36e275ac5b71d6710d42ea4eb1837a047a70bc2cb1c2d3aa62398ea89d5f01ac078815c9d5300ac7544ead805611cc6c54da1802e3682755c13903253aa61478d451b1538ce2398e329d4f119c1474ea5899a14b428b431b88fe00cc171831a9ba3127c6e84ea3830213fa6adcd5b09f51a7601d869c9d4311542804c17808a305a74fc4a91ad51a0e26686829d3b07ec2c14e9b88fe0b7c18dc31b054d3a4622685008c6f0b4c30844eb8c6e0e0a271c4e309d6117a73fc47f08fa0e226e9c1150226064a689cd31006a219a4c1c35307aa0e2a34ec1d30d3925460b78198929f09fc14183269297113c221856a929304dc5aa8163047a14c40ca4947890631d41548083021125161eb8e8c925714bc6e94905826e065a1bac13d041509be1378375100923ce12e85be86eb09bc1ba894c90f710944c14867884a24aa34ec485025519be212866e8337087c09e815a832f066c11c81968a9702d46f044cf84aa3a421bac37504de133c433898511e609142a589510ab61a7443d868f19f239442e389190ade)))) (q (q (ReplayFast.packedGroup 6 0x277451e8481146615ec6ce43c5851a146c5ae8d8d046a0fec6d289e7152612045318d9d07263ae408242c1800205241468d8d0582288c158839309523ed41e244a9848208ec237c1950d250f160a481531f610b060a48153143e0b047d74129847e08ec0a481530582081c14080310b52169c1fd84050222118c22f8a21090a04a4515846f13da3ae40708099075a38aa160cddb1b91000625482c1095200040ab814902a60a3417386770c5e146c2d48679008a0f14301818b0c571a1452f4603846a08ec1358670878b09042d3823b0312065409884a703be118c2c58a45075e119c1488a5906be18ac1e289f314c2038430146798292054c254800102ae0b9c33c86130cee18bc2d482410476276c3498189032a129c2318a211d4e0c1c6e281a702ea361c4e54693811e276a338c8b500d21f52254c14902a612a43388faf008a165453146719466011450f44a98292054c455867113ca1a4a240c23b02a619c414081570b52169c11a840107f604442548dbb0a2a117c16b84810a8609ac51dc4370b75279633889e5147629024f2c67103c6167c53e48ab84760524146851b0b52090445581931f6e276c0c58fb913c93ede09889da915708fc11d814902a6081c146851b04823edc09888ab032a376c6dd48ab9bb622aa7dbc1490b5206247db8a2d03162a4c7dcc4a90a3d3ede0a986711475376e16b8a24947716542c98a368ce30b6c6ed428d8cea18b40a9814902ae08ec11f82e7147228a41468a5b147615bc24c867103c6081c53a8a0701d208d411d826b0fe928ee0ab814902a619d41738a290c5a0a3452d849d008a2a1c51d81330c1618e46ce83931f6e3ed62538fb49f6f090411d819513c6011c046806f13a53ed62d385809b3f110c2c04a3b82ae2a1c0a48a290b5206240c58a830d0b129c28f44638b52169c088827f090e117a146c1570292054c2d4840708020fec088828108c6292c51d8a870d0a08342308485024a29d45428361051a0c1c4e98d8713c528ee0ab814902a60a0451c85a90b4e08ec11f81110ade081c51d845f090a16445424d078312147a680c18b0996043a51dca2903c6090411d84a9032a2a0c0c588ab00d21f4a231c281145228e42d48241080e169c200823b07f608fc088848705a21a1422f8a87040e12a40f181951506062c45542e78b52101c20083fb02220b9c1408a3b090e1a142314a3b8b5228ec50f8a31092637c46da8a3d0a42367a51dc2810b52101c2d3840107f6044451d868508be12a4680859514a534066f88595152528ee24084851476124c526c59b145528ee5fe859b15190b9e01885a902220b9c7da8e67149a062451d8d0114423ebc6da84a71b8934062cd8bfd1a0e2974530859f14b229946808a569a0f169c704860b0c7236741c98d070b2a37f45294d078b362ff46da859f0b2a14846cb809514fa29c454d8d01152d28ee73385a90b4a28c46da85210a5234cc51a8a43147617542f484f8949b399c5268a311a0e36d2733c4910926288a526c5a917fa3edc25385170a4236d45268e6714a93ede2cd8bfd0b2a025454b859f14fa29c46808a9a9f6b16a42d3811104fe121c22f84a708c53ec650f8faf8b2a28b2231c463147f167c2c98a4088c7118c51b8a411b1212ce2c68a3e88c7166c23184658b2a29f2231cd890b2a2a5a173c241047606541738a3314be37c42cd859f148a29846c48a5885cf12441738a3d17fa166c5458a910b3e29e45368d0115290b9e24885271be212ec230846308ca0b9c7d78a31149a167c5248a551a02291a173c5270b52169c11d823f04fe117c2598fb1008a062c5ae860b0c7236741c98585040a3ecc2cf8a7705ce362407482a7119629bc1a083e89f6728ec18d8a3494ef29dc18d8a669f63287c515859f1b12289a7d7c46708ca294228ec51d1d5939fe1288e7e8c6f18dc0d34fad82f2362a7d5c01106093ea621783a899ff120c67f412188e604827d2cfa516210ede1db85f69f4f077c6e54c97992e321a7d2cb29058a2c12302c04503162d7430281a6992f32a41568c969f47011c0354d9d893a36727d0cc27058a308a64bcc67058a321a63bcc77058a325a7a1c4950bbd318e0dc8c629817302c1628c029e0b223426e898e824304841494d45872232f40dc8c3897e300ac2f58d4505252fb65f882c517d939fe2e885be99ff104c1e98cfe9bdf39fc27c85a91bdd3b2612885cf08411aa625182b882cf059c3548d0a8ca739cc2af86529d1b107c7464eb5843e3b22680c53b1d692fd610f8f4288e3009c23843b980ae0ee24a4c4171a01207e797881e839b098c4a441c5839a3c140e245b1849216c2054c0a917e9354e132824289a73cdc0834325864a354a0b9c17309a53e4e57c8f931641095e12b85c29f3f08dc11781d69f3b006400580869f2f04447cb4f9b884a170a765c2551d953e66142845b08a2160c1de4f97822a060a7cacaf91f270b1c58441db83b636ca5fac35b17e93e462128d3100de3afa7c7c47905513c2e12b8f0a9f1b08842ec4ea1888e3a827c5c423064d3b560888ed497eb06b45fa4e9188863a4276ac11302b5354e23f8ed4852f03ac07382968397354c0af41c5839607127c4c19f11793e1e22784430ac93bf6088811708ba112c77e4f2183b21524772cf211dc93e16062810a9f07116c224856a8ac3) (q (ReplayFast.packedGroup 6 0x124e28788bc890f04bc0a58001137a051c4d98485890a162a231c12f029600044de81471366118c257857e807f04bc0a58001137a051c11a823f05860b1c16489b5137226ec65a837d06fe076401f446f846a08ec232c43504d616ea1e2c5a708dd0de62c68a2a825f04bc00089b0839f169c789412f86f219d428d8001025e0f140e789c30b1a16644e289bb08ca077c0fe8d5d135911962d38eb71a5e26dc6ba89c086f3000409783c50b4a0de44da81cf138616644dd89c7137210d47c6803e86f3000409783c509260de44e185991376169c2c689c5138e119416389b708df12b41d5858088cb169c2d28db51be214844e085d7043634ba1bcc1cf025d06162c68094807f0de401f8241046a06120e7c5a70b4a073c7ad43c5825e055400089bc830b340c74d8184825f121c25983c5000204444de847b0b2a26dc2328463025d11964d8849d008a090411d823f097e128424f8207138a06544e08da503c6062c30588b108de18e41c98509056504be2ca89b7136216a42d3845f08ca2714245812f0c070ebc2c0448b893a01142d385811a86160a232c9b10b5208ec11f856f03c6081c30187230916131c2324603858626e4264853d138d16562d485a705023d2a2c5c59b138515fe2ca89c4896700044d944a98a12232a245c241047614140c581950aee1bda243c001096a058a240c37d0ac9119628a89c0878b00040b183c5097e1192237c575115911960a989c6878b044411f823b040a00040b1847b025216a42d3845f0802101414083c7047e08ec10289b1138a08540f181e713f908562ba872682a708d411d85a5026309ac2eb412f937626d416289b68253169c77a40018292054c00082c3025204c410a8699025d0eb61d68a66825f04bc11f823b040a100420282e7877e1612097c2c3006208d411f820d05ce121c65a8d8906fe0764095820d05ce0dfc6c48e67047e08ec10282c3048208d42c28393078a3ecc51a84d5025d0f162cd8a2b13ee30bc50542e79cce08fc11d820505ce0b1c4ff8a211462169c2d2859b0b061614528844307261594617838113e10b9e733823f047608142d385a51466288c5008585072630bc4f9859b0b06298422182c18702159210ac1290002054c1608215078a1194173859514650b9e16382e688cb298c1638a52878b36241e28a410b362a5a1e2c5950965085610a8a3f14b10b0609880010586100420282c107770f046f643ad8596291a173ca530b2a28c2160c001009a08d41fd82c31bca0412158ca430b2a2a6a098c001058604c415883ad1c6d04ce51f81328563054c00082c30262372409481330262000416181531b9228fc094413182a600040988128851b295c1638a46842b0b24099c465146d04c609881e50266118a0f2c1e5058e0b2452441e594b20b2c5224133888604cc16182c70592299c524868113a104ce519859f14b104c61618031179904be3408184825300040a9814902ae28e4514812914b604c409781df03c62a1c09984430b0a0b0c1d78a75058a29a4525868113a504ce2d384630266162a097ca390b4e08d4200823b07f616940f2826b1512175c2ec812f1a5e14d454384370aea16444908a8507a612142b2412f9452090411d81951506062c09741e59452296c0188241047608fc10381e50afe129c0ca8a8303160b0c11a823b04d622f41e78bcd14e907962d384630b0204ce52583af058a29d2098c157029228a40948a5b02a628e411d823f040a281c33581e10c12188451c85a7046a08ec2d2826b042a249c0da855b1eb62a12094c157029228a400082c302a604a4098818b150636ec4f14131945228e450381e1047e08ec10282c3048204c46dd8195025d04c65148a39140e078411f823b040a0904099412982ae05245148153147200041618241047608fc6e48a87040e078c09481310267064c097c235047604ba098c12902ae05245148153147200041618dc9150e078c11f823b040e090411a8481032a04be13588a88253055c0a48a2903162a0c24089e28003055c0008129025e296a094c00102ae0a3428d8153147205245148129140e36340228e091b9636745ae818903be0f141c98dbf150504be000815713c6055c0a4815300020a3428d8a39145204a45038241047612040ca808e825316a40208e0103c22d74245812f1a0e2a0a000c28d1b1a146c0a981490b5208ec11f8001040a04a424981e50266169c200840513fa27640238131141a0ac450083bf008a162c5ae84a714110ac62568a0305ae0772098ca05080210142b781e309320f040988a010316389c50441e5892607944fe89d9056228340f18dcb026228040c582db1b762822158c20d140201147048d9d16ba06241c98dbf1411079624985a9026701047008daf02662d7451e8a4103121a12094c149047e08ec0a98001040a0a346c682410b4e27ec0948e671446010c33682b1145a0e4c2c584a708dd04a6000814913f6054c50f823f047608142008405025212b451682c1144e0f041cc81e51c4601a449442c185b609ba094c2810b52169c088845f090a2932000c1570292054c17386770c5e000424584930252399a000c28d0a36169c00082c1026a077c1e284a9095a0eec2c544a99b1a146c5ae813503be04cc0c485850b520e4c158862a878b077c146851b16ba36340a983c51482) (ReplayFast.packedGroup 6 0x1b6e360845101b6112419e84c88d8322a436d87950a12115c2288515089213e43c386c119611b6e22b84510a2a112420c8437084e1a1446588a909f21b6c3c681a30e7e356437f478d8a122e9236dc6db012a1e342848cb08f1b15d43c648a988ae112445e875d99de13ea391c72301b51cee21383bc81b7069c45480db08ae1124140827f05e20cf44a784f90eae1cec3ae84d70e7e115c22885150a12336c54588aa929f22a406d875701b61cfc28488a908ae09fc14082f108a214542d28017003a22ac0458bc09153069c140827f06860bc20d3c12f04dd036e06d81a704e51c9e36d878109ba1ba236dc4d709b21b6a360c4d70f2a1ac617f86938a1239b20d3c0db034e19ec135823b115519ee11a88aa834f04bc140827f05e209ba06dc281004209fc0d382f7044e086c29980db084e3e62299c017003a14cc04585850d821ac4309c5791ded14ce14082850a3b109c1df41a7844e069c2288449002e116c110821b1c7a10641278105129e159c3e1885f1d7609846b3815e834f005c007806a825f184c29982c308a21124097897f135904be097851d058a09fc16481a70c26292c45588a88c271b14299812f07a23b043cd45338ea21474299851d0c2604bc34982c30502005c0078285077e01ac070867b07a21d1231bc5a50bad184e213853393961d2a28ec6930a3a0b0c224845102a2055c0d384c90a6614e429e85210c2604bc140827f17da31dc64c8c0b02f218440c586368c27069c28e82c308a21124140827f099214f462c451d834e09fc1408613148a14743a888ab18b11476309828104fe003c16180170d2604bc0358c53044e147237bc8ab04e514762cf851c8c270a0409782cb11962e5a242c2611b25069e0978281034e121416282cb18f9069e097869305860a0400b800f04fe1c9c162815702b20e447d08473005601ac0d38e330bd6047c5e48c83036a02d47c141a785861a4c0978727058a055c1c8828104fe05446028451089217f430984c9192e1bdc2908537190231fc0c58179034d1c9e140827f0e4e313a4d6cd2309911c9e140827f192e09fc393853718be14c463085210d26055c0a88391180205e4302497f82b21a4a454c27f11520b141648c7291530a0413f8c590596324a33dc27f050a389228ec27f0a3a0b141648c248a3b0a0413f8c2b05963082242c28104fe313c1648c5c825f09fc2428c5b04fe04bc242897f0586114422484c9025e121428e8ca104fe25fc1408537192d147609784850d2609fc4bf8151181a127402281570722005c00e86110bf238d45cf44858cf61a4c28e815717e604bc45480450cf61474242827f18de332430885f90a362d7466585331e0d22a633d86930a3a054460c467b8a3a0b0c2288449115118460bc8eac8a3b232c5d6827f025e0b1c4658b8a890b0b0c28e831f0909147600e801701162d0a242c4850a3a14ec662812f058e09fc637451d88ae112427c85a50a3912162248539090a1472097c2c3050231ec097867a8a3b0d3445587f6825f0a0413f8c510d2614746038151191231ec0a48bef08e600ac007801d025e0e0c7d68b4f02ea26ca097c281191e0a04349827f18a21474603814917de054464482c318f617f433e847314b214d429d88ab191a322c0bc812e8a3b0a0434982c3002e003c3088bef135a26d46148c7b00d60a0413f8c5101ce2f540208c8f0a6a14ec646851d191526d64d6861104220a045f7812d04fe31440ae852108e600ac63d85330a723234645818b02f218dc7d649b3810e0c7c64546118c2226b61408c7b058619ee1408a59191e22ac1a5461185021a4c0ab8c7b0586005c007806b0892003c308812b0502296464788ab1c720d12308c2810a42322413f8c5108ce29640ba8c8f0a6a14ec4558c8d1916062c0d386110cf604be0978307068925fe62d82c7193d14760bc851d16b9253e010800f04fe0a144da80c08d271a4c4a7897f0a7a26cc140827f135a274616282c915f5272e157873e936b107c1c446938d262c4a090c02b024126ce140827f1f251dee22b84510892116c3d4877b09ae1eca4a7c27f05020b0c2288449129e3e542648b20929f112422882c3050226cc162894e9367112422882c304fe2be41408af50592132457d49ad95ea26ae1658b0a92ff0a0413f8fa4929f0b2c2648b0a9197005c76f48bd882a253a456c2410002060a455c283050a10b42198408915314f4264472785861c8e228844909911bde140827f189e0b2c63e83c9192e0b0c2248e148d270a0413f8af7058a2c1a342c45108b6160233cc4310856346a0f9c1f31bfd19d6221844d09f919c661f8d4c81b7039c06d466d849e3962335c38b1cee0e3231cc46d1f5918ae5d08b9f05922e4a310c413086d182e139826b04a21752148c02b0521162e20b8e7e8aff0b446f642b185622a22255c5a9048208ec28a80910956064a291c4ab0a3d137e1ca8a2c895f169c2578e9c89672a242c68a98893f169475944878a1e142c4bf44858b52169429c84f888c710d42d2853d0ba9074e4db82c71369052e11a83fb020904be265852309bd00fe2c689c2800300fc0978147029600042d485a7022226f44d989b7050212c4242845e807f000423189b5007e04bc0a589bd0922051c4d985a70b4a121c2cd89c3138e3d6c2b281d302a60d7c4d585211b8d))) (q (ReplayFast.packedGroup 6 0x14c46d3412988021014094820d03fa0efc136c46302b226e2013c027051e2a22106c5a7030f12842c04027804e29fc248820d095e28bc1368a65030e2a540138a7f0592000450e8469182d061e1368a65004e29fc2d38401080a061c5178203004e124453f418789220b2433c402784da29940008a1d08d212d410682410b4e08d42d28187095e28bc4e382bf058e29545398d8906362a6454781830a5205e41608d2f03be372c30382d3004e046c4fc855b0aba0dfc44742c1800228745478179048208d40c18a2f04762a540ca853f0316215215fc20d030e12bc5178001143a11a41368a650916129c60b8a94830f271c54d826f04da299425a82c714aa362425940278002287401385a70b4a047c23881b5030e2a62136c26d14fe08344e3804d01e23be44eb428f938e0564106426d84da2a6c200823b047e10141e4828f14aa0b0450783c107320afc517820f03ce24a41658a891bce271a160c26d1536164c2ff8a88851f09b414784a3058112462c98a9a85830b0454d428f84da2a6c14782c18b262a22147c5a90b4e11e46d08d6884db12b415e89c6841b271c106804713d10836136820d051e05442d3823b047e081c10284a10c050ac600085a7046a169411f82b0851f08341368001046a169c2d2823f051e0ac623b82c11e790a3e0948a9b1486164454c420d948609b41068001143a16940da81b9036e2a6472289f8841b2a2413682b1041a29942488001143a11a42d2859b1b12295401582c7023e180416986310cee0a4414784bb17fa0d7c18385211b722a3a2cdca891486166c54c426d84da28bc6db8a7f14ca09bc00781130b52169c16482c515122954252847908bd09b653f8a4304da283c35b8a650e2637da35bc23b047e04b410281cf025a00042008405078230ec0ae426d94fe290c1368dc90dfd09b653f812d046a08ec136824114ca1c2435b8a95032a062c45a871385920b145398a8914aa32544eb470994fe290c37fc59715351ade253848b094e0b241628a731512338452a4679894e122a22dc22f020911461a983d3071100861928f5f0b85002e0058ca4802f02cc7404005821a11cc0158004801f005c0078020802f1bfc01080170e961adc228845b130a0f842c087131f061d142ba855d152e19e467346ff8d6e0f6c01046b7802e1ada37bc559081e3a2a377c5591d15005e00b80208dd3098469d46e599c6062c60e46db8116065a364c0f101ce0f0a22bc4230651112610d8e868863143c7364349800205e41c8401788ae112400780170ba61744218842b086a1b2427d88bd069229ac68d46c9849a003c00b842b086217442e9845708921b2467784f88d9322b468d40178832005a360c25f10bd085610e8d22812703bc139401d8eba13e200bc6c11a36003c21484270cda093c228845b04e2097c2c08215002e00740498ba88d8b34ac18746c1847608d413845b3846e33ca160c2c103a9161e1fa83c688cf119c0158bb889df09241c0c5b30b910d2639387b90dde136c3c3427f91e60e0443342158aee08520d9c001048208d40c1412f89de21ea010c7510d8a39343a886c51d821e6c01085cf0f661564360824f025e114422d87350e5a160c2bb8bcf01662cec075827e80431d443628ec10f36115c224858700421ecc36084f90ef60d22010c7510d8a3b043cd824f08a2008422d801d0b4a1094698866f1d7e1c6c7c1855d0b861cd40be872d0b0606cc2bb82130486099c62445878f5a33bc2c346c18892116c2b38c3f0ac90d262ac834919651a162bb80948cf7109412e887b084213c475f4587834a1b92299c5cf069b13c443b42eb9a561722142c4f11d4904be09786c482130974084412f825e1d42140c5dd02fd04be09780a31d26114422d872d0502089c2c1857704fd0a06679824b0446116c11b8ec11dc904be2f8812e84ff1ecc224845b0e36159c2ad8213189104be0518867049e0414211877b08ae112427c83f507f63c8c760879b04fe04bc3b48289069a317a097c0a310ce093c08284230ef6115c22484f90f663b043cd845b025e15942ac8b3105d632ca097c0a30ea2093c082812f0ed20fd4433828504fe3a3439a879b08920a0422d85651f321cb4228845b04fe1e942c383cd0af233345e5836518d90bb64c58980834f0f94137400f8832003c0d38343087a10dc21386850ba6005c00e808b0e96036e2ba8ba8801f0bb42d280db0e460cf44558417001e0074698808704b623cc29986b71a2a35847c1453385da23cc20b8439084e036c2d284490042005c22d82710dee097c78780df0ad63b0429944999ac215aa141c5751761036e22b845105da145420b85a501b61124140828304fe0a1421e85d109920bcc0ac81510812109c34287570e7e04bc140867b0a1232046518cb90932304233dc50918650e6e17f839a85db0bb43dc8791025e1dac140827f0d820bcc33d833d0a1e1e0438486430dd21b2412c88810ead1b06176812f0ed601a4364467b85da04bc3b5845708a21454140827f0db60bca176c45708a2145406d812f0d8219ec3b7879505da142436dcb39138222aa33dc45708921b6c27c86c101b604bc33d87630ee60bb426b86ff11562cd237fc4d7137d19ee09780db08ae114428a86c10db6112427c841904de0bb42848b39085a19ec68d80010482142454581830e4d) (q (ReplayFast.packedGroup 6 0x54a158c0531ad90a6614c808306510a5e01c83250556120c2e1400f801e1582056c00f01590a3e007881e851b003c3414275801e396a136c00f09c908360078510816f003c05b4203801e138a0e9c00f1abd054e00782748277003c22f4023801e008a099c2791e8504c66b4844d060901062ea817e807f0dfc6bf402783a609bc09d8027007e04c409982350476010423284b51b6e0a340a98235047609ac2dd80330096080c2a08e7b07c201aa101c5a90a45010609884b5007e010209dc027007e04cc098846f04de003c25a8db7051a054c08985a90b4e27840c8854108fe04ec22f41e5881e194a099c1d3026200fc0f285a708021014101813283cb36dc0e9c131096a00fc000815c839f1a641df41b7880210140e782e6829715a40fb838a8263052c0db85a5004e00fc11a823b03a6130c09841d3801e00042d485a71daa117c252815a836f052c01f8027000208d411d823f04d606dc0eb82b1037506de0a58027007e08ec11a826b0376009c11d803f046a09ac31b81b7001e14dc23185a70b523bec0008241046a060c16086d2836f08ec11a826b0002090420385a707f616940da8f3d036e074c56984630c6e14dc0c1832709a637940db41d3847608d413581bb88020fec2d285d70b7614f421b41b7800206dc5088a19037627aa0dbcd91037206f44f7414b807e009c0a581b7008200040ae8a17046a08ec2d2826b03a603b41378a7513a607940ba817915020f1453441e583ca0a5c1068a4a83cb0fec68a885683a700bc025806a836f000450b8a390082057402581b713ea074c525826f03ca03b453a820d858a36dc52d41e58002285c0db8de313e9074e0008a17037206dc5428c7513e901060008164807f010401f81d314b626f4200840513c6079407380f101d6281c1df89f5012e0534514821f0d3e161454341e5808e3be44e941d3807e01044de89e3080210140ee84ad1bda07941e080f103a5079607381d3851e079201fc03f0082074c1368401080a1a6410680e701e20eea106c04d046a0fec1c141e5809a306a01fc027041a09bc1f481d30002090411d803f06f20b24220819503ca27145168a1b14fa2a4c07883c7031610d442941e5804e083401f826f03a60fa41bc82c908820b1c2d383490b06161422182bf075e26ec0f2804901ce2dc215fc241047606542008405077e127c21a85210a760eb407883eb08d2119c30282bf0d023df44ef4467846a0fec2338a2088d308d41fd8a4f08cf0dfc0824349804e083401f826f03a60fa41bc82c908820d2421a821b0b750eb64d889c1063618121a4c2410476065416489bb144e0eb453c818b069111062d38401080a14d424f8a7d1a5e36546fe43798b4e100420289b714c60de429a8d2f1bfa127c6ca43798882288c1208401047610140ca8a5f03160d242c287bb01ce03c41df43498436212a01fc027041a09bc1f481d31cce0004120823b007e0de41a48a1308d2110423385350a76065452f8a5d0996062c36885770ae2043a233c49f0b262962220c001142616940bc8a5d139a0f1629d8f34869315bc1068027080210141648349075a127c21a80f107890eb60008a1502f20eb21f4c235115a0a5c29d849f03c90f1e200840502f20eb424f8435078b14ec1f482bf078e012477c43ad94ee07921a4c2c70592009c10681d306f212e42c683ad093e14d43028a910692293a1d6c23507f6079453d8c7502090de651182c9058e289c510834906f1074e257814d1b6e2714137803f936e074c16489bb069200fa1c1cef9020d0d262d385a509061202146c28d14d108364dc820d008e2782106c027008208344dc803300020534757803300d610041fd822714750c6e00089af02f226fa160c34914d50afe00089c902f2275214bc001048208d40c0832311590a46026806a851f090411d8dbb032a12c4616420d808229a41068027000216a42d28391148e00ac239828f14da12342938297057e37c42338677060e18bc16985010522047c23e835f103229ba15fc28d075a26e402680f11df2273a14bc0010722291c0158241046a05d40c0838305a619dc6f8828d075a26e4016804d01e201aa147ca4700020e4429689b9052e16a411d85a501220a3c2258dd31a7a13e46dd8175060e0a34754429780020904203823507f616941948ea2851f0a3c255800f005a08fc202806f052e01aa147c047095509b6000815e841b0fec20383270002090411a81831372273c6c389e0825314a4235802b02f213aa020c14f004e00042d48241046a08ec09484a3041a010429e82bb099206740ac8475030600044d889af138226fc0c5852502f22152106c4a31b7614c428c4041808200042d48241046a100411d83fb0b4a05641478195030627040008391144a29ac0bc818b0a4a2154367820c8083090411d83c502b2065411f823b05b2083c1368a25057e010453842bf85b2280a020c10d1382126c02081e7026a18340c586f50de616542b884610986110428388b084db00041c8420d89861652094c02704da009c2d4820d004e04a415f81590b4a100412089c10476065420283bd0582175c18d848b044e121a245c48b0a1e142446f448b91aa142c4cd4487855e1f6c0c584df144d0c6e24384a911890b0629e89b8857f05644db428f88ea14dc2ea84fb09f2060418f8436841b) (ReplayFast.packedGroup 6 0x1d34045801f07d22f1200fc4530226117408b8ce91c960bac00f400d817e1d340af848b043e112c052845d0842159c22c8111003e0fa40068175089a337c5b08501063e32f20afc177017e057c35981130222057426380270a7a14c40ad80bf08a6117408b80a503aa176420c887d0b0206ec10582071c3e116a0ddc44b08ba159c05f801f037608bc79784648377044c00a801b04c9057e05f81770896044c00a845d0222006c24580a5044a087c2ec85670832007c24d810501d603bc0af81bb0a62099669086db04c9007e20c844b002a007c1f0854b016a3b841c6838f01be0ff407a843700d21a0224dc22f017e122c052821f044a11642298f2d0a3e1196229845d0b06112c2b381130e1e1d0437c84650e41122e05f86b282ef122c05f81768933106443e40bf817e05d400644919cca261a210c2550841075612a81d4891b0f645c0403182c600c40ae4487835e0282240c0071ad911be19e8f1488d709747cd4463854e0aa4228c31906220dcc20443c78836121a14cc42305310d362098450823b11dc08e41ed84c607b2138c251129106061228f6c822b0c8c084408d82d23b1a006c0a5011a0d341388259001a007c0c08731078e045435643c788d63b0437984630e021c2c40a86f083031be43598f9709e635843a68f2d08322614131810507d2028c3ac87370e1e1c8420885f2822b39641308181022909c6237834c811b0d34138818908b2114c08980150036023428f81a084e3122c138874d1d0a09647cb853b0e9a106408281891eba1acc24080eb155109c61268f970916062408982711eba0f1c29b82671ea10f1e0d0852f175509c608983c704e214b429d8a6d03162892245c0a508dd06860d08bc08903112c22e81111ea2075429c85370e1e159c6a2446b822a06cc08986e90a5a19b2210c22503a90d3605f86d6814b0294210874c850b096c14240a5803602942e78ec904a210941a68ed6814b1084052826108b2114c225845d0e06068c3d4411584c20452232c55d08c91086052825d08a6117421085cd0ba212044c28ce90922219c38787410aba11ac131848b0e42160c1098c4901d62cea235c45908a63d7428b846b1779120621085d10d65108647980a504ba1164229844b001a007c22e8d310842123472a80bf04e60984248817519de3c3c3398dd50a2e1fdc2b582c306be3d7424086ad03162f02246c25d11e634c4210848c8923112c22e89851ee11236225845d02ee1acc4c284988917044c08b856f0aee15d4390874701a2098c107446b8ea6142c37c44218b9a1082231c22303ab045c08881d501723bf2175c22f0b02081a160c6210826393a0ebc2f302b20bc2084c425021105de3a981a50dad02fe0bb822102220b041178177022e07540eb844b08ba02fc16082611c5e11ac0d181a50d9d02fe05f856482ef0b0412f8261091a1bcc36a84630b5605dc229844b02261174088856705d6099c2488b770915124617585d30e510bae12481130222307c226818b05d616ba246c4630b5605dc160826104be114c225845d0b06159c24686f1042615dc624826719cd1236225845d08c616ac246856702ee0b0422e825f08a6160c089857719ce1b9413385311ea1123623185ab02ee0b04130825f08b2114c225845d0a2e160c2b38459089616ac27d848d0d9e1c1c26c8684891b044c232c5770dc9118e160846508c61194245c19f0d551196232848b0346067c2f886e68917067c37544658582098438584530896044c08882271c5e2dda231c2610d591076287881a8343062c5be41778aaa0b0411784530896044c088846302ee1b4c2ae86dd083a16fc2e7826716ee1aaa0bbc46308ba0b0412f84530b061554479825f04c2173c13381770e5e06843794177822205dc37881a10e3905de2bb8245042639840bb8bea88c70fa4760846282cf09140d4816685830f1c67a8235058211941354487867e3b42232c44b08ba16942b38453090e086c2c187290aee2a5a160c3c7046a09c42328cf508960f1c2d284590ba6009c27d82c3091612342f482c08917112c22e85a50ace2a340d2848a88cb33d4225845d078e16942b384590dd611940138a9905861b842e984fb0dce2a3426b86d90bd229ba246c48d0f6a136c3c1448d89ba13643be444d82f22fda1f4c44d0ab60fa208ac115022e0934121448b8e3a156c3da44878e2e156c3d74481822604445f48e47180511ce20a88a088df11642258cef04b213e47cb446b8dce067c3834421801a006c7428421010d11a6206839a88cf103417f8c4488bf0cf421e40a58b4a117a04bc09701491196369855b0dd5118e357855b0d95117e12e8d20889b1c7c2ae879e888308bc10243e98ab21c521e3c24f1a410f16131819c8777128c6f943af93a22bd20c0c001048222b40c0852d051d0eb606282130af2343a1c1c40f0bc10ce615783388287050c0cb4329865224921a4c55d1d150ca649f84191002093c08280a31d8224dc1d685d11286103c4c288ef0abe3a2c49e887d084e0d241948382875b3934400438399de24ba1bcc4f71d890d264008863033e22c474a892486530c1c1a3841907ca10e449982ff0652218c32189430ba22492194c72f04ea0ca421888b08653004c6b1808102d239b4282892504c20a3a032c06500be008a173c0511b9d0afe2538d4b099a))))) (q (q (q (ReplayFast.packedGroup 6 0x342c440870485d7044c17586c286cf044c13b827d04f61e64150845c85d73b04175879886af0c94235433b87aa0e32150c1130f3210343bc429d82223782106c5db02fd081e12e8425052e042401e8387055611fc235411386ce081c20a8e190146044c106836d053a09dc13e849f0c9e0da41e58402840f044c106836d053a081c3af83cb0832134a103c11304ee09ec2554113841a0a841b6840f081a044c1b3827904f6081c1f684590f0a19b41ab86fb0c9e143c322833a88b30d9c1b6840f040e044c7648cef0cda1bb40cf870c87db1e4c7648770840f0db4207840d02260d9c1af829d04ee081c3c9877104a2162c311894718cd081e103864f0c8a1162103c20d05420db4207836704f209ec103865d0bce0ccc28483570f6d0a861b6840f081a044c14e83c9079610f43b686230ebd081e1068279040d0836089836706da0a8413b84191c32028c106840d081e1ddc3d386230b161e2c21e84590aaa0f24323865103890836150820d0c8e11643c54113822612ec1b6835f05420a741f6876482270db425d840f022512ee1b385d105420a7425d87a687db0f441f64113879a044a269c36706da09dc13e8e1901460da424f864e86db0a841b3836d0f2e3b0435f436d853a0db413744bb86da1db21b3c2a10e9209f413c829d0e660f3c1b344af879e0c2a254c4b90b41127e13e827b0cc10a8615083db095e1ae415083db07a61af425482a1079209dc13e840d093e195472b8368893f09dc13d849e895f0a841e984af09761e7467781a50dbd12ee20a84a90967109c2e98341087512be25784a9082a386405182a107b60f2413b84b3038a15542c586cc896712a415083db0c9e191425985d10d9912ce20a84270876188c22c8792895f0a841e482ea8807100c3b044a985420f6c35a440384fa09e413d840288a710541a084368843079c33f42a1884e0a8420c8439095238641c280a308421e1422d87751d821ae2210c5d304ee09f413d842108a512ae184864104fa198a229c7b708a61e4a254c2a10e72109c20c8437053a1ad44c28711068e09dc13d84650eb610446828697093f19041844385882e174421c42a1884e105421c8437054209e413d849f070a1cf224fc29d004e105421385d11c7a386418980a308120d4c229879308b61e22150c29d004e0d0420a84270eaa17443db8e3d1c320c4c051840906a6116c3ce40b7816e007c150838a8937009c204448b857235b42218007054d0db61e7836c89030c1c1a34465882e173421c445d998e0da2148c0330521112e24082a4857f174c7a7429d853a0afc2e685d104f6112c349875488970a7415f85d10e790afe15f827b08960cf41a187710d261dfa229c27904f60e1668485090c950afe14e8385057e0d0c2e6843c857f0a7413c827b08a60cd4323863f041a103415f86b504561d0a229c29d070a1e3c35d84170e7a21e42e8844d0e4a10e437e84270a16206c3c5444d84a22202225c38508790fce1a1848c871f0cf41f942c180fe020c026801e853b0e3c14e838505820d0c21e85d30d6a11342258742889b0f341f9874888970e14225862108a60ff44c38f310d421ce4208820c8897028c22d80b50e850b061c783850896113472a8cef01460b0422d86df034a1e7222dc27704fa09ec20785591c0d0b0667783e907fe0cf461f82951dc6356c160444d870a0e3c225833d00e9112e13e827b089a1ce43b886b91d82116422583830c8d113613b827d04f6108620886610c7a0c221f4c4151ac90e3e3c9838f084e1e9c4c386a50bce11621c7c3851b6209ec13c83350bce1a941a18d090f6d0a761c2827706da0fa421087a7084e0e3c2098353053a0adc2268a491306102405b807717151136166856c853b0e14213841306a609dc13c8a591206314420480cf01960a5414e8e9700ee2e521c7c36d08421e9c21383850f420e3c3ad845b089a1e4a22dc3851099113613e827b0ba61edc72e8d0888430fa41b6827d04f209ec2268453067a3b0439e84210e71116613c827b0669114e7608b830e9111361f683f3067a0bac225c27d04f209ec3ba878908431044201ce3f0cc50fce20c848c87db0bac3cb43e986da1afc36683e91c960bac35e43e98d9a0e1413e827b0d6a174c36383e90c4a1a9c68486ba87d31b1c13b82790822103c35c86bd0d760cf42e082950a120ffc6288c691d3e3e2a1c7c40b081a35943c2430b8616081a089c27d04f209ec2f08112870b0f241ec83e506da1afa175c40f05d50db613e827906cf15d4185839e86af09dc2c585551cae0712185c65b0d46261a175c27704fa09ec2ac836707e5044e32c8112857f09dc3e184d5061509d61258d98838b0db41f6837082f705ec0e2426d82d208c40d781831a3e00dc00f426586220e146bf420d84f609f42f0420787da044e2ba839e802b0a541f1841b016a3a3400a8e0f06ae0d54089807f001a12f417d420384ba10944a841d584261f9a0e9c4170b8506ee131821b1bd505de12e8f9080cb011c05f8ef8801b0034032415f801a0afa0a9c00d1da5003e006800e815b0034056413b801a09b208bc00d041902de00680b6822700341014111801a074a05fc00d04e9029600681528047003409d401f801a008a00dcdd70b7d00561e384031e61003605f844b002a117400d815f091602942108567001a) (q (ReplayFast.packedGroup 6 0x2de2268c4d10609136e26b84db0fa11346268824280cb01946c341c984b2072222cc22308b1005e11280168797032c1e5427584be09d2237c29508dd0a46168829086df125c1b742538366094a2cac7d5033e1f02181c3031182069442543038346067c43941738a162592084c30302e500de095803b006e04222c8c4251a26041c79b806a827f05a409f41b180d2131c0d8458d89460ef22b6cc3d198115961c684c88a5314a465b45278a4e0f0a159c49d056505b60b68edc8ac3097c09141b1844e058a09fc13f0362090a0a3c147030509b637481991ec106c60d8814104d9154e28487da8a7f0fd46e04533888e34da0e4c1c90101149e1ac8582805f00cc017838a890f36dc34c820a81a7034c24345239ec63c9c060416b880a154c121416782d6059a28fc2cb15ed1466178803305f1144603b84088a0f128c1e1450184b2041227dc4e719a611aa0eac1d50fe913e606a80d3003d10fe21f89010ab223e2278c08119d91396272894489d70fdc61a433b930607dc19d44e59cee3b82271c44309420aac17b44e1962a3c0457b4493819e124a040c07d0101137e479846b09e21772255c3dd1dd9125600f8245819e205a0f9c24503e5124e065801e88bb032c05380f686a316cc790400d87ba007c0068e0282cf01f403d83f919d9005e12c80168127024c22e400f800a003c726800f000a3a4c0b3430d8362061a0b3c30d04f2001400785cf04a2109468a85d11102268c48788dd1122059c49d430d800a003c7498279000a003c6898867014e10946a385cf0ba2345412885a5061a09840b48243051e34d4702430d9346068c46e400f84f20c340028ec9084a14cc1288d470b9e219c4798d131b5a21dc2708f371f3a05dc7178f0f0ce63d9400784bf107a10f41a183379df235b4555826f13a22a9a186c279000a0c341288e59107e068c3ef430d800a09e42e8883c8223004c00380c080db05bc0884043907e1424417400592e209e44338d3109be12ac2e6867b11e601b403780710d3a173443d84e109d2135412e88f31a2604bc6d684170b4a25844ab82ff101a26141158969081a0c3431e85ef0c8a0cdc19a8495129615ac24980a50a8a006c085850d04c6311402184e306a22e3c0028b72895712ac26fc27919de25c4742897312ae1ac44b044dd8b9a04ba22ec62308790e0e19e829507be0bca040c081003d027e2a7809f06b909e61c1827908ba137444a819f1d2a238226ec45d04f20e0c126888111c2068c4d382271a46269222ec97504f30e0c26e845d04f23a5426f8473844e348a13cc4ab08e6139409b821f17ea09e434785ef19f2042c7a385c684f321bc124830f1cd6255c4b483e104f113964c2886f11f62484124855b042639447308f6f0d41138e2bb892089a7098c73e44ab89a621ba239cf8910dd117626e838308e6138c13082bf1a523a3c0b4824d0e6a3b0471e8e55080611742b480a701d60a3c4e184aa88e7138c26e8169070633bc6b08d6308e613741c1898511f634143478cf91ca21724490850504c60662271c4dd070626146b080bf08ba15a402e808f156513761c1897109ba3a54448819f11b9137e26f88df034a214226fc1a3033e224a26ec999070625c412684dd1102237226eccef04f6264a269c1a512e507a60d481e889771054216833d09350fa61f283e8895734d4799449f8a0a0662239c40f08222632184c289061111762ad8559120d040612c810088b7020c6a44459816603da201c0b10102183a1c1c2eb1081048e2d38bfe8227048c6784005822600121b7c1131a01043e089810e86cf044c2ef42eb907a20341758367038220fc67787cb0492136467b882e86cf0bac406883d104a0d9c13082bf105e190c3e54367907e2094150882e85d71f7c417827b104a33bc0cf87ca85470b841c442a189ae10441868e830c7909f666e8d8319d509ee1b38f6884f3087c4c284191bd20d04229843d07fe3dec0ae819b0a6e020c239426d827609b213bce5f1cd509160d98141027507062e9866c822b120c151400f84a2003a089c1130d8604543d8827b0e9d045608986c303820bac43d82450ece0f3c1e887a30f32251405a8114848b070408988f30aaa21ec12e84250d860bac13b82790e9e3b0468a87991a62219c71883cd064a028c053872b1e921e8c13e85770542315c15b80828383044c0e083830f62097467486c28383044c1c187b105d61e641e686c30f46219c33781c10146029c38c83cb0aba0a8413e41c182260bac3cc83d10ece0f343d186c307061ec41e48d3110ce19bc05180a70e32157413e82a119de020c1ea86e3056e03e412283c3042215bc2e386a10c2e0dbc0e0857d03521caa1b7c1130f321c642ae82eb07a21d9c12e8425079209dc13c802105ee31541c6856a84fb09dc13e849f06dd0e0e08985ab0bb209ec08986c284f7044c17583c904fa09ec7608799079a1e8c22d838301461a8470c8e510b8e0fdc1fa8d7b0e550fb60318bf500ba007a1b4c31d040d0d5e12e8369128e0d5c08443cb819e0f2a1eac05f079734c4041c07f0106007a1c6c47708ea11aa1b6c0391b59005619f80148677107c1a9833a86d300f463a8e7b08d50bae08982eb0e9d0d9e2f386a51cdd0bae08986c31d821e64127827705d61ec4433866f01461c641b38ec90f5615740e2864f19f2) (ReplayFast.packedGroup 6 0x30c2285c8bb09df067c43644cd899a13a67a08e72899b133449844e7843e3a62266c55d0426057a260c2231b45127e32b83a0890b09541128485000238b2242c22504aa06ac5fa85df09da02ec00f4441807239da1d7cf8b0a7e37e206fc4cf1c723e7479b80de870316fc29d85c2809f3604027436b9f260ebc4e889aa866f32a45ee8397190d049e0938ef2861f2f641ce8c7a8287144c0a142ef8982131401142eb8a4e0efa15fc44f1e7d0a862218d66851b067c42b427f80323d920b9c50f02e509d60cf886a84e333bc3e0425f9ca61fd2129c3ad0c3e168a05bc41b016d08260648208847308e458942518462387211cc51f1629086e58a8b1305922c1a101c03d054d072648a8c4a837708e411e821f040906be1188440815706bc0558c4682fb0f444a6417182e235020b2c165006f09742128989006d05ee1d08d851f09057e2ba8e63130d04e6274856a8227109468a822b10f61f5c479401d8226057c00e84270272174c725817d104638f472a81c1109a2084051817b0fb20f244158e6f0ab210c420786a107e20daa0bec01d0272174c725841903820fcc047826f04fa2e44144861882f700d4742858b1f3a19cc6914139803a04e4414817b10421744684882b034a1a4c35087c507de1a4468287eb187e208c2ac85ad09aa068c17787d8827338f400e81bb1c9630fc2e8820302fa20cc13d86431ce21f8c3e78505027207220bec4110542135c13887ed048e3d4c1c0868f0a0a33e42e38e510ade05f2101c83505fe080a0ddce3d003a05ec2e881bb05fe09ec101864305421f3c3f1816904c2127c73842038d26211a0ddc833105a20d4206855909ae09c42d6868f19f2171c2e48e510ade14140bec1bb0ff505ee20c8427109a10ec1ec8346803b00740bd8821104a07040be417b803a174c0bd81c1001e30fc047821b04060afc12f85850aea2f1a10dc01d0382086c74282bf04be142a10dc01d038205ec10d86370fa1086e2e981c1011e093c71e8e850f86162c13f8f3706da10f41a18539066d05ee0bd8825003a0704410817d8fb210743fc825f057e16ca0bdc01d02f60bac72a81c101461bdc30685ee82f700740e0800f02f620ec41a84690fc905ee00e8e3d0ba63a147ce8f651e1e348a00ec17d04f20074414882b02f630fc3f5816d07de1a4c410417b82fa0074415827910463954021c0a30ded00760be8279003a010c4238411187e05b43f8404382fa00740218c3f0542086c12387ec82db156c0a3c2470921010e61f87f304f2261c351861b075a1124401401d9c7a395401a80a3049e05f413c8251061e09c413080431a5205a40a38199090a34cc6c080c102f6094c0b6801c84e30a840d187da84a320e4423840d0ddd05f60be8829034617cc3ec417d82fa174413f800f087a09444be885f0122097c1384251801e162c3e1847d0ba209444958e590d8209c614684ee82fb003c71e85d10b161f0c138897d09ce05f4139859b1e1e252c28b828d10721f8c234883284e338f42c587c308fa174420b82510b4a3b5c27e827100e2133413a8e59051a16ba2c8c575197d158620b85d10875142e41a88410fca1074401421b89ae104474483810d1e142467c821a89df20cc3f1841d10010a362c2828d19ca136e2ba8602878b394c67d8f848437261c4174043861e010c10d883e80870c3c20884db04361f2c02184ee861f20d4420892d1075086e20889870c4e1a843e486510a15080e7a0830e82bf044c2b0820302be201c20c83f3100a358c213880905fe09ec73687d50a0a05a40cc82630fea394435086a50d4e18fc2f385f504360cd4085880b055a030c1e989028407057c20c83f30f82109c40385c108321734232825d1a2634c4433887b11e6164421d8f9d0a721a74339816482bf201c002815f1d0a204c208841904b2041405189870d421a4468287e7187e1bbc405415f8f8217a420b85cd0f82067c3ea800504ba34c443d867b02ee3e7479b80710aea035c0af8ba916de14bc06282030fe9057e2d2815f0b0a07fc1e246278d8a261a30cc7dd0c1b09ec416430f88220c3c68287bc8c0715dc3fe45ef8fb61f7449687de8ac3201c40886b1101112a64c38575079e1a8c2f284a88a17156468c4309834a1f0210dc40d05fe0c220f9c40d069106fe2858e708227203c31e8827043621140df87cd082207cc3ff8e510d421a4468287ef187e20dc2ac85ad09aa044a177c26102d2094c694411399ea08e408941f3849e06fc3e6841104be0bbc13587ef1a0a1a3c67c85c90a0a180c3f081690dd215840f9421b901e18f46a78c4d0c1d06fe124860d0fde156c2da868f0d2a1a6c2f78cf90c32086c3ff8213035206fc313421b84be1cc410d82311c8518f642188270d6220c231bc19f0fc918be2e98d5082df08cc0b78ed68c4b3dcc7d1460f8f9a067c3f0460d85de1ffc3628e508c0709ec41845ff8b7a210a2d7c5af0fc517ce2e8864c89eb0efc1e183591a5e3c4212dc25b09ea11dc2e143af875e3e4a2a9c1a30fa90a362858552828f05a40cc8d331a6a0a340a345e98b82201a2f0c91d055e246209cc1390dd1177e0b785ba8bb7344c5ad88668b83202432188128407098c1014161826e05822ddc2631b3104fe000813e8b67067c3e245af833e1f3a2cdc8670b4a093c12f82751ae23d920c5cba50316))) (q (ReplayFast.packedGroup 6 0x24c08b81258a26249a08bc51310ce029c051822b123e0ca44c3855d079a1a84351834909520c2c32885e5081a246415681c50b42246c1f28287096a0f5417b40df8086024c08b80df0b56175c21f812509d225b2092c4a902da09bc207841107ca117c4aa411784c6106411580b507c233a42a585d7046610e41fe838b16b2120c2b38d350331037e049841901be08ac05a83e10a96175c4bd807508720ff41c58967063a1ac44ae40df81be045c092897a822f037c08b81a510d9045e06f80930aba0f3408b81259a62024c01b812380860e4c5fa821f0246020c02e84ed1f020c341804123808604dc5fa886704ba1694131841907263b340b78ed7040e044c0ce812300e637f41ae840909ce0ee4215842d1c3e34cc1798e150601045e2eb8569199e12a40d340df8126010c6b1839304c63d5c6cb82088127024c08b88ed0af2037c02188fd049e3b046a78da31212245410883cd1039045e0498e9311f9037e0218e950501024e0218e950126091c2d580430ab6083406f88711db22564248840f12d600544a683cf06160abc4b140df811a10744ac409392f209740498923075a1874674865f074225aa049c093006e097467488671a62028c053855f0336020a049c0931eb207ac491409384b2010c131816902460a041428f57024a045a021c09301be2614021814b1d82395445180a302f61bdc453417b81be2614049804302963b04451887902f622720a5c09301be261444f804381be024c021814b1caa028c7608985037e261c37b86a711d617d47c241bf9caa028c760824f130a38c42e986f70346242a0a5c09301be010c7498ec1130a052c478817b1219052e06f84ef0087037c049814b0832261414682591ac2041402188f88297037c049898512020a344c2822b11f233bc47a846911ed037e04980df114a30fc46b88bf1d2605ec45740df812607cc0a58ec1037e133c71c83930b0a3c0c0f280df1dce3bdc06d41e599e608dc00b41bf837e24220a5c14b03c907ce749809311fa06ac04988fd002e3c620f2cedb11f906fe0bd88ec830325e433788fc829705ec49141479e0a136426b888281b7067c43040cd92b209ec4b14093837e03340c08ec1036a024c2d58569011e156c2e98bc4819b06fc0c080930b5606d40a381f3011e033406d81e5116d036e123855b092210441cd40cd87c2106405a834108a60ff45ac814b01b502ae2a58ce9016a02ac04180cd01ea012c12841f3828e142c2748092828f024c6778d61028e25540f2c41102d9051e049840f1ac206d42d5843f028d06fe0df81b501263b042d58393122a15a474985851e062f0c5af8253167506fe45f8093048e156c248840f12d6358478c418184ea0794049822d1d823954051843103e6024c72a80a31d8206fc42789871a5606020f9c1f3012510c637b88d883e733bc760824703e610c4467422d84ea079404983031ac208b445d427583ca09d4760809308ce068c0f9819f1119119e760824719de068c0f9898f0863156c20ec411092107ce0f98e5484eb07940498303083209646b081050146068c37b896c84a7011c5d3422d8832096408281f3814606fa0f2c0930b5601020dfc34f079a0792049c275049e3b0404985f1037e239446d85d31c6205ec45941bf84ea024c2f881bf011e093c2e98e3103e6094c20e81a91f0a08b44444253833e21920f9c24f0ba638c472a8ec1072633bc2c28d2301c6184c498893508d224e20dfcec1133e05ec7498940812709d476081bf084635246f48e1900fe029c00f81f3012610c447388db0aba094c25488b3119a03341f28816886309d40df81f3012633bc0d1819f1135024e2118e190ba2024a0f9c275037e33bc0f989a9034a22620f9cde9084638640538d4900fe007c6778ec1036a00dc0f988e311ae15d41e6855d04a6261c25488af0d46232410e85e507aa04f478685a083e7108c70c80a319de3b04271834907de10c40cf8886837f09d476084671caa028c27781bf11b607cc46941bf84ea119c2778e5501463b0426689a1132206fc4cb44cd879a1574745840d08921332277c5d11c99119e13a84671352068c47244679d82219c051846711a207cc46b44e3933a0694445446788ce068c4ca446790ce028c0f981a3133909d613a8cef09aa138c26e84671185138e13a8cef1e3d1356677830284eb138c13a88c30a763584233c19f10e909d6115858b1d0a173443d84d504ea22dc45d8467117109d613a839b833e21a213ac4ef081a0e6c13a458b90ce028c2afc95903e625aa271c4e31186068c4bd453b92ba25bc206839b12cd138e11588670146138a293ce051aa5138e27181a3116e07cc45d44e392b607cc4b64467869e119a0b9c17309c5050668e8292827f02cc10c8e2d000216ea09dc16904c6048c69d8141027e04ec0c144e39182142445c437584663762104c21f041202040668374890b107c7bf40d78092035a1f8c4931a4e007a199c3f10665032620780c8863302cc24242658632099219dc41f0675118e25684e28037169c00d42df85be118a1f1c3e31d9e3cc41aa85668a3f34b47354513842607aa20dc47d0acd094e2ae821304a50dc60688d0c8603087c0b040c98abe39cc6c783708157032405540b78836102418080b6837706ec2a885810a26065228bcbdb194e0e5c642450f82f2) (q (ReplayFast.packedGroup 6 0x2fc23585370bb902fe1158093071a344c05082a9002a003c2db894b0ad615941ac85490a7a039405f83cb0a7e0f0205fc015001e08ac049838d0ad6152407280a11296159429e8867008634c40bb8f371ae60f0c06880e3017d039604980a10456252c2b2853d071a15ac2a485b71a260aa443380a7008600dc6988015001e03bc072815b01ce020c02c83ae81cf05dc78f81cd017f3d645bf40a190ce029c1158093008634c412e8425002a003c05088f310f6252c66980a50956020c6d481130a722eaa050c093098e1772049c015001e02fc092809301ea039c07880eb0232107c770835319d2152c4a2802f0462120c0fb82a701420b041e14119824a03d40788093017e15a448a81190276333a07ac093002a003c0b780b5816a3b842a583d7128a11046f480f51c2201fc2494093824a02fc00a800f02f602d44a2829b06760f8c04982d10d91024e1ee80f501a2024a0bdc06902df02fc08c814a82db108c041801f06ea041a0a9c073010d050e438868912f1049600a800f0286054c0928165883e02d41a9854b07ae00bc272845d01ee033c041412582a6050c08c80bf008600540078569122a045c66b8f59129a03440318165024a167c667412581da0eac64d82c7197a31e40928e0a82cb045c0b28f5882a701a40a1c119017e0054007814307ae052e48a85691679050e08c80bf002a003c07c80fb01a202d47ac81168233176405fc14b0456050c1088119043e02fa0a5c1430456219c00a800f02a623cc43d847d029603b407080de82a734c46898867014e052c02e801f00e201cc021808302ee177407080ed0456050c01b825d084a169400a800f02a605b46db815c82db097421283c31e920e040b3c62b04dd054e00a800f02a60ec40b2c4e71e3d054e1e181ff02b9052e0218164828734c443380a71a2608ac021825d084a169400a800f07ba054c479887b1296334c19280a50956020c00f8177022601c40a180e301d60f0c17d82ad0a5e052a0a9c015001e0f7443380a71a2608ac0218d3104ba16942ee814301d604fc15682b70106007c0bb820700e20bec29a814b842223f44ac896304f60bfc45f833503da065c3248923025a186c2bb81e8828700540078069001b34c46898867014e003403983dd045610942d280f917c604fe17c836905ed04ee0be896a827321ec479825d084a010c00a800f064625144a58cd30aca029409783c31e6e35a2092c31d19b902fe4b5894d017e248a091c5651a72141a08cc8fd0aba25aa08bc5690391037e4a5856b0a920af41e140dd897a0b7417483c3128a2d242be856a817f0f4473a40539dce2eaa021c04304b222040218015001e014c1ed8245017d02366488c71058a3302029c08d0086100c00a800f10b2091411b805307e102360218403002a003c046808f02ce0fc411b8858819b033c076804d020a0fdc2c3408d802a003c1ee8cef00ba023c1a28aa880bf13841374053811e059a021c259002a003c02183db084e02fc6748cef0202033c046816900be014c0238f7507860efc20281f105d6110c250846319b202f61b5826e80bf02340218015001e109c20c83db087202fc067887d00be175c29a8143022e065c02c82ea815710e41f985d6811b0054007804304b233a420c8105084e0f6c21c805f011a21f429e83db011e02ac07580648157023c2b4843f0b122e12046c04300be106400a800f084e0f6c43f40658ad210fc559405f802a003c02180bf04b210640808cef19d2358c43e842707b63a1414b84fb0b4a004400a800f068e0c1425582b700be118c17b838d02a5010e00a800f008601942ec820d011a02ac7708915197a3bbc59e40ab84b215a405e8485128a139403e81f7090612ac2a683f0812723f44bc895912461044724406580860de447e895912c60bfc14084df050a155473681190a0a3d5c7ac8923035215dc2e386a10c2e219c05181c2808733bc06688be802b005412a80430982019400a8985036a010c0c08e3906323b6c4ac88711246156424f85b480cb019400a898504aa010c1c98169027e133c03e8f030b0a17645e38cfd167d0196337801580863a54049806519de005442b80df01ba24044c386a10d4e1a442fa8e6b11f206947c288ff015623a206fc01500ca024c677822b1a62137401b88f90aea171c351865b0742048c4744065802a037c092801504560192092c90111ea23dc321885681bf00546b0806591ea23dc49688f8803715a421f8b9919060d045a88065161d005600a8e950085005606f801b024a261c0b686a3081e104430d83ad123e246c00a89190bc212ba092c09301be006c2ba83930b0a049420c825d1d0a13742e68ecd178d02ae1f080b5083202aa08bc2591ac601f409d401b822e010c04980df04c6006c20c898702da1a941f784110bce052c05a83e1015604e44a9414b930e1a942f3816d081e0fbc4af81399dd23ad413740ab88a602ac1fe8d56822f010c04980df04c6006c4c386a30d4e196c2fa8117016a0f8408580c3043e03da08bc57504c60e4c4b7843f079a1fa440e80c3042204dc27381bb1d79006e20c825d04563a1426e85cd02de006c479813910f5037e2ba80930726037c2c281170b56175c20c855b19ce15a405a83e11ac2152c03a843919a20ff41e7838b04de0c741718f9d1e6e3ce208bc0df0aea) (ReplayFast.packedGroup 6 0x10241d38577007e2c7208bc053001e15ec0ef80d9022d03ce02981df01e6003c06c857b022f03142c28bda81e7045c00e8cef0f9e014c2138b8301e620e40508846822f014c0ef801d08320704259808f001e03640628b6a80a70074677824f00a61cc43df4053834a093c029801d19de070431787bf033e1f4a029c731100100fe2248117007e0ca402987fa822f0b0c72a8e3d006a3e8c035804d003a106469184b3068205646fa8170807f0b0c72a8e3d006a3e8c035804d003a33bc009804b049e069c3e78577033e1f8c1308e590c7609ac08c8435007e056408b41a7803a33bc0d38053803a33bc1618e551c7a00d403580530346069400787bb07a618ec08841a7906604a60d287c681bb0c4c6bc40b581ba029609482231a7e05940208255099e02cc0948223046e07641b682611dce05940528f37187e3c847c380b51ace06c413781a9034e15dc5c741a9825209840528521027602d412a80b3044608dc0ec85551d62102c72f85b0825302cc75881650251069e4428289111501662588059084e35520cec4b904dd066e11c82fb04dd066619e848c8303105c0b2417d855e09ba0bdcd6d1c4e3c246aa41779bc63be4708417197122e4c1638ba082df0be410d826e80bf0bd402f41658b5604ec290866f0b4a203c433816504c2182c0e38d170b7905963f085ab034604ea0aec28904dd051e6a3800c81e717443118560819b177c7b340a9854e33fc152407d88063b041268043002a19bc05984cf0446003c03e80a90926007c22c80f306a2033209dc1390276051c0a5c01d1d92203a0a3c13b027217c408941438286067c430821310b5050e4578213114904fe0f38b66827725e442282271b56239400b819f113101e603c82428273210c09c82270226083209cc13911c636ac4bb4139802e02aa097c23d1e5104a640780170846050a052c219014904966fd8d331c2a04ac0ae4123888e367a08ec2bf1b9904660c98171032d045e6428cad058e3192089c66f0019040616d8dec81eb0fdc19840ed882e096a075c3f91c35039e1fc8e0c81cb13ac43e40e386a60d6c06040df884e0f6c1c240538aea014a06ec2231a45036e0a3888e817f0d3c78e8657073d02ae0d180aa816b036c45740ab833e225a052c1ab002a02cc12a8c3f0cde003c7168f2101a2082c0a480f28143092413b409392261064052885d0fe202ac488842707b610e447f85d10126245c48580a10492147a055c0150fe1029602187f0814315dc4778e930fe1024e76088fe811b005400740818a6634e2029c509055e0f3c029406592f2204c031c4191a2a0032029c5cb0d461a9432d85e706660e7a011c5a70b52008a00bc043002a089400b80b3001e06b4267810100fa0204249805d01e500be20c8eb080370a5477185b7071100360298419002a003c21383db00ca024c0508453001a0d4c01784e4801b003421f805301260054007842707b60284229827d001a15a420c887d087214f429080650086006c0758ceb00c636cc1378bb316c62ebc5c684b71c2d006e2b4803704de1a64046801b05920b1c6354065802a003c0298093016a0f6c21384190872019443e80430142114c29e85351d9a09f4047822f046606546db80bc814300540078053001a0f6c213841910fd019600a800f012602d40068064812700340298015001e0f6c2138419015500de05280be801b014c433800d01d608ac6988419002a003c213887d0086029c1ed846501260c7c041868708d63dd4025894b0a2a00da049c05310ce0034070825d1a62106400a800f084e169443e80431a262efc204835907b611940bb8ed700e2024c29380a1068d02fe2b68c3d1882165c66a40a58aaa19a461e8cc30b3a310a050c2d709e9024e0218015001e014c21383db08ca219c00680e102ee34c42d2825d083221f476b80710142074c1a380430cea005400783db083221f416b8d6b012502860218015001e014c21383db08ca219c00680e102ee34c42d2825d08323b5c038822b1296334c050834710f9028600a800f07b6106443e804305ae1454049c3c303fe00de0cb8302801b00540078053084e10642d2887d008634c46898bbf08120d6443383db08ca08ac12e800d071a15ac0e9831f02ee19d42b282d506e20bac0718aab15461674559400d80a634c420c825d00860054007887d001a074c18f83db02ee2aac5598599155900360298867001a038c1158419002a003c21383db08ca10e42db894b19a600dc10f82eb03ba1454555826f07a22abc558852512d900de029822b002a003c21384190b4a21f40218d311a262efc20483590ad60f6c21c85b704ba008401b846505860fa409f8d3302ee0ec45528aaf153e2ab42478128801b014c20c8015001e109c43e83db08ca03e400683cb068d014e0218015001e024c02980a1014a02fc7708945023a0ba434686c902c902fe0ac8569122a045c7ac80d11e3e0fb47a2806f16c1029604980530bb2028600a800f10ce34c411580ed01c20284034813881430e34050853708d6037406f40a1871a01a40914053802a003c02980a5014202d40a540a58142024c263817e81431764029c09300860054007842504ba219c698822b014202fc479887b1296334c2b280a5025e14e429581771e6e35cc02980ef01c60f0a029c053120a3d6461c40bf8126)))) (q (q (ReplayFast.packedGroup 6 0x11e40ac802908ee2c0410f853315f2163c581415d88ee11e40778011028210d41a6802902b22be458084470886163c2c08b02828311d423c815900522bf426284c30272149418b8afe81df00a40ac8479160901ce0a7815915bd00a60ac847b08ea11dc230802915a22c3c586802b0c221804318807316120d8404b829280e70564014801100e610d4588407382ea0042014c011029e056426184c5027e00a40a08ae3069605640a78011086a2ba2014c62d0bf200a4008815908f611d426184c5088a118404b815d00563ab4308811f05260c6c59181b5153a0d7c07781111ece00d403983e707d6106400f84291de105760ac8ad715aa057418b8ad882bb149409c843515b9050626284c308f60564022813f0052146c7048b5d031218d456c802b0022056423a84c3098a118431a8b25165e03bc30886010c62025c149835f07d610d459c4029829e056423d847508ee130c0ae802902822b6c5878ae7166218e46cd85f90a3638245ae81890c6a2cda0aecabd15722adc5608045005618e42fc851b1c122d740c48635158505060a083650022056423d8475098613145688b0d037a05e4240812082830d94014814f02b211ec2618461012e0a4c31686330a36178c2388acd008a38245ae81890c6a2b6204bc4c50022130c240407d808a0aca008c14f02b211ec23c847509860e440d18011162e18e42fc851b02b900460ac847915ee004416c8011028211ec0ac847903460e4423a8477162e2c6c55f8ac70c7206f41b28096802311ec0ac847903460e4423a84770986118457b8b1b162e2c4c31c83610c0218c41498307002201f400e41c995ee2c1c09f8b12828303bc00e81c908f6056423c81a3029e130c0e6830706be118457b814102bb2c1c570815d1c12062431a41cd88f211d419580ef098a0fac26181d2839303bc23c8475098a07241fc837b039a38841f541c981de11ec0ac847903460e4423a84c3098a0724183832b039e074e042803f0141073e077846102720fac1af81a51b161804318829315ed07262628027098a111422181c8839b03bc00e4175898613141a540db876217da008c307029e056423d8475098613141a3839101b605d40d98ead0bf2146c20c8011062e0572008c44508861aa46b4842700220c141d4843683931aa46b48fab075105765838ae11aea2c6206dc47b060e0d1c1c8847908ea11dc58b838d02ba05e418380db069a023400e41c78866126a0e2cb0d027e2c8a0cac20304d2110c0ca80111ad107065958b0d02e22c8a0d6cb2315fa069c595407980f210220d4cb0d164604fc57e41a3872200ac57b4195888a0a7c18241938b5604ec1408195032611342ff4195832621ec05585cf117d04ee290813a8327059402187e102ca010c1bc801c82d300fc0b187ff078a20f20b1c0dd049e3d3430741498a923d7a092c125028b00740a1ccef0141049601f813881ef09840b4824d04d903c618882688197154c40840b9845e377a05bc33f0686029400e40b39ed63cea053c0a5101d028618488108113145c1878399072a2f4a040c08101120e641ce8b9481132db45b4408197362ec41cb8b6e80ab2cb40d38b0480772ca45968171162100c605280b50062395471e808d014e02c40378494806300c411380b50076054407c80551b563c5a01dc031014a089c239824f1caa26140588043110235f40ad806901c202040508329034a068c4244031802e089c01d816300d200c4052827308e60224130863b110208cc0ca812503250226113803b02c601a402e80310166000405282730ba202d405c80f70112023c5da8585076a3c9421380cb016e06b2044c037064217ec2c283b5085a10cc28880888173089c05980b50d3a023c2fd403b8166089c05280b5029203e407d80550076093c4c2804311020a8409540b3844e36ac052822704e617440a28f1b01663e1c15f8cf3049602e477540b3844e02d401b40a580fa1484078813b0b5602940d481c11d8202cc0a141c19d2a06a203ec1a900fa0712078ce93035102960d48e930a4204ec2d581a900fa3b041278e29014a22040a140b5816a0f7404640b580c6070403e824f016a220405540b580c607040e38ec100fa148409d85ab01e2050c71c80b48287089c03e89150ad2050c5798b851eee2d2a078c24f1d8209846d18cf301e203bc48a8569163638a41a241c79d26018a0e2ce95015507061ed808c80c7018c0d4407380e607020d4c017035200320e1c5510b0102ae09c80ab034a214a0e0c313060906fe19e801c8377001c154401588320054463800e83630b5c1688362835b104c33540e5884e03d40e780e4835338e405241a7859609ba0ccc28b04dd06061e7826e82e30b241374147858e09ba09fc2c504dd03961ed80e482533b0c0a3409f876a027a08cc18104ad045e6f686a9033503ce23c820281bb33bc00e40a1814203745b781e1170d03760f1813e81432d945bd405389a2102201fc05301e6007401f833d004e0d0408b8e3d063e1f0c4238cef0f9e014c21380dd014220e208bc01d19de04a42848e3d003a00fc19e826f19de395401a8bbf00a6106401385c50d4a179c19c800f084e3bc406e80c10346069431d87ba807f014c20c803f086e109c079c3c5001d00fe00e80f319de04a408b8419003a0664013842701e6014c137869305fa) (q (ReplayFast.packedGroup 6 0x4d6310802882673954014412d9f5200a2094c9850051049e43e8028824338ec014411f9c7a00a208dc7f7005101d603a8028823333ac0144113970600a2086c4270051041e2158028820b10a401440f787a600a2077c3e1005103b61ef802881d30f6c01440e587b200a2071c413005103862e68028817b174c01440b9868200a2059c33d005102ae21e8028814f10ec01440a5887200a204dc4350051025e2178028812710b4014406f883200a202ec4170051014e20a8028809314a465740438e7600a2000c029080a0fec200840700fe10e425d801d005210041fd807f0872101c20284bb038e02dc0008105020e025c11d85a504822614674805300dd0006014809707f61004203840500fe10e40e380b7097616940008043036618a407b40438052169420083fb0125000601483fb080e1014200807f0872071c05b85a50bae00a41fd807f0802101c2028439038e04140838035011e02dc024809709760004120823b0b4a060c6f7822108922d6c02e8043001d025e11d8d3f0052169420083fb00fe024e21c8407080a071c05b85d681033cf4151407f805210d400a81bf004d01e6734802880ef0bdc05e40739ac600a2038c38300530294014406d883e02e4720806d020901060048007005a0a72014c041108a00744078cef02c638a43e687ff01460924307802904c2084467a87ef0ab61852020c14b0081007e1278ec1003d01060bf80410bb901be79b808d006a008c0b580e10165010602085d4805334fc130860e804715a45df8ed709fe0d1c038816b081208fc0008029077a0b5415a82cd0912008a014c53308c6008c2c1854f005101765ad80c101c6026c1e081b70051010602085ab00ba04ec0bf405d8082005401f40438b0a020416b82d5039501062e885cf0272010c0c48261032621640d28040808717442e781650156010c06e401f9a9238a4333807f01322d6c00f80cf0119014e10e85d6801b0294037805301a20f6c2198073043e121c28e898506b600340948215068e0174041407387b60dc2037c0151ef2029a02ac0551651014e0298e79014e3de4029c05307b601bc10e80a680df014c1ed8e87014d014e1b88e9300a6044c2ec405381a20392001c0031a7101465eb8399193901264c28042808f04f41074041803a1f3427b84f3008101161f283d907be01141f284dd003901160228169000a03744c386a10d22204c78e87c0808b05a4405402b80063852014c07900a50096188803d04d23e3a008c4c90007000c23d847508ee130c262801107220094014815116362c5c57781b9062e2c64292809302323e7c67a85d68053004423a84c5088600a401581dd174500ae001801108ea00a46188477196611ec1c8847918be00ac2f585f90a36303c2618c7f008a38245ae8046805311ec0088391000611e423a847709861314221846102b60af469980290312023c0c5402982f200a42fc851b00922fec7048c26809305e401485fd0cfa17e428d80491c12320c64081b90a4a32ac5c98093169a0c1c17681da809330046098c05182204fc0dc8525181a2de404980b5024e3e8a014c0290236318c6114047831218d46584025802200940a88b1e804b004400184c3098a0092014c02b1d5a143c2f581791965009623d839108f211dc2308c67182a3514015811f0bf2146c23b8cbd08ea32dc23d8391021a110c23083171976125c26583671756151c0ee8cbf190e3e9c2994011804a004455a8011004a01cc0a88b7c8023009403984c509860d1c183834b000611ec23c847708c2004455084351b6e2aac04b8aa4804b01cc26184c506960d1c20a8307000611ec23c847508ee110c23081dd00de00a40748025086a011c03b8af1038a2b8c1738ad516122c9408681b902f2184426581210bf2155c09940258986131423c8475009201cc57484c3098a0d2c23a8479068e1054028802481d301cc23c80e91806054458240e98052130c262834b08f210d40088af88053131423b84790792110c0ee80ed098611d40018029002203a403b401182a20042014c347069610540148b0481db110c26281dd00e6130c1a38307000611ec23c847708c204fc04b815117f2167460440978792025c03b40e98b3a2baa04bc13f06c22b445f88aec80ef025c593406f80ee01bc19740c781d2002c5e64097960204fc5874073825a130c262800308f611e423a8443002204b40ad82bd062e01245ce8bbb16ea2f040bc85250c0901261a58347082a00a2008c443098a000c23d815b057a130c1a58347086a10b4039801100ba012404b8ddd0a660bac040800e812f130c0a14011898613141a58073000611ec0ad8347062e065c008824f098a1cc40188176802300441814073800611ec0ad8047898613141a58347082a11e423a8029808e00966d48d6f065d004607685d68007009400880030576056423d847508ee130c262846115662a7c557802b0c2218043188ab5012e0d2c149843506c22aaa012c01100060aec0ac84791549000e00184790052056457a400381de130c23b847508f211ec008802900e605642308acf16022bf40bc8141086a2be40ae8175004a181c169811b036a00fc0014025808a38245ae81890c6a2bfa001c49d008a08a40ef81350c0e182416985ed08e2362c55d802500062d6c0638ac482eb03bc0088141086a) (ReplayFast.packedGroup 6 0x5408680050046007404483f507fa062c167838907fe04f4100813a8047043425f84c70572022200ac01d021a03640fa81ef03fa005401280050046041c0828590804b043425180588047005408680d903f2013c0388019803200ac04981970045006605580b7062e065c04d4015821a007400c8015052a38dc0b7800f816e003a00cc107020a2c7a00ac10d07ea0ff41c5805700ed0036026800d072e018c668400b821a0fd40058e1f01ae006404e4013879a02fa008c0b702b5003e04980388007005c001800f002600443128bb6802302dc00840138006005c0ac800f016e09cc0a2400f800e000c05580eb002e00740298457064e0574016810100a201bc0a88fa31ba2068402587d4800f0054003800300663e8c5d54007802a000c0198fa300d600dc05b811b063a047c090822f04663aac04d400380062c7c04b80070886003c0128681020500460ce8124801f000c58f80b5001e12d4021400f963e000c05a80b7000e01340928b2d03160c5c2528ae9162202e459c8509001d001e0018b1f012e02dc05a8027002200ec0528347057235a407b812d0026001c1898d10808702dc092819d165900ee58f8003006f041405a802700860072007c39d03ce00da001cb1f1652000c007803b00aa009c054400f80062cfc2c98b2c800701a405b807d0102003c031800319a1020605b817880fb01a405b804d072e05e4007406f800205a2034c0b7031605e4001800d001d01365ee80b700de02cc0268be100d2062c5eb406995960ab40268be117ba01bc05980b700fa000405a800300d101f60268be100de2f740ac80b3016e0c5c1398be5012a05ca026cbdd00de02cc507807d17be02d4082804d17ae051c0218bd0809b01f45ef80b517ba01bc0598acb009a3be45a3407d97ba01bc05981a702e22f445eb8acb0afe060c148406f802e0072034cbd717ce0f0c0028063873a0e545ef405f815600e40d18ded00a9012e037804a80af015c345404182d201040ab801d0142032c12c80851aed010e18e8121023209540788264807300e4020811b063a0014404817d16a500e602f80b507ce009c020837f06e6001401c8107008500e66f083150071017e05a83e7004e0104082837f06e6114401c4041808202dc04681690289010609f80b507ce017c03180411f45018e5c48b93028e2e82028c13f016a05a40028043990e05f440440379b96370c03e403581ce05f4007403182fa039a011c08f1551007e17981c8802f0004031400d80a2323a000c08d025200340a9800101d205e40bf80f5003e0d1a000c00d01be03a400080e30252044c1a982d505c202040218549027100060a980690062000410e822302ca037c074810d00de047c1278175002a005c1338022806302c4099400182a6059406f8001002e13fa000c017001a0594074806901f600041ac82ef023e054c01a808701fa042444080908003058c074806901f60004086811f006a2efc07f400d801a01a401b821d006100de094809901d203e407d800101be04342b4811f02ea005c0588bbf01fe027c01b409981a203a407c80cf01f6026422d40d1928a03a407c80d101f60e1c01b83b516b200f429982aa80030fec000812681cf054c01f8808817302940018b3e800308d4000404b832e012c6f18ef9020502de0a980b90039022e05b81530232007402280e70ac604447b3808b168101ee0a9801d008a0502039c153000a131c11480b7024201cc6988231045e08cc0af852d09a60614076813501ce158c0478e9102ee01ec02c829d00c205ba0c2c153024208cc11484d3023202dc2918b4082bf34c410880b701560f24076843f02bd05de7488ea10b01016602c8d5500ae083a077c0ef030d054e00a80bd00c504c62c284a70b021544102411580de02f40ae40ef86aa15245ab409d8a02021c08c409b8172135204ac1510c4a065a01cc0e31bc21404204803902a501fe2ba880c80533e3c01c81928013002458b402580fe025c0828b33007a0dfc18e831105be00a42238095013a03a41ae4009813600240d481c1192a26fc08c802501262cd2012c02501e5025601e809d1a2100260048287012a06b458b809b81362cd206dc06f014d00260048b2b012b128c0ee8aae80132bf44df80ef16462c5c0c28b3118ea2b0400480530622036c6db809515ca06941c9810d08120ecc2108ac88013120c08a82a70012001c245813102ed02a61db80db095a17dc0ca8d69000e02a206dc0530622036a0d2c00f1c6e0e64564418581de166459140ef81de06141d2810d137e0c5454e418583460df40c28b30832b06546c14185968a06120d1cd6d0572110c0dd40ef803a03bc074844a832700f408c418b89460042052cb11165a051c58240298052102403f80a48313140405784f082eb058c046413f827e05d20c1c069001b00340188062827f060c62e813f18f9060e0ba8171034e313a0bfc10d0022000c2c641798022000c2834177821a0dda0bacc5b18f6051c64f4029838e00a2022c045005105ae0d88028802b0054014405980b200a20b2c38f005100fe01f8028815302a40144163893200a20aec6650051037e06f802882b736c401440eb81d600a207ac0f50051039e0738028805f00bc014414b89ba00a20a1c62f005105062298028827b11bc014413b88be00a209cc34d0051))) (q (ReplayFast.packedGroup 5 0x2e073810d0016131c0be86a903022e52005c10d176a17ec091867102390026003810d011e013c00580091d320032004c007011e003c0c88009016e3dcc6c0818d031e0a3c086800b07ea344426d8ecb03aa30da007c00b021a013c00380050416136c2e386a70bea3e143fa400d821a001440888090a12206c3fa400b821a013c7b9808f000e16140918263001600345aa81af1dfe070c2508f57025605847958120801b04342c28137011d002e047810d0b0a098c0c881308013043448284d3009e04ba003c10d000e00241f3800b001a02dc00781a3022d003e08683e7003a140c007815919fa059a007c01f005205ba006c10d000e0f9c03a85d7068e017c0018159029e013c00c400b821a0d5c005800d0126045c020801e801b002c05586230235002e05b80e101550026003814500120384787827f0cf5002606e80070012051405b84c7021a0034083800b03ae05bc28c832508fe0aac03080ad00e5002e003800a801b051405b8045015500260038009001a043406c81fd009e085c2b4843f00fe2f0a006cf0b0bb5002600383ff07ea00740598299064e0cb40428009001a175c433825d1e1611ac01080c10452052469a8d811a4a032a006c107000e131c070806702de002e156810d000a204c03f87c10026202a004c01d01660fd41ff832701560b942a183f507fe02cc19380ab05ca01240924007821a00141ff83f5000e00340a6800f00120054263806100360f1c0bd85410016062461f82290046361c0454023821a01b46de8dfd0111006e0068007002a003c00480ab00c2131c070801b00ce0bc200dc10d07ea0ff42bf816b1aaa0e2422781d108350056004800f07ea0ff400683ff015601d400d801c80130024007c007021a05646f6800f000e00340868ded02b218940b3400d800e043408380ed018e000a003c015000e041c0768002800f0054003809300060024003c00d000e066c015816f021a0ac4002818105050036003810d001a05bc0cd802b0bed003608683f507fa00342fb84ad059a37341c4400d821a02dc049800700720026059801c800f005408683f507fa001c05b800d0012384c25085b90711003605b82d503150026049810d001a0012003c10d00460eec00280150112043401183bb003e023c00a80050b0a12840ef81fb02aa16042a28025098e00c400385370a6200241c88c81180a11b41b74025821a12842c084550b0a07ec7098479000a365c69c8f55052a13f423585d7066d008e08683f507fa008c0918e130712009469c802b852a0072012c10d004603bc1fe83f51c260e2401e858503f6005426385f701e6016c057816c8047) (q (ReplayFast.packedGroup 3 0x17242b785710ae6001c05180d300f204640418231045e035402340078286054c05b800701920664073819f0a1a1f5408781371825002e005800d816e001c0a981150fe9002e05b80e5004e044c0a18217035602ec12a802f0016054c06e8594801706ac10b8153026e033427c8b54801302f406d40078006001c05e80b701b5001e00181df000a054c00e807b028215dc1e4800704f200d412f86a30cb603141d14007800a054c409801d016e044c4058e510d421a4478e8270800b000c05b805d01c2029a001c003021a01ba001c10d011a05140048007021a001400e814b130e1a9c2fa810b0186002c08380450005) (ReplayFast.packedGroup 2 0x2e000406e800301410006000803e8007000c05b800902a60074001800500ca002c1e4800704f2054c677807b0f8200d41f38249187e1f9c2ad830b0921002e0018010800f000c05b815b016e044c0028153079203940058569001a050c032843f003a202c06e87e70f8239cc3478cf90b8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22601 : (runProg 6 (evenMask 217) (s22601,get4 s22601 0) p22601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u4 := (R u24 (R u16 (R u8 Z370 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s22601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4998 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1404,Z6260,Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z7589 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨(R u78 Z290 78),Z5471,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6656,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7772 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5606 u32 32),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u109 Z1906 109),(R Z6845 u4 4),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2785,Z4394⟩,⟨⟨(R Z1142 u88 88),(R Z5769 u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,(R Z7121 u7 7),Z2178,Z2178⟩,(R (R Z3046 u124 124) u127 127),Z4608⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5021 u12 12) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1450 84),Z6412,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2363 109),Z7688,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3585⟩,⟨⟨(R Z455 u77 77),Z5511,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1756,(R (R Z6735 u4 4) u7 7),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7798 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3882⟩,⟨⟨Z908,(R Z5657 u32 32),Z908,Z908⟩,⟨Z1967,(R Z6863 u4 4),Z1967,Z1967⟩,Z2840,(R Z4470 u32 32)⟩,⟨⟨(R u24 Z1205 24),Z5848,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2212 u47 47),(R (R Z7146 u7 7) u40 40),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R u60 Z3073 60) u64 64),Z4667⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5045 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1497 93),Z6528,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z7720,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨Z509,(R Z5538 u32 32),Z509,Z509⟩,⟨(R Z1817 u103 103),(R Z6759 u4 4),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2664 84),Z7820,(R u84 Z2664 84),(R u84 Z2664 84)⟩,(R Z4100 u12 12)⟩,⟨⟨Z980,(R Z5700 u48 48),Z980,Z980⟩,⟨Z2070,(R (R (R Z6893 u6 6) u7 7) u40 40),Z2070,Z2070⟩,(R Z2889 u88 88),(R Z4526 u32 32)⟩,⟨⟨Z1330,(R Z6016 u4 4),Z1330,Z1330⟩,⟨Z2238,(R (R Z7169 u7 7) u64 64),Z2238,Z2238⟩,Z3208,(R (R Z4955 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5449 u48 48),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1581 93),Z6592,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z7744 u40 40),Z2522,Z2522⟩,Z3733⟩,⟨⟨Z593,Z5575,Z593,Z593⟩,⟨Z1856,(R (R Z6810 u4 4) u40 40),Z1856,Z1856⟩,⟨Z2762,(R Z7848 u64 64),Z2762,Z2762⟩,(R Z4350 u48 48)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5726 u32 32) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2150,(R (R Z7035 u6 6) u64 64),Z2150,Z2150⟩,Z2978,(R Z4559 u103 103)⟩,⟨⟨Z1368,(R (R Z6140 u7 7) u40 40),Z1368,Z1368⟩,⟨Z2281,(R Z7387 u64 64),Z2281,Z2281⟩,Z3325,(R (R Z4974 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5004 u12 12) u32 32) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1409,Z6280,Z1409,Z1409⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7602,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3503⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5486 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1723,(R Z6672 u64 64),Z1723,Z1723⟩,⟨Z2574,Z7776,Z2574,Z2574⟩,Z3864⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5633 u48 48),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z6849 u4 4),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u63 Z2795 63),Z4408⟩,⟨⟨Z1148,(R Z5781 u48 48),Z1148,Z1148⟩,⟨Z2183,(R (R Z7129 u7 7) u40 40),Z2183,Z2183⟩,(R (R Z3050 u124 124) u127 127),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5025 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1462 u124 124),Z6428,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2466,Z7698,Z2466,Z2466⟩,Z3613⟩,⟨⟨Z488,(R Z5521 u32 32),Z488,Z488⟩,⟨Z1762,(R (R (R Z6740 u4 4) u7 7) u40 40),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z7802 u40 40) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3886⟩,⟨⟨(R u84 Z924 84),Z5666,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1972,(R (R Z6868 u4 4) u64 64),Z1972,Z1972⟩,(R u24 Z2853 24),(R Z4494 u48 48)⟩,⟨⟨(R u29 Z1255 29),(R Z5864 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,(R (R Z7150 u7 7) u40 40),Z2220,Z2220⟩,(R u109 (R u93 Z3151 93) 109),(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5419,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1509 29),Z6544,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z7730,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩,⟨⟨Z541,(R Z5546 u48 48),Z541,Z541⟩,⟨Z1826,(R Z6774 u4 4),Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R Z7826 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z4108 u12 12)⟩,⟨⟨(R u84 Z1018 84),(R Z5710 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6951 u6 6) u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u113 Z2921 113),(R Z4531 u32 32)⟩,⟨⟨Z1337,(R Z6048 u6 6),Z1337,Z1337⟩,⟨Z2242,(R Z7257 u40 40),Z2242,Z2242⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z4959 u12 12)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5455 u32 32),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1645,(R Z6608 u40 40),Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z7750,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩,⟨⟨Z600,(R Z5587 u32 32),Z600,Z600⟩,⟨Z1860,(R (R Z6817 u4 4) u64 64),Z1860,Z1860⟩,Z2771,Z4356⟩,⟨⟨(R u93 Z1070 93),(R Z5732 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2158,(R Z7059 u7 7),Z2158,Z2158⟩,(R Z2995 u124 124),(R Z4572 u48 48)⟩,⟨⟨(R Z1382 u31 31),(R (R Z6168 u7 7) u64 64),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R Z2293 u124 124),(R Z7500 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3341,(R Z4981 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5008 u12 12) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1413,Z6360,Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z7608 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3546⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5494 u48 48),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1736,Z6692,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z7784,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5639,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1951,(R (R Z6855 u4 4) u64 64),Z1951,Z1951⟩,Z2817,(R Z4427 u32 32)⟩,⟨⟨Z1193,Z5800,Z1193,Z1193⟩,⟨Z2188,(R (R Z7136 u7 7) u64 64),Z2188,Z2188⟩,(R u60 Z3056 60),(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5031 u12 12) u48 48) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1485 93),Z6496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,(R Z7707 u40 40),Z2473,Z2473⟩,Z3639⟩,⟨⟨(R u78 Z496 78),Z5528,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1789,(R (R Z6744 u4 4) u7 7),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z7808 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4076 u12 12)⟩,⟨⟨(R Z958 u20 20),Z5678,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1976,(R Z6875 u4 4),Z1976,Z1976⟩,Z2871,(R Z4514 u32 32)⟩,⟨⟨(R u93 Z1293 93),(R Z5980 u4 4),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z7156 u7 7),Z2229,Z2229⟩,(R (R Z3181 u61 61) u64 64),(R Z4703 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5425,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1530 93),Z6560,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z7734,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨Z548,(R Z5554 u48 48),Z548,Z548⟩,⟨Z1848,(R Z6797 u4 4),Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R Z7832 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4315⟩,⟨⟨(R u84 Z1025 84),(R Z5715 u32 32),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z2090 45),(R Z7006 u6 6),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2934 113),(R (R Z4536 u32 32) u48 48)⟩,⟨⟨Z1349,(R Z6076 u6 6),Z1349,Z1349⟩,⟨(R u60 Z2256 60),(R Z7361 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3306,(R Z4964 u12 12)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5459 u32 32) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6624 u40 40),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7756,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3773⟩,⟨⟨Z611,Z5596,Z611,Z611⟩,⟨Z1865,(R Z6832 u4 4),Z1865,Z1865⟩,Z2775,Z4370⟩,⟨⟨(R u93 Z1083 93),(R (R Z5738 u32 32) u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2162,(R (R Z7087 u7 7) u40 40),Z2162,Z2162⟩,(R u63 (R u60 Z3000 60) 63),(R Z4591 u103 103)⟩,⟨⟨Z1390,Z6196,Z1390,Z1390⟩,⟨(R u45 Z2306 45),(R Z7538 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3462,(R Z4987 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5014 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1442,Z6392,Z1442,Z1442⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7617 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3566⟩,⟨⟨(R u65 Z434 65),(R Z5501 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1751,(R Z6708 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R Z7793 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3878⟩,⟨⟨Z883,(R Z5653 u32 32),Z883,Z883⟩,⟨Z1961,(R (R Z6859 u4 4) u40 40),Z1961,Z1961⟩,(R Z2836 u103 103),(R Z4451 u48 48)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5823 u48 48) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(R Z7142 u7 7),Z2199,Z2199⟩,(R u60 Z3066 60),(R Z4655 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5038 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1490 93),Z6512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R (R Z7711 u40 40) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3649⟩,⟨⟨Z501,(R (R Z5534 u32 32) u103 103),Z501,Z501⟩,⟨(R Z1812 u103 103),(R Z6751 u4 4),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2645 60),(R Z7813 u40 40),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4087 u12 12)⟩,⟨⟨(R u84 Z968 84),Z5691,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z2002 u7 7) u40 40) u47 47),(R (R Z6880 u4 4) u64 64),(R (R (R Z2002 u7 7) u40 40) u47 47),(R (R (R Z2002 u7 7) u40 40) u47 47)⟩,Z2878,(R Z4519 u32 32)⟩,⟨⟨Z1322,(R (R Z6000 u4 4) u40 40),Z1322,Z1322⟩,⟨Z2233,(R Z7165 u7 7),Z2233,Z2233⟩,Z3197,Z4716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5433,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6576,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2517 113),(R Z7740 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩,⟨⟨(R Z561 u79 79),Z5568,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1852,(R Z6802 u4 4),Z1852,Z1852⟩,⟨Z2749,Z7844,Z2749,Z2749⟩,Z4334⟩,⟨⟨(R u84 Z1035 84),(R (R Z5720 u32 32) u48 48),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z2121 109),(R (R Z7011 u6 6) u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2958 60),(R Z4546 u32 32)⟩,⟨⟨Z1356,(R Z6108 u7 7),Z1356,Z1356⟩,⟨Z2273,(R Z7370 u40 40),Z2273,Z2273⟩,(R (R Z3313 u124 124) u127 127),(R Z4970 u12 12)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7767 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3795⟩,⟨⟨(R Z616 u80 80),(R Z5601 u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1869,(R Z6841 u4 4),Z1869,Z1869⟩,Z2781,(R Z4378 u32 32)⟩,⟨⟨(R u24 Z1108 24),(R (R Z5745 u32 32) u48 48),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2171,(R (R Z7099 u7 7) u40 40),Z2171,Z2171⟩,(R u60 Z3009 60),(R Z4603 u48 48)⟩,⟨⟨Z1394,(R Z6232 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z7579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488,(R Z4993 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5000 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1406,(R Z6264 u40 40),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z7596 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R u78 Z291 78),Z5474,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7773 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5612 u48 48),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u109 Z1917 109),(R Z6846 u4 4),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2786,(R Z4402 u48 48)⟩,⟨⟨(R Z1143 u88 88),Z5770,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2179,(R Z7122 u7 7),Z2179,Z2179⟩,(R (R Z3047 u124 124) u127 127),Z4614⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5022 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1451,Z6416,Z1451,Z1451⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7689 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3589⟩,⟨⟨Z459,Z5514,Z459,Z459⟩,⟨Z1759,(R (R Z6737 u4 4) u7 7),Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R Z7799 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3883⟩,⟨⟨(R u84 Z920 84),(R (R Z5658 u32 32) u48 48),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1968,(R Z6864 u4 4),Z1968,Z1968⟩,Z2841,Z4476⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R Z5853 u48 48),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R Z2214 u47 47),(R (R Z7147 u7 7) u40 40),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R u60 Z3075 60) u64 64),(R Z4675 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5047 u12 12) u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6532 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2506 113),Z7721,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨Z512,(R Z5540 u32 32),Z512,Z512⟩,⟨Z1818,(R Z6760 u4 4),Z1818,Z1818⟩,⟨(R u84 Z2667 84),Z7821,(R u84 Z2667 84),(R u84 Z2667 84)⟩,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨Z981,Z5703,Z981,Z981⟩,⟨Z2073,(R (R Z6894 u6 6) u7 7),Z2073,Z2073⟩,(R Z2892 u88 88),(R Z4527 u32 32)⟩,⟨⟨Z1331,(R Z6020 u4 4),Z1331,Z1331⟩,⟨Z2239,(R Z7170 u7 7),Z2239,Z2239⟩,Z3209,(R Z4956 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5450,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1590 93),Z6596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z7745 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩,⟨⟨Z594,(R Z5577 u48 48),Z594,Z594⟩,⟨Z1857,(R Z6811 u4 4),Z1857,Z1857⟩,⟨Z2763,Z7849,Z2763,Z2763⟩,(R Z4351 u48 48)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z5727 u32 32) u48 48) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2151,(R Z7050 u7 7),Z2151,Z2151⟩,Z2989,(R Z4560 u103 103)⟩,⟨⟨Z1369,(R Z6148 u7 7),Z1369,Z1369⟩,⟨Z2283,Z7390,Z2283,Z2283⟩,Z3328,(R Z4975 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5005 u12 12) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1410,Z6284,Z1410,Z1410⟩,⟨Z2329,(R Z7604 u64 64),Z2329,Z2329⟩,Z3505⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5489 u48 48),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1726,Z6676,Z1726,Z1726⟩,⟨Z2575,Z7777,Z2575,Z2575⟩,Z3866⟩,⟨⟨(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47),Z5634,(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47),(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1947 u6 6) u40 40),(R Z6850 u4 4),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,(R u63 Z2796 63),Z4414⟩,⟨⟨(R u24 Z1155 24),Z5784,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2184,(R Z7130 u7 7),Z2184,Z2184⟩,(R Z3051 u127 127),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5027 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1477 29),Z6440,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,Z7699,Z2467,Z2467⟩,Z3620⟩,⟨⟨Z489,Z5522,Z489,Z489⟩,⟨Z1763,(R (R Z6741 u4 4) u7 7),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R Z7805 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4062 u12 12)⟩,⟨⟨Z934,(R Z5667 u48 48),Z934,Z934⟩,⟨Z1973,(R Z6869 u4 4),Z1973,Z1973⟩,Z2867,(R Z4495 u48 48)⟩,⟨⟨(R u93 Z1281 93),(R Z5964 u4 4),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R (R (R Z7151 u7 7) u40 40) u64 64),Z2223,Z2223⟩,Z3158,(R Z4695 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5420 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1527 93),Z6548,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R Z7731 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩,⟨⟨Z542,Z5547,Z542,Z542⟩,⟨Z1832,(R (R Z6778 u4 4) u64 64),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R Z7829 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4114 u12 12)⟩,⟨⟨(R u84 Z1019 84),(R Z5711 u32 32),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6989 u6 6),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u113 Z2927 113),(R Z4532 u32 32)⟩,⟨⟨Z1344,(R Z6052 u6 6),Z1344,Z1344⟩,⟨Z2244,Z7276,Z2244,Z2244⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z4960 u12 12)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5456 u32 32) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6612 u40 40),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z7751,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩,⟨⟨Z605,Z5591,Z605,Z605⟩,⟨Z1862,(R Z6829 u4 4),Z1862,Z1862⟩,Z2772,Z4362⟩,⟨⟨(R u93 Z1076 93),(R (R Z5733 u32 32) u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2159,(R (R Z7060 u7 7) u40 40),Z2159,Z2159⟩,(R Z2996 u124 124),Z4576⟩,⟨⟨(R Z1383 u31 31),Z6180,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2294 u124 124),Z7520,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3417,(R Z4982 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5010 u12 12) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u60 Z1417 60),Z6368,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2356 109),(R Z7609 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3547⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5495,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1737,Z6696,Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z7786 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5643 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1954,(R (R Z6856 u4 4) u40 40),Z1954,Z1954⟩,Z2820,(R Z4428 u32 32)⟩,⟨⟨(R Z1195 u88 88),(R Z5802 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R (R Z7137 u7 7) u40 40),Z2189,Z2189⟩,(R u60 Z3060 60),(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5032 u12 12) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1486 93),Z6500,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2475,(R Z7708 u40 40),Z2475,Z2475⟩,Z3641⟩,⟨⟨(R u78 Z497 78),Z5530,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1791,(R (R Z6745 u4 4) u7 7),Z1791,Z1791⟩,⟨Z2626,(R Z7809 u40 40),Z2626,Z2626⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨(R Z959 u20 20),(R Z5683 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6876 u4 4),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z2872,(R Z4515 u32 32)⟩,⟨⟨Z1304,(R Z5988 u4 4),Z1304,Z1304⟩,⟨Z2230,(R Z7160 u7 7),Z2230,Z2230⟩,(R (R Z3182 u61 61) u64 64),(R Z4704 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5426 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1531 93),Z6564,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z7735,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨Z554,Z5557,Z554,Z554⟩,⟨Z1849,(R (R Z6798 u4 4) u40 40),Z1849,Z1849⟩,⟨Z2731,Z7835,Z2731,Z2731⟩,Z4318⟩,⟨⟨(R u84 Z1029 84),(R (R Z5717 u32 32) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z2110 109),(R (R Z7008 u6 6) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2939 113),(R Z4538 u32 32)⟩,⟨⟨Z1353,(R Z6080 u6 6),Z1353,Z1353⟩,⟨Z2269,(R Z7362 u40 40),Z2269,Z2269⟩,Z3310,(R Z4967 u12 12)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5460 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6628 u40 40) u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z7758 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩,⟨⟨(R Z612 u80 80),(R Z5598 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1866,(R Z6836 u4 4),Z1866,Z1866⟩,Z2776,Z4374⟩,⟨⟨(R u93 Z1088 93),(R Z5739 u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2164,(R Z7093 u7 7),Z2164,Z2164⟩,(R u63 (R u60 Z3004 60) 63),(R Z4592 u103 103)⟩,⟨⟨Z1391,Z6200,Z1391,Z1391⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z7551 u64 64),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3463,(R Z4989 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5016 u12 12) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1444 84),Z6396,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2360 109),Z7625,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩,⟨⟨(R u65 Z440 65),Z5504,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1752,(R Z6712 u64 64),Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z7795 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3879⟩,⟨⟨(R Z905 u20 20),(R Z5654 u32 32),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1962,(R (R Z6860 u4 4) u40 40),Z1962,Z1962⟩,(R (R Z2837 u103 103) u127 127),(R Z4452 u48 48)⟩,⟨⟨(R Z1199 u88 88),(R Z5824 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2205,(R Z7143 u7 7),Z2205,Z2205⟩,(R u60 Z3067 60),(R Z4656 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5040 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1492 93),Z6516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),Z7712,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3651⟩,⟨⟨(R u78 Z502 78),(R Z5535 u32 32),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1813 u103 103),(R Z6754 u4 4),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u20 20),(R (R Z7814 u40 40) u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R (R Z4091 u12 12) u103 103)⟩,⟨⟨(R u84 Z969 84),(R Z5693 u48 48),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z2003 u7 7) u47 47),(R Z6881 u4 4),(R (R Z2003 u7 7) u47 47),(R (R Z2003 u7 7) u47 47)⟩,Z2880,(R Z4520 u32 32)⟩,⟨⟨Z1323,(R Z6004 u4 4),Z1323,Z1323⟩,⟨Z2235,(R (R Z7166 u7 7) u64 64),Z2235,Z2235⟩,Z3198,(R Z4952 u12 12)⟩⟩,⟨⟨⟨Z139,(R Z5438 u48 48),Z139,Z139⟩,⟨(R u93 Z1535 93),Z6580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),(R Z7741 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩,⟨⟨Z562,Z5570,Z562,Z562⟩,⟨Z1853,(R Z6803 u4 4),Z1853,Z1853⟩,⟨Z2750,(R Z7845 u64 64),Z2750,Z2750⟩,Z4336⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z5721 u32 32),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7013 u6 6) u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2959 60),(R Z4547 u32 32)⟩,⟨⟨Z1357,(R Z6120 u7 7),Z1357,Z1357⟩,⟨Z2275,(R Z7375 u40 40),Z2275,Z2275⟩,(R Z3314 u127 127),(R (R Z4971 u12 12) u103 103)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5467,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6644,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7769 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3811⟩,⟨⟨(R Z617 u80 80),(R Z5602 u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1870,(R Z6842 u4 4),Z1870,Z1870⟩,Z2782,Z4387⟩,⟨⟨Z1127,(R Z5748 u32 32),Z1127,Z1127⟩,⟨Z2175,(R Z7105 u7 7),Z2175,Z2175⟩,(R u63 Z3018 63),(R Z4604 u48 48)⟩,⟨⟨Z1395,Z6244,Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z7580 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489,(R (R Z4994 u12 12) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5002 u12 12) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1407,Z6268,Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z7597 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨(R u78 Z293 78),(R Z5476 u48 48),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6664,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7774 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3860⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5613,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1920 u103 103),(R (R Z6847 u4 4) u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2787,(R Z4403 u48 48)⟩,⟨⟨(R Z1145 u88 88),Z5772,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2180,(R Z7125 u7 7),Z2180,Z2180⟩,(R (R Z3048 u124 124) u127 127),Z4615⟩⟩,⟨⟨⟨Z35,(R Z5023 u12 12),Z35,Z35⟩,⟨(R u84 Z1453 84),(R Z6420 u40 40),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7691,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3591⟩,⟨⟨(R Z483 u12 12),(R Z5516 u48 48),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1760,(R (R Z6738 u4 4) u7 7),Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z7800 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3884⟩,⟨⟨(R u84 Z922 84),(R Z5659 u32 32),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1969,(R Z6865 u4 4),Z1969,Z1969⟩,(R u24 Z2844 24),(R Z4483 u103 103)⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R Z5855 u48 48),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2217,(R (R Z7148 u7 7) u40 40),Z2217,Z2217⟩,(R u109 (R u93 Z3141 93) 109),(R Z4676 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5049 u12 12) u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1505 29),Z6536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z7725,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨(R u15 Z531 15),(R Z5543 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1820,(R Z6769 u4 4),Z1820,Z1820⟩,⟨(R u84 Z2670 84),(R Z7822 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨Z988,(R Z5708 u32 32),Z988,Z988⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6924 u6 6) u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2893,(R Z4528 u32 32)⟩,⟨⟨Z1335,(R Z6024 u4 4),Z1335,Z1335⟩,⟨Z2240,(R (R Z7171 u7 7) u64 64),Z2240,Z2240⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z4957 u12 12)⟩⟩,⟨⟨⟨Z182,Z5452,Z182,Z182⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6600 u64 64),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2524 49),(R Z7746 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3737⟩,⟨⟨Z595,(R Z5579 u48 48),Z595,Z595⟩,⟨Z1858,(R Z6813 u4 4),Z1858,Z1858⟩,⟨Z2764,(R Z7851 u64 64),Z2764,Z2764⟩,(R Z4352 u48 48)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5728 u32 32) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2156,(R Z7055 u7 7),Z2156,Z2156⟩,(R Z2993 u124 124),Z4567⟩,⟨⟨Z1370,(R Z6156 u7 7),Z1370,Z1370⟩,⟨Z2286,(R Z7394 u64 64),Z2286,Z2286⟩,Z3333,(R Z4977 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5006 u12 12) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1411,Z6288,Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z7605 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5490,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1733,Z6680,Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z7778,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5636,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z6851 u4 4),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R u63 Z2801 63),Z4415⟩,⟨⟨Z1186,Z5796,Z1186,Z1186⟩,⟨Z2185,(R Z7134 u7 7),Z2185,Z2185⟩,(R u60 Z3054 60),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5029 u12 12) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z6444,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2469,(R Z7705 u40 40),Z2469,Z2469⟩,Z3632⟩,⟨⟨(R u78 Z491 78),Z5526,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1765,(R (R Z6742 u4 4) u7 7),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7806 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4066 u12 12)⟩,⟨⟨Z936,Z5668,Z936,Z936⟩,⟨Z1974,(R (R Z6873 u4 4) u64 64),Z1974,Z1974⟩,Z2868,(R Z4496 u48 48)⟩,⟨⟨(R u93 Z1286 93),(R Z5968 u4 4),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z7152 u7 7),Z2224,Z2224⟩,(R (R Z3179 u61 61) u64 64),(R Z4696 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5421,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1528 93),Z6552,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩,⟨⟨Z546,Z5549,Z546,Z546⟩,⟨Z1845,(R Z6793 u4 4),Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z7830,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4115 u12 12)⟩,⟨⟨(R u84 Z1023 84),(R (R Z5712 u32 32) u48 48),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z2082 u72 72),(R (R Z7001 u6 6) u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u113 Z2928 113),(R (R Z4534 u32 32) u48 48)⟩,⟨⟨Z1347,(R Z6068 u6 6),Z1347,Z1347⟩,⟨(R u60 Z2245 60),Z7285,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3304,(R (R Z4961 u12 12) u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5457 u32 32),Z194,Z194⟩,⟨(R Z1654 u88 88),(R Z6616 u40 40),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z7752,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩,⟨⟨Z606,(R Z5593 u48 48),Z606,Z606⟩,⟨Z1863,(R Z6830 u4 4),Z1863,Z1863⟩,Z2773,Z4363⟩,⟨⟨(R u93 Z1077 93),(R Z5734 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2160,(R Z7061 u7 7),Z2160,Z2160⟩,(R Z2998 u124 124),Z4583⟩,⟨⟨Z1388,Z6184,Z1388,Z1388⟩,⟨(R u45 Z2298 45),(R Z7530 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3427,(R (R Z4983 u12 12) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5012 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z6376,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2357 109),(R (R Z7611 u40 40) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3563⟩,⟨⟨Z406,Z5497,Z406,Z406⟩,⟨Z1749,(R Z6700 u64 64),Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z7789,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5645 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1957,(R (R Z6857 u4 4) u40 40),Z1957,Z1957⟩,(R (R Z2834 u103 103) u127 127),Z4442⟩,⟨⟨(R Z1196 u88 88),(R Z5807 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,(R Z7138 u7 7),Z2197,Z2197⟩,(R u60 Z3061 60),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5034 u12 12) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1488 93),(R Z6504 u40 40),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2478,(R Z7709 u40 40),Z2478,Z2478⟩,Z3642⟩,⟨⟨(R u78 Z498 78),(R Z5532 u32 32),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1799,(R (R (R Z6747 u4 4) u7 7) u64 64),Z1799,Z1799⟩,⟨Z2628,(R Z7810 u40 40),Z2628,Z2628⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R Z960 u20 20),(R Z5685 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1999 u7 7) u40 40) u47 47),(R (R Z6877 u4 4) u64 64),(R (R (R Z1999 u7 7) u40 40) u47 47),(R (R (R Z1999 u7 7) u40 40) u47 47)⟩,Z2874,(R Z4516 u32 32)⟩,⟨⟨Z1307,(R Z5992 u4 4),Z1307,Z1307⟩,⟨Z2231,(R Z7161 u7 7),Z2231,Z2231⟩,(R Z3183 u61 61),Z4714⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5427,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6568 u64 64),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2515 113),Z7738,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3712⟩,⟨⟨Z558,(R Z5560 u103 103),Z558,Z558⟩,⟨Z1850,(R Z6799 u4 4),Z1850,Z1850⟩,⟨Z2734,Z7840,Z2734,Z2734⟩,Z4322⟩,⟨⟨(R u84 Z1030 84),(R Z5718 u32 32),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z2115 109),(R (R Z7009 u6 6) u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2946,(R Z4539 u32 32)⟩,⟨⟨Z1354,(R Z6084 u6 6),Z1354,Z1354⟩,⟨Z2270,Z7363,Z2270,Z2270⟩,(R (R Z3311 u124 124) u127 127),(R (R Z4968 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5462 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6632,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z7761,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩,⟨⟨(R Z613 u80 80),(R Z5599 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1867,(R Z6839 u4 4),Z1867,Z1867⟩,Z2778,Z4375⟩,⟨⟨Z1095,(R Z5741 u32 32),Z1095,Z1095⟩,⟨Z2165,(R (R Z7094 u7 7) u64 64),Z2165,Z2165⟩,(R u63 (R u60 Z3005 60) 63),Z4595⟩,⟨⟨Z1392,Z6212,Z1392,Z1392⟩,⟨(R u109 Z2313 109),Z7559,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465,(R (R Z4991 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5017 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1445,(R Z6400 u64 64),Z1445,Z1445⟩,⟨(R u109 Z2361 109),Z7630,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3578⟩,⟨⟨(R u65 Z441 65),Z5509,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1753,(R (R Z6726 u4 4) u6 6),Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R Z7796 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3880⟩,⟨⟨(R Z906 u20 20),(R (R Z5655 u32 32) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1963,(R (R Z6861 u4 4) u40 40),Z1963,Z1963⟩,(R (R Z2838 u103 103) u127 127),Z4454⟩,⟨⟨Z1200,(R Z5843 u48 48),Z1200,Z1200⟩,⟨Z2209,(R (R Z7144 u7 7) u64 64),Z2209,Z2209⟩,(R u60 Z3068 60),Z4659⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5042 u12 12) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1493 93),Z6520,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2486 u80 80),Z7715,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3671⟩,⟨⟨(R u78 Z503 78),(R Z5536 u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1814 u103 103),(R Z6755 u4 4),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,(R (R Z7816 u40 40) u64 64),Z2660,Z2660⟩,(R Z4095 u12 12)⟩,⟨⟨(R u84 Z970 84),Z5694,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2067,(R (R Z6882 u4 4) u64 64),Z2067,Z2067⟩,Z2883,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨Z1327,(R Z6008 u4 4),Z1327,Z1327⟩,⟨Z2236,(R Z7167 u7 7),Z2236,Z2236⟩,Z3199,(R Z4953 u12 12)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5439,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6584,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2519 113),(R Z7742 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3721⟩,⟨⟨(R Z563 u79 79),(R Z5572 u48 48),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1854,(R (R Z6805 u4 4) u64 64),Z1854,Z1854⟩,⟨Z2754,Z7846,Z2754,Z2754⟩,Z4342⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5723 u32 32),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2133,(R Z7029 u6 6),Z2133,Z2133⟩,(R u60 Z2962 60),(R Z4548 u32 32)⟩,⟨⟨Z1359,(R Z6128 u7 7),Z1359,Z1359⟩,⟨Z2277,(R (R Z7376 u40 40) u64 64),Z2277,Z2277⟩,(R (R Z3315 u124 124) u127 127),(R Z4972 u12 12)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z5468 u48 48),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6648,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7770 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩,⟨⟨(R u78 Z714 78),(R (R Z5603 u32 32) u48 48),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1871,(R Z6843 u4 4),Z1871,Z1871⟩,Z2783,(R Z4391 u103 103)⟩,⟨⟨Z1131,(R Z5756 u48 48),Z1131,Z1131⟩,⟨Z2176,(R (R Z7106 u7 7) u64 64),Z2176,Z2176⟩,Z3041,Z4606⟩,⟨⟨Z1396,Z6252,Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z7581,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491,(R Z4996 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5003 u12 12) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1408,Z6272,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z7598,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R Z296 u72 72),(R (R Z5483 u48 48) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1712,Z6668,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R (R Z7775 u40 40) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5632,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1924,(R (R Z6848 u4 4) u40 40),Z1924,Z1924⟩,(R u63 Z2789 63),Z4406⟩,⟨⟨(R Z1147 u88 88),(R Z5779 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2182,(R Z7126 u7 7),Z2182,Z2182⟩,(R Z3049 u124 124),Z4616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5024 u12 12) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1456 84),Z6424,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2409 109),(R Z7697 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3596⟩,⟨⟨(R u78 Z486 78),Z5519,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1761,(R (R Z6739 u4 4) u7 7),Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z7801 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3885⟩,⟨⟨(R u84 Z923 84),(R Z5661 u32 32),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1971,(R Z6866 u4 4),Z1971,Z1971⟩,(R u24 Z2847 24),Z4492⟩,⟨⟨(R (R u24 (R Z1223 u20 20) 24) u32 32),Z5858,(R (R u24 (R Z1223 u20 20) 24) u32 32),(R (R u24 (R Z1223 u20 20) 24) u32 32)⟩,⟨Z2218,(R (R Z7149 u7 7) u40 40),Z2218,Z2218⟩,(R u109 (R u93 Z3150 93) 109),Z4687⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5052 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1507 29),(R Z6540 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z7727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R Z536 u12 12),Z5544,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,(R (R Z6771 u4 4) u40 40),Z1821,Z1821⟩,⟨(R u84 Z2673 84),Z7825,(R u84 Z2673 84),(R u84 Z2673 84)⟩,(R Z4107 u12 12)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5709 u32 32) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6931 u6 6) u64 64),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u49 Z2895 49),(R Z4530 u32 32)⟩,⟨⟨Z1336,(R (R Z6028 u4 4) u64 64),Z1336,Z1336⟩,⟨Z2241,(R (R Z7172 u7 7) u64 64),Z2241,Z2241⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z4958 u12 12) u103 103)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5454 u32 32),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1639,(R Z6604 u40 40),Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z7747 u40 40) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3738⟩,⟨⟨Z599,Z5582,Z599,Z599⟩,⟨Z1859,(R Z6815 u4 4),Z1859,Z1859⟩,⟨Z2769,(R Z7852 u64 64),Z2769,Z2769⟩,Z4354⟩,⟨⟨(R u29 Z1044 29),(R (R Z5730 u32 32) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2157,(R Z7057 u7 7),Z2157,Z2157⟩,(R Z2994 u124 124),(R Z4571 u48 48)⟩,⟨⟨Z1380,(R Z6164 u7 7),Z1380,Z1380⟩,⟨(R Z2292 u124 124),(R Z7397 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3335,(R (R Z4980 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5007 u12 12) u32 32) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1412,(R Z6292 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z7607 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3545⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5492,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1735,(R Z6688 u64 64),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z7781 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5638 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z6853 u4 4),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u63 Z2807 63),(R Z4426 u32 32)⟩,⟨⟨Z1191,Z5798,Z1191,Z1191⟩,⟨Z2186,(R Z7135 u7 7),Z2186,Z2186⟩,(R u60 Z3055 60),(R Z4635 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5030 u12 12) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1484 93),(R Z6448 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2472,(R Z7706 u40 40),Z2472,Z2472⟩,Z3633⟩,⟨⟨(R u78 Z492 78),(R Z5527 u48 48),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1770,(R (R Z6743 u4 4) u7 7),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R Z7807 u40 40) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4070 u12 12)⟩,⟨⟨(R Z957 u20 20),Z5676,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1975,(R Z6874 u4 4),Z1975,Z1975⟩,Z2869,Z4498⟩,⟨⟨(R u93 Z1292 93),(R Z5976 u4 4),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z7155 u7 7),Z2225,Z2225⟩,(R (R Z3180 u61 61) u64 64),(R Z4702 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5424,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6556,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2512 113),(R Z7733 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨Z547,Z5552,Z547,Z547⟩,⟨Z1847,(R Z6796 u4 4),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7831 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4314⟩,⟨⟨(R u84 Z1024 84),(R Z5713 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z2084 45),(R Z7002 u6 6),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113),(R (R Z4535 u32 32) u48 48)⟩,⟨⟨Z1348,(R (R Z6072 u6 6) u40 40),Z1348,Z1348⟩,⟨(R u60 Z2250 60),Z7290,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3305,(R Z4962 u12 12)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5458 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1655 u80 80),(R Z6620 u40 40),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z7753 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩,⟨⟨Z607,Z5594,Z607,Z607⟩,⟨Z1864,(R (R Z6831 u4 4) u40 40),Z1864,Z1864⟩,Z2774,Z4364⟩,⟨⟨(R u93 Z1082 93),(R Z5736 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2161,(R Z7066 u7 7),Z2161,Z2161⟩,Z2999,Z4584⟩,⟨⟨Z1389,Z6192,Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z7532,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3460,(R (R Z4986 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5013 u12 12) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1441 84),Z6380,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2358 109),Z7616,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3564⟩,⟨⟨(R u1 Z408 1),(R Z5499 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1750,Z6704,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R Z7790 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5648,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1960,(R (R Z6858 u4 4) u40 40),Z1960,Z1960⟩,(R Z2835 u127 127),(R Z4450 u48 48)⟩,⟨⟨(R Z1197 u88 88),(R Z5821 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R Z7139 u7 7),Z2198,Z2198⟩,(R u60 Z3062 60),Z4651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5037 u12 12) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1489 93),Z6508,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2483 u80 80),(R Z7710 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3644⟩,⟨⟨Z500,(R Z5533 u32 32),Z500,Z500⟩,⟨Z1800,(R Z6750 u4 4),Z1800,Z1800⟩,⟨(R u60 Z2636 60),(R (R Z7811 u40 40) u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩,(R (R Z4080 u12 12) u32 32)⟩,⟨⟨(R u84 Z967 84),Z5689,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z2001 u7 7) u40 40) u47 47),(R Z6878 u4 4),(R (R (R Z2001 u7 7) u40 40) u47 47),(R (R (R Z2001 u7 7) u40 40) u47 47)⟩,Z2877,(R Z4518 u32 32)⟩,⟨⟨Z1321,(R Z5996 u4 4),Z1321,Z1321⟩,⟨Z2232,(R (R Z7162 u7 7) u64 64),Z2232,Z2232⟩,Z3195,Z4715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5432 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1533 93),(R Z6572 u40 40),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z7739,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3716⟩,⟨⟨(R Z560 u79 79),(R Z5567 u48 48),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1851,(R Z6801 u4 4),Z1851,Z1851⟩,⟨Z2748,(R Z7841 u64 64),Z2748,Z2748⟩,(R Z4326 u32 32)⟩,⟨⟨(R u84 Z1031 84),(R Z5719 u32 32),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2116 109),(R (R Z7010 u6 6) u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2949 60),(R Z4540 u32 32)⟩,⟨⟨Z1355,(R (R Z6100 u6 6) u64 64),Z1355,Z1355⟩,⟨Z2272,(R Z7369 u64 64),Z2272,Z2272⟩,(R (R Z3312 u124 124) u127 127),(R Z4969 u12 12)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5465 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7762 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩,⟨⟨(R Z614 u80 80),(R (R Z5600 u32 32) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1868,(R (R Z6840 u4 4) u40 40),Z1868,Z1868⟩,Z2780,Z4376⟩,⟨⟨(R u24 Z1096 24),(R (R Z5743 u32 32) u48 48),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2170,(R Z7096 u7 7),Z2170,Z2170⟩,(R u63 (R u60 Z3006 60) 63),Z4599⟩,⟨⟨Z1393,Z6224,Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R Z7565 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467,(R Z4992 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5019 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1447 84),Z6408,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7631 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3579⟩,⟨⟨(R u65 Z447 65),(R Z5510 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1755,(R (R Z6734 u4 4) u7 7),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7797 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3881⟩,⟨⟨(R Z907 u20 20),(R Z5656 u32 32),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1966,(R (R (R Z6862 u4 4) u40 40) u64 64),Z1966,Z1966⟩,(R (R Z2839 u103 103) u127 127),Z4462⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R Z5845 u48 48),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2210 u47 47),(R (R Z7145 u7 7) u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u60 Z3072 60),Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5043 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1495 93),Z6524,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2487 u80 80),Z7716,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3672⟩,⟨⟨(R u78 Z504 78),(R (R Z5537 u32 32) u48 48),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1815,(R (R Z6756 u4 4) u40 40),Z1815,Z1815⟩,⟨(R u84 Z2661 84),(R (R Z7817 u40 40) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(R Z4099 u12 12)⟩,⟨⟨Z979,(R Z5698 u48 48),Z979,Z979⟩,⟨Z2068,(R (R Z6883 u4 4) u64 64),Z2068,Z2068⟩,(R Z2888 u88 88),(R (R Z4524 u32 32) u103 103)⟩,⟨⟨Z1329,(R Z6012 u4 4),Z1329,Z1329⟩,⟨Z2237,(R Z7168 u7 7),Z2237,Z2237⟩,Z3207,(R Z4954 u12 12)⟩⟩,⟨⟨⟨Z176,Z5444,Z176,Z176⟩,⟨(R u93 Z1580 93),Z6588,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z7743 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3722⟩,⟨⟨(R Z564 u79 79),Z5573,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1855,(R Z6808 u4 4),Z1855,Z1855⟩,⟨Z2757,(R Z7847 u64 64),Z2757,Z2757⟩,Z4343⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5725 u32 32) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2136,(R Z7034 u6 6),Z2136,Z2136⟩,Z2965,Z4555⟩,⟨⟨Z1360,(R Z6132 u7 7),Z1360,Z1360⟩,⟨Z2279,(R Z7382 u64 64),Z2279,Z2279⟩,Z3318,(R Z4973 u12 12)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z5469,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6652 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7771 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩,⟨⟨(R u78 Z715 78),(R Z5604 u32 32),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u45 Z1873 45),(R Z6844 u4 4),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2784,(R Z4392 u103 103)⟩,⟨⟨Z1140,(R Z5764 u103 103),Z1140,Z1140⟩,⟨Z2177,(R (R Z7120 u7 7) u40 40),Z2177,Z2177⟩,Z3045,Z4607⟩,⟨⟨Z1401,Z6256,Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z7586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493,(R (R Z4997 u12 12) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22601 ok22601)
