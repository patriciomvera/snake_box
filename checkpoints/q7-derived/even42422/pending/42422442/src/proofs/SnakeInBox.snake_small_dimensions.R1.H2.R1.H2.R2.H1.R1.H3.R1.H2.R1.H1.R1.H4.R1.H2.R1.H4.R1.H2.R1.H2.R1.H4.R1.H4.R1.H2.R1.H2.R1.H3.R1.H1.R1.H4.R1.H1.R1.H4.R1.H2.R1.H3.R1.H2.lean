import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720896249823267) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 819749695416352812) (lf 1433647) (lf 1433647)) (node (lf 14832836757) (lf 16845832272) (lf 14832836757) (lf 14832836757)) (node (lf 1693419988264583256) (lf 118759604551728) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7305658333200028598407) (lf 1116992771199623222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503578662) (lf 963865983540903982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728715) (lf 891813890416492552) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 9076861052532334362712) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 136350381572192) (lf 3557007381) (lf 3557007381)) (node (lf 12819292335) (lf 1116992771199860790) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 9002749776382260445198) (lf 7986798663) (lf 7986798663)) (lf 3342663)) (node (node (lf 56628540203047) (lf 6443089948) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936173) (lf 7969741127546529169444) (lf 17248936173) (lf 17248936173)) (lf 3441021))) (node (node (node (lf 1335435) (lf 94564442988588) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 918828887218683948) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003847) (lf 1130533262130511942) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956054201) (lf 140751984590896) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476787339) (lf 6442975267) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 9371765743541136310324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 8781541966586139164680) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260709)) (node (node (lf 1543675913) (lf 94563234840604) (lf 1543675913) (lf 1543675913)) (node (lf 680003) (lf 139646433083456) (lf 680003) (lf 680003)) (node (lf 1892521) (lf 8781623034677966864398) (lf 1892521) (lf 1892521)) (lf 3211609)) (node (node (lf 8486322024707295297670) (lf 7379481348182792060968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1130511268139532302) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 1062950678135930916) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107213658325020))) (node (node (node (lf 9463472261) (lf 95663954616366) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 810743594733699118) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1130538762373087342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358953199) (lf 135252279214160) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1171471) (lf 109957605818403) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 9371864822732938641460) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 738667310071709708) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 1335331) (lf 98960341893148) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 9150548940839411433544) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 1062950677062189076) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 12416524453) (lf 9371846801737359360040) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464460) (lf 138001058660388) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528440148023) (lf 1071946878650286116) (lf 66528440148023) (lf 66528440148023)) (lf 112163272884252))) (node (node (node (lf 1543626759) (lf 98962489376803) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 918829986595995694) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 7305586267904576503816) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1153030369411907652) (lf 3416479) (lf 3416479))) (node (node (lf 1171597) (lf 1117004870861127756) (lf 1171597) (lf 1171597)) (node (lf 532541) (lf 1144014369366474806) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 972854491232206860) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 125905692598437) (lf 117653516058652) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 1117010363385823310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324303) (lf 101165136478230) (lf 69826438324303) (lf 69826438324303)) (lf 3228021)) (node (node (lf 26941055082509) (lf 783720897457799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252525640) (lf 1130534359494672422) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775440055) (lf 101166210482214) (lf 136905775440055) (lf 136905775440055)) (lf 774711505823563816)))) (node (node (node (node (lf 548875) (lf 819749693805658147) (lf 548875) (lf 548875)) (node (lf 61026184060967) (lf 9371765739143089799212) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832672917) (lf 138005085356148) (lf 14832672917) (lf 14832672917)) (node (lf 16712130805) (lf 17181376560) (lf 16712130805) (lf 16712130805))) (node (node (lf 4899282953) (lf 112155286831139) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957927) (lf 963865984212058158) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810637) (lf 1071957875511640072) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 9076897092324469669996) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 139651063988320) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 963880277192015936) (lf 17114325167) (lf 17114325167)) (node (lf 1958119) (lf 7969741115451901263886) (lf 1958119) (lf 1958119)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 1117010363385823260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 140754333794312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990771) (lf 891802890870849572) (lf 1990771) (lf 1990771)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1144008874291871788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 9371864818334892130348) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 140754334302278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056435) (lf 140753998102576) (lf 2056435) (lf 2056435))) (node (node (lf 42333143932939) (lf 136350381572160) (lf 42333143932939) (lf 42333143932939)) (node (lf 136901614297269) (lf 963869282075672628) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556769360) (lf 140746615816200) (lf 193520556769360) (lf 193520556769360)) (lf 3211559)) (node (node (lf 153933104447496) (lf 1144008871808172060) (lf 153933104447496) (lf 153933104447496)) (node (lf 1728707) (lf 136347495694400) (lf 1728707) (lf 1728707)) (node (lf 1876137) (lf 675621311187435540) (lf 1876137) (lf 1876137)) (lf 3440987)) (node (node (lf 26940786663433) (lf 7379508369780556333096) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114405) (lf 7969876235535350530084) (lf 16712114405) (lf 16712114405)) (lf 107214061027356))) (node (node (node (lf 10000375941) (lf 1144009973803499566) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 7896017207143898185774) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 828739306377019400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 1108004267937939544) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1216014781350232070) (lf 1144024267454660680) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1548459) (lf 1144013269854961716) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 828753600296828940) (lf 1892547) (lf 1892547)) (lf 3326259)) (node (node (lf 417827) (lf 98962489376796) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 9372062992111659581512) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742765) (lf 891794095449096212) (lf 7315742765) (lf 7315742765)) (lf 3359079)) (node (node (lf 1400875) (lf 9150503887250951602216) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1130522264732368932) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826975162455) (lf 8707836070477622345764) (lf 69826975162455) (lf 69826975162455)) (lf 117658683621404))) (node (node (node (lf 4764917767) (lf 1116991674574110772) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 1116988373153087534) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354006221000) (lf 738665111048454152) (lf 136354006221000) (lf 136354006221000)) (node (lf 3547567) (lf 1107993268392165444) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 117660831105102) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 9150485880549023481910) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 9076861010750892507148) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 125905692565637) (lf 918844280247222300) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1144050653250650190) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808201775) (lf 972878684648833046) (lf 61029808201775) (lf 61029808201775)) (lf 3252619)) (node (node (lf 90671650296583557193433100) (lf 783720899605282860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7718232147) (lf 138001863180336) (lf 7718232147) (lf 7718232147)) (node (lf 140204310323415) (lf 7305793449980110340134) (lf 140204310323415) (lf 140204310323415)) (lf 900827139132686376)))) (node (node (node (node (lf 1204357) (lf 900814494413422636) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 963864884029161516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269854691476) (lf 138001863278660) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712130745) (lf 108857020432432) (lf 16712130745) (lf 16712130745))) (node (node (lf 11342520453) (lf 5235015715) (lf 11342520453) (lf 11342520453)) (node (lf 135802102669463) (lf 1144009971320225838) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 882780299124572168) (lf 8523620447) (lf 8523620447)) (lf 3391773)) (node (node (lf 5838921751) (lf 92364211552284) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 112155421147200) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 1062927584633159694) (lf 16577847527) (lf 16577847527)) (lf 3211601)) (node (node (lf 127005875314855) (lf 1144050653250650140) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 1071946878650023972) (lf 7986896979) (lf 7986896979)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 95668450885678) (lf 2483101701) (lf 2483101701)) (node (lf 1369121227842879528) (lf 1144008871808450604) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122610110881943) (lf 17181925456) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914994790460) (lf 1071964475802632260) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 9887797121270128132100) (lf 139646432993344) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136351858475188) (lf 7527172400960118521908) (lf 136351858475188) (lf 136351858475188)) (node (lf 876647) (lf 6051198665889813790732) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 237595) (lf 900815587817930780) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 7896125307828606435400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1646761) (lf 7305649324896429572116) (lf 1646761) (lf 1646761)) (lf 3375457)) (node (node (lf 1333088032240467976) (lf 819747497601056808) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117027414004498612) (lf 7969885242734605287460) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 100060054863900))) (node (node (node (lf 13221666949) (lf 98960543318068) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764785684) (lf 819750793988456494) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288983) (lf 666607514862911496) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 140753461772398) (lf 3162371) (lf 3162371))) (node (node (lf 1171595) (lf 112155421147203) (lf 1171595) (lf 1171595)) (node (lf 2056383) (lf 1116991671688233012) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 1062926485121531916) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 1466531) (lf 918834384642424860) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 1144026463994495052) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429720636300764741676) (lf 738672805482364950) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162479)) (node (node (lf 11611234443) (lf 1116985074618318888) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 140754334023716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113039213253971786519593046) (lf 1153052357497307172) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 6442999836))) (node (node (node (lf 11208302727) (lf 107214598045750) (lf 11208302727) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 7896107279136445759534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297153620230170) (lf 7305658325498614562824) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3293449) (lf 972886377069412422) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 136347495546947) (lf 10134659219) (lf 10134659219)) (node (lf 12685050028) (lf 918834385984782390) (lf 12685050028) (lf 12685050028)) (node (lf 15906676933) (lf 738668407435853838) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 8412490009117514285188) (lf 1117002666804314140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 1144050653250650208) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 1153040261929697302) (lf 17114718443) (lf 17114718443)) (lf 3424633)) (node (node (lf 130304812884133) (lf 810742495222071340) (lf 130304812884133) (lf 130304812884133)) (node (lf 1990867) (lf 138004547862576) (lf 1990867) (lf 1990867)) (node (lf 9372063017957968363702) (lf 972868784883367974) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 107213658636328)))) (node (node (node (node (lf 1204359) (lf 107213927071788) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 900814488709169196) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 118753162035248) (lf 16712114361) (lf 16712114361))) (node (node (lf 1138699) (lf 117653516058659) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 7527091336166825705524) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 1153029265873731592) (lf 17114587351) (lf 17114587351)) (lf 3522845)) (node (node (lf 12282159239) (lf 810742494416699420) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 1144026463994478656) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 882783597659455502) (lf 16577781927) (lf 16577781927)) (lf 3293523)) (node (node (lf 6715398561535624495238) (lf 7527046293573482151976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772246155) (lf 140754333827084) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 882806693040783396) (lf 2007157) (lf 2007157)) (lf 109964249595939))) (node (node (node (lf 4630618117) (lf 918841538044854318) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 1116987273641721900) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164759) (lf 1130534364192292972) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 1071965575314260038) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13758472325) (lf 109964249645128) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 918833285265195060) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 738667307924226060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 1237135) (lf 95663954444316) (lf 1237135) (lf 1237135)) (node (lf 125907840344261) (lf 963880277192065096) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 1062930883168043028) (lf 7449976939) (lf 7449976939)) (lf 3490145)) (node (node (lf 101716168335497) (lf 900812289685913640) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 1130534358420930582) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511255) (lf 9076689887159191650340) (lf 69827109511255) (lf 69827109511255)) (lf 13086752796))) (node (node (node (lf 1006706695) (lf 918841538447507508) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 819750796135940142) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 666607517010395144) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 7969885260326791331908) (lf 3227907) (lf 3227907))) (node (node (lf 1433743) (lf 112156629106723) (lf 1433743) (lf 1433743)) (node (lf 1126004373065187498) (lf 100060793143350) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 1144014369366392860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 1117004865827766348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 7969732112650693017622) (lf 15906676909) (lf 15906676909)) (lf 3342703)) (node (node (lf 15771984011) (lf 9371909852132142661672) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 1130512369261789222) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775538359) (lf 972868784883105830) (lf 136905775538359) (lf 136905775538359)) (lf 136352529055772))) (node (node (node (lf 13355835527) (lf 100066497658934) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 7896125293534955274286) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 74772159791112) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 9076861042636729712710) (lf 3244301) (lf 3244301))) (node (node (lf 945853788350218387) (lf 117654187327555) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8523358271) (lf 1144014369366589494) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 738668409583337486) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 30239724216359) (lf 112156629106716) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 137997836484616) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 828753601907441700) (lf 17114718383) (lf 17114718383)) (lf 3219847)) (node (node (lf 1062944631225090188) (lf 9150395803058917769260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443449555) (lf 17180262427) (lf 16443449555) (lf 16443449555)) (node (lf 9372058511608756486326) (lf 1153055656166457382) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 92365419733032))))) (node (node (node (node (node (lf 90117) (lf 783720904101576748) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 7896026213243641315372) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443449541) (lf 138003206307928) (lf 16443449541) (lf 16443449541)) (node (lf 206716307161176) (lf 129754720993328) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1122313) (lf 1144014371850010678) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 95663954706478) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 101164197216264) (lf 2056403) (lf 2056403)) (node (lf 3326223) (lf 1153052360986968152) (lf 3326223) (lf 3326223))) (node (node (lf 12147925139) (lf 136347495694403) (lf 12147925139) (lf 12147925139)) (node (lf 1564855) (lf 1144014369366736950) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 9076536752677232869390) (lf 7986798631) (lf 7986798631)) (lf 3457353)) (node (node (lf 88858040197222780681601030) (lf 136347495546908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1130522262853320712) (lf 14564270279) (lf 14564270279)) (node (lf 2105583) (lf 1153012775078117412) (lf 2105583) (lf 2105583)) (lf 3506557))) (node (node (node (lf 1597579) (lf 107213927219244) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 7896125292435443646508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834326425623) (lf 1130534361642156102) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711884985) (lf 1108015258624950320) (lf 16711884985) (lf 16711884985))) (node (node (lf 909820592747806859) (lf 10939531328) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651826838) (lf 900818886352961588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315920) (lf 1153030365385375752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 5972877333) (lf 963864884028997660) (lf 5972877333) (lf 5972877333)) (node (lf 1614019) (lf 117654187327552) (lf 1614019) (lf 1614019)) (node (lf 16711999657) (lf 9076770939857856561166) (lf 16711999657) (lf 16711999657)) (lf 3277145)) (node (node (lf 1384489) (lf 783718699374067752) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 1130512367651176462) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712114419) (lf 140749837729828) (lf 16712114419) (lf 16712114419)) (lf 94568939094044))) (node (node (node (lf 10000343173) (lf 107214061436974) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 7379508373079091216430) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 140754334629998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953183) (lf 17181376592) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 43433863536651) (lf 109964249792584) (lf 43433863536651) (lf 43433863536651)) (node (lf 11584834534455200006170) (lf 963869282075787316) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876131) (lf 7969732107153134878732) (lf 1876131) (lf 1876131)) (lf 3178801)) (node (node (lf 303139) (lf 900818886352863260) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 9371909869724328706120) (lf 13758931077) (lf 13758931077)) (node (lf 9224444023324234301610) (lf 140749837598740) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260771)) (node (node (lf 11342749833) (lf 918826688195428392) (lf 11342749833) (lf 11342749833)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975260759) (lf 1098968476817162276) (lf 69826975260759) (lf 69826975260759)) (lf 10939383836))) (node (node (node (lf 2617368583) (lf 98966986031156) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 95662746632238) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885015) (lf 738665108900970504) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 972885277557784644) (lf 3449251) (lf 3449251))) (node (node (lf 1171593) (lf 1144026463994478659) (lf 1171593) (lf 1171593)) (node (lf 4094074925) (lf 900819986267308086) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 140746884251660) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 99517145063557) (lf 6442975260) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 1144031961552699470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324271) (lf 82468741185558) (lf 69826438324271) (lf 69826438324271)) (lf 3277173)) (node (node (lf 59926672416805) (lf 7527055302971760164908) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 1130538757541249062) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905775308983) (lf 972878685722574886) (lf 136905775308983) (lf 136905775308983)) (lf 783718705078321192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562295316515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 900814488306450476) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443285653) (lf 138005219573878) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554745) (lf 891820483057057840) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9740205152082650513412) (lf 112161125400640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 9150548926545760272430) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 1107986672530669576) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 1153056760375722092) (lf 3490073) (lf 3490073))) (node (node (lf 5838659603) (lf 810740295393411100) (lf 5838659603) (lf 5838659603)) (node (lf 2089151) (lf 109957605818432) (lf 2089151) (lf 2089151)) (node (lf 2023655) (lf 101164599607310) (lf 2023655) (lf 2023655)) (lf 3359055)) (node (node (lf 100617059377319) (lf 1144031961552699420) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 1130484879725854732) (lf 13490495625) (lf 13490495625)) (node (lf 7986913395) (lf 90165322580004) (lf 7986913395) (lf 7986913395)) (lf 3408255))) (node (node (node (lf 1089541) (lf 810743593928343587) (lf 1089541) (lf 1089541)) (node (lf 35737416622121) (lf 963864884029276204) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215052822) (lf 138003205521488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 891820490707484740) (lf 2056427) (lf 2056427))) (node (node (lf 24740957888517) (lf 136347495456832) (lf 24740957888517) (lf 24740957888517)) (node (lf 136901614297257) (lf 98962489475124) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 1153040260990173192) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 153937533648916) (lf 810743593928343580) (lf 153937533648916) (lf 153937533648916)) (node (lf 1613893) (lf 139646433230912) (lf 1613893) (lf 1613893)) (node (lf 16711983273) (lf 828744804740546580) (lf 16711983273) (lf 16711983273)) (lf 3473755)) (node (node (lf 26940786647049) (lf 810740298346299432) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531386436) (lf 137998641790996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905641205941) (lf 9076680879959936892964) (lf 136905641205941) (lf 136905641205941)) (lf 98966985670684))) (node (node (node (lf 11074117765) (lf 819754099167117364) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 810743596881182766) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 7231754255613330292744) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 140751985377368) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9961593105863866925062) (lf 1144024269602144328) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056381) (lf 963869282746941492) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 101164465389580) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 1351843) (lf 1116991671687872540) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 963882476215320652) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 1153040261795479572) (lf 7315693645) (lf 7315693645)) (lf 3195245)) (node (node (lf 3154485291) (lf 9371864816135868874792) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806735) (lf 1130533259848810532) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975162423) (lf 9076770951952484466724) (lf 69826975162423) (lf 69826975162423)) (lf 117653516083228))) (node (node (node (lf 4765048839) (lf 1144013269854748707) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 1144009971319963694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1153011673687425032) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 140750642348100) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 6443089955) (lf 1543675923) (lf 1543675923)) (node (lf 499757) (lf 9371846809433940754486) (lf 499757) (lf 499757)) (node (lf 1876165) (lf 6051198666989325418510) (lf 1876165) (lf 1876165)) (lf 3178821)) (node (node (lf 125906229436549) (lf 109956397858844) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1117010363385905238) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438094895) (lf 140749837615126) (lf 69826438094895) (lf 69826438094895)) (lf 3277175)) (node (node (lf 90673421238059478307651596) (lf 9150368781461153497132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839151123) (lf 138001997414448) (lf 5839151123) (lf 5839151123)) (node (lf 140204310323383) (lf 882796791798988838) (lf 140204310323383) (lf 140204310323383)) (lf 918826693899681832)))) (node (node (node (node (lf 1335429) (lf 900827139401121836) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 94564442964012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070428668052) (lf 1130522266879852612) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905775325369) (lf 972886377069330480) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13490004101) (lf 10939383872) (lf 13490004101) (lf 13490004101)) (node (lf 100617327796375) (lf 9372062977818008420398) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 7969876220142187741192) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 10256777044238822162438) (lf 92365419511836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702576) (lf 963882476215304256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 972878684111962126) (lf 16040911047) (lf 16040911047)) (lf 3244369)) (node (node (lf 100617059360903) (lf 6420241649148895789096) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 1130533258238197772) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 1098968476816900132) (lf 16577896691) (lf 16577896691)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 107214061174830) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381414440) (lf 963864884700430380) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 135804250415303) (lf 1130533263338471512) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 140750643200068) (lf 2089087) (lf 2089087))) (node (node (lf 11610988683) (lf 139651063988288) (lf 11610988683) (lf 11610988683)) (node (lf 1116994424628740264) (lf 900818886755680308) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 843843) (lf 666609713886167052) (lf 843843) (lf 843843)) (lf 3457321)) (node (node (lf 10478020865789331144716) (lf 918829986595848220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 918844281589432392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711753897) (lf 738671708118220820) (lf 16711753897) (lf 16711753897)) (lf 3408225)) (node (node (lf 101716168335525) (lf 92365419708456) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 140754333892628) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543)) (lf 107214597963804))) (node (node (node (lf 13221798021) (lf 900818892459933748) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764670996) (lf 7527091332868290822190) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973401673) (lf 828743704423596040) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 140753864425588) (lf 3187075) (lf 3187075))) (node (node (lf 11745222795) (lf 112163272900684) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 1144013269855109172) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 972878683977744396) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 1351717) (lf 100060793061404) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 963882476886474828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726093) (lf 7231862349700968775702) (lf 15906726093) (lf 15906726093)) (lf 3244399)) (node (node (lf 15772000427) (lf 1144006672785195048) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 137999849750566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113038991888536552793096246) (lf 1153055656032239652) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 13087014940))) (node (node (node (lf 13355786375) (lf 900819985864613942) (lf 13355786375) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 900815589428756526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1153012773199069192) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 1071965570347958342) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 136352529055822) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 828752500919402510) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 8412526037914533249156) (lf 1144024264971190300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 1130480481410842632) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 9076861016248450646038) (lf 16040943791) (lf 16040943791)) (lf 3449251)) (node (node (lf 130303739076749) (lf 810742496161595436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 138004682096688) (lf 1728659) (lf 1728659)) (node (lf 9372063017957968232630) (lf 8781623047872106397734) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 963862690173468712)))) (node (node (node (node (lf 1335431) (lf 963864889196724268) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 7896107278036934131756) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 140754334285892) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641107641) (lf 17180524592) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1006739467) (lf 117658683621440) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 7896026217641687826484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 891787498379329544) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 14429642887) (lf 819749693805658140) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 117653516173376) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153029266276384782) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 8486322024707362447522) (lf 774711500119310376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053954476615417994) (lf 1130493675953225742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121131123) (lf 891813892295540772) (lf 8121131123) (lf 8121131123)) (lf 112163272884259))) (node (node (node (lf 2483200005) (lf 107214061289518) (lf 2483200005) (lf 2483200005)) (node (lf 7717969971) (lf 1144008871808598060) (lf 7717969971) (lf 7717969971)) (node (lf 122609976533143) (lf 1130537662727225452) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563509310) (lf 140750777417798) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 13758734477) (lf 963880282359513160) (lf 13758734477) (lf 13758734477)) (node (lf 499763) (lf 7896125296833490157620) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 828752500785184780) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 1564823) (lf 1116988373152940060) (lf 1564823) (lf 1564823)) (node (lf 112713432342661) (lf 109957605867592) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 1098959680723877908) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 12416524455) (lf 7896107275837910876200) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097464516) (lf 140754333909014) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69827109511223) (lf 1153030367264423972) (lf 69827109511223) (lf 69827109511223)) (lf 109962102112284))) (node (node (node (lf 1543577607) (lf 98966985883700) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 9150404811357684154414) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967257) (lf 6124994647185017716744) (lf 8120967257) (lf 8120967257)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675))) (node (node (lf 11745222795) (lf 112161125564492) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 963870381587300406) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 882782498147827724) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 109955995140124) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 1144026463994642508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906480301) (lf 828753600967917590) (lf 15906480301) (lf 15906480301)) (lf 3482023)) (node (node (lf 8633859947400709554314) (lf 1116985074618466344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 137999850012710) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672215) (lf 140748628820006) (lf 140204444672215) (lf 140204444672215)) (lf 139648916504604))) (node (node (node (lf 11208417415) (lf 100062001127478) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258023) (lf 918829987938271278) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 972852292208689160) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 140751984590928) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 117660831187030) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 963870382258569270) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 7969732108252646506510) (lf 7986864231) (lf 7986864231)) (lf 3227975)) (node (node (lf 56628003282983) (lf 1117004865827602460) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460473106039095364) (lf 138001058430984) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773452463) (lf 7231871364596804927524) (lf 140203773452463) (lf 140203773452463)) (lf 3375485)) (node (node (lf 1062952877763674252) (lf 9371756731943835041836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564352149) (lf 17181925424) (lf 14564352149) (lf 14564352149)) (node (lf 2039929) (lf 107764488110128) (lf 2039929) (lf 2039929)) (lf 107213658783784))))) (node (node (node (node (node (lf 90119) (lf 810742501865848876) (lf 90119) (lf 90119)) (node (lf 61026184060971) (lf 819749696624312364) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564237461) (lf 138004548485228) (lf 14564237461) (lf 14564237461)) (node (lf 206716307144792) (lf 130854232637488) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2751537159) (lf 109962102112320) (lf 2751537159) (lf 2751537159)) (node (lf 11437512780695877238806) (lf 1116988373153202222) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 972878683709308936) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 1153056759033544792) (lf 3277079) (lf 3277079))) (node (node (lf 12147925125) (lf 136352529055840) (lf 12147925125) (lf 12147925125)) (node (lf 17114325175) (lf 918844280247222336) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 1153011674090078222) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 88859811084653856798556166) (lf 139646433083420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 1130533257969762312) (lf 13490512009) (lf 13490512009)) (node (lf 2105581) (lf 101166076002340) (lf 2105581) (lf 2105581)) (lf 3539325))) (node (node (node (lf 1335443) (lf 1116987276527599660) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 918828888426643500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1130537660177088582) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 140753461166128) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1155085) (lf 6442999872) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 918833285130879028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818520) (lf 972852292208951304) (lf 193520556818520) (lf 193520556818520)) (lf 3326245)) (node (node (lf 5972877321) (lf 94564442800156) (lf 5972877321) (lf 5972877321)) (node (lf 1630403) (lf 1117010363385823296) (lf 1630403) (lf 1630403)) (node (lf 2040037) (lf 1153040261392826382) (lf 2040037) (lf 2040037)) (lf 3359067)) (node (node (lf 26940786663461) (lf 7895990182247599030312) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641320629) (lf 7305793448880598712356) (lf 136905641320629) (lf 136905641320629)) (lf 107213926793244))) (node (node (node (lf 11074084997) (lf 1116988376039227438) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 7527082325669036064814) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 140754334679156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1062968271664152664) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 43433863536647) (lf 1117002669690388552) (lf 43433863536647) (lf 43433863536647)) (node (lf 1564861) (lf 98962489589812) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 319523) (lf 98961281417244) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1117002666804510792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 7305793440084505690132) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 12416524425) (lf 7896125290236420390952) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472097415308) (lf 1130512369127571492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826975260727) (lf 1107975676206120996) (lf 69826975260727) (lf 69826975260727)) (lf 5235040284))) (node (node (node (lf 4764852231) (lf 98962489499700) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 963865983540789294) (lf 134702591025301) (lf 134702591025301)) (node (lf 136903762043081) (lf 828752500516749320) (lf 136903762043081) (lf 136903762043081)) (node (lf 3482023) (lf 1062957271447371844) (lf 3482023) (lf 3482023))) (node (node (lf 1155209) (lf 1144026468625399884) (lf 1155209) (lf 1155209)) (node (lf 4094074909) (lf 7896107283534492270646) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 8707836057283482812428) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 99517413499013) (lf 136347495432220) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 136347495694414) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 972859988790083606) (lf 69826438291535) (lf 69826438291535)) (lf 3309941)) (node (node (lf 59926672416781) (lf 783720898397323308) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791060552) (lf 140754334040102) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310421719) (lf 1062950678270148646) (lf 140204310421719) (lf 140204310421719)) (lf 92369916002344)))) (node (node (node (node (lf 1106053) (lf 94568939257900) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 918828887084367916) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854691524) (lf 17181925560) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17249018103) (lf 107757508788272) (lf 17249018103) (lf 17249018103))) (node (node (lf 11342520455) (lf 112155286855744) (lf 11342520455) (lf 11342520455)) (node (lf 101717107859607) (lf 9371909855430677545006) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 140749837500424) (lf 6510338135) (lf 6510338135)) (lf 3522841)) (node (node (lf 3691175943) (lf 92363272028188) (lf 3691175943) (lf 3691175943)) (node (lf 1441187619047702576) (lf 1117002666804314176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892551) (lf 882783596853985294) (lf 1892551) (lf 1892551)) (lf 3457359)) (node (node (lf 96218610196615) (lf 136347495694364) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270217) (lf 137998104920076) (lf 14564270217) (lf 14564270217)) (node (lf 7852679251) (lf 972867685371478052) (lf 7852679251) (lf 7852679251)) (lf 3441023))) (node (node (node (lf 872488965) (lf 819750800632234030) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 94564443078700) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038389123694614) (lf 138004547862608) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 25502318652) (lf 107764488208452) (lf 25502318652) (lf 25502318652))) (node (node (lf 42333143932933) (lf 139646432968739) (lf 42333143932933) (lf 42333143932933)) (node (lf 136901614280873) (lf 1116991671687970868) (lf 136901614280873) (lf 136901614280873)) (node (lf 876645) (lf 9076861008551869251592) (lf 876645) (lf 876645)) (lf 3260711)) (node (node (lf 153937533648904) (lf 819750793317302300) (lf 153937533648904) (lf 153937533648904)) (node (lf 11953940561512800755778) (lf 1144050653250650176) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2040009) (lf 738671705970737172) (lf 2040009) (lf 2040009)) (lf 3539291)) (node (node (lf 10920688686960707141640) (lf 9371756729744811786280) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12248998395249496195084) (lf 138001058529300) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712114357) (lf 1153029267752779812) (lf 16712114357) (lf 16712114357)) (lf 107214463729692))) (node (node (node (lf 13221601413) (lf 98960341893155) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 9150395804158429397038) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 630578719991365640) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067257) (lf 1071986466035187820) (lf 17249067257) (lf 17249067257))) (node (node (lf 1216014783430647818) (lf 112155421147171) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 1564851) (lf 9150548929844295155764) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 891789696731316236) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 1368227) (lf 1144013269854748700) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 112156629123148) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693613) (lf 9076861015148939018260) (lf 7315693613) (lf 7315693613)) (lf 3244397)) (node (node (lf 90068884478223274941366282) (lf 963862685006020648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197523471) (lf 1130534359360454692) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 1153040262869221412) (lf 69826975031351) (lf 69826975031351)) (lf 117660831105052))) (node (node (node (lf 9597689991) (lf 1144013272338382900) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 828753600028393480) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 1153040265016705092) (lf 3211529) (lf 3211529))) (node (node (lf 3422724115) (lf 6443089987) (lf 3422724115) (lf 3422724115)) (node (lf 499741) (lf 918834384776822838) (lf 499741) (lf 499741)) (node (lf 1876133) (lf 6051207674188580175886) (lf 1876133) (lf 1876133)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 963880277192015900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852103) (lf 1144031961552781398) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538450182190) (lf 882787995705966614) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3309943)) (node (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470512451469747699730) (lf 16844980272) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310192311) (lf 1153029267886997542) (lf 140204310192311) (lf 140204310192311)) (lf 918841537642201128)))) (node (node (node (node (lf 1597573) (lf 918841537910636588) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 1116987273641459756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269451923604) (lf 1130533261996294212) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17249018101) (lf 1062958370958917680) (lf 17249018101) (lf 17249018101))) (node (node (lf 13490266249) (lf 5235040320) (lf 13490266249) (lf 13490266249)) (node (lf 135801968418983) (lf 819754092523339828) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 8707745983091911983112) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 12282159251) (lf 1144006672784883740) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 112156629106752) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 140749837549582) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 127005875364007) (lf 6641602578033813061672) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 1130534357749841932) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 1107975676205858852) (lf 16577880243) (lf 16577880243)) (lf 95668450910254))) (node (node (node (lf 1409392645) (lf 900815593925050414) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1130534362850115672) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975227999) (lf 108863999836230) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 13758472331) (lf 918844288233209928) (lf 13758472331) (lf 13758472331)) (node (lf 136351858475176) (lf 900818887963639860) (lf 136351858475176) (lf 136351858475176)) (node (lf 843811) (lf 6051207673089068548108) (lf 843811) (lf 843811)) (lf 3506473)) (node (node (lf 1279055281468424212) (lf 95662746484764) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11953940561512599404548) (lf 9150503904843137646664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117019166727536808) (lf 101165002260500) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3440993)) (node (node (lf 92919941079177) (lf 1144006672785080360) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 137998776008726) (lf 130306960629957) (lf 130306960629957)) (node (lf 69827109511283) (lf 8781541981979301953572) (lf 69827109511283) (lf 69827109511283)) (lf 10939269148))) (node (node (node (lf 7231862348606289805445) (lf 900827139937992756) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740197) (lf 819750794927980590) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 7231790284410349322248) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 140753998643318) (lf 3195139) (lf 3195139))) (node (node (lf 1171591) (lf 963882476215304227) (lf 1171591) (lf 1171591)) (node (lf 2056371) (lf 9372062981116543303732) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1071957875780075532) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 29140078370853) (lf 100062001020956) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9150548943038434689100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 7305649325995941199894) (lf 15906726061) (lf 15906726061)) (lf 3285391)) (node (node (lf 11745452171) (lf 963862685677174824) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 138001058676774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140204444672243) (lf 101166210220070) (lf 140204444672243) (lf 140204444672243)) (lf 136350381572124))) (node (node (node (lf 10134610055) (lf 100066497511478) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424645268) (lf 9150485876150976970798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 101164196954120) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 140750776565830) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 139646433083459) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 9371864823832450269238) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 7231862345302922264590) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 8412526040113556504708) (lf 112155421147164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 1153056754604359702) (lf 17114718439) (lf 17114718439)) (lf 3539321)) (node (node (lf 846771849111306380) (lf 7896017206044386557996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 138005084799024) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 1153040263003439142) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 92365419511843)))) (node (node (node (node (lf 1597575) (lf 94564442800163) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 900814489917128748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 138001997496390) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018073) (lf 1062968266563715120) (lf 17249018073) (lf 17249018073))) (node (node (lf 5033271307) (lf 117653516083264) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925158) (lf 819754094670823476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2089183) (lf 7969885227341442498568) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 14429905047) (lf 94562295316508) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 6443089984) (lf 581699) (lf 581699)) (node (lf 2040039) (lf 972855590743834638) (lf 2040039) (lf 2040039)) (lf 3408215)) (node (node (lf 8486285992611741450374) (lf 7895981175048344272936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 137998239137806) (lf 1679437) (lf 1679437)) (node (lf 8121131109) (lf 101166076264484) (lf 8121131109) (lf 8121131109)) (lf 136350381572163))) (node (node (node (lf 4630683653) (lf 963865988708352046) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 9372062976718496792620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 1130538762238869612) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884026638398) (lf 118759604551760) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 112711552835717) (lf 963880277192015939) (lf 112711552835717) (lf 112711552835717)) (node (lf 516147) (lf 918833286473154612) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (lf 3506477)) (node (node (lf 1826967) (lf 1144009971319816220) (lf 1826967) (lf 1826967)) (node (lf 15369576645) (lf 1144024264971239496) (lf 15369576645) (lf 15369576645)) (node (lf 15906726091) (lf 140747420860436) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 11342766217) (lf 900812290893873192) (lf 11342766217) (lf 11342766217)) (node (lf 990904631520952460) (lf 1130494776941264932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528440279127) (lf 972867685371740196) (lf 66528440279127) (lf 66528440279127)) (lf 109955995164700))) (node (node (node (lf 2617319431) (lf 107214463942708) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 675614714117668872) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 8781541999571487998020) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 112156629106755) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 100062001102902) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1153029266142167052) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 99517413531813) (lf 112155286831132) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 9372062994310682837068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1067481769849749676) (lf 7305658333195195957270) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178869)) (node (node (lf 1417261) (lf 1144006672785342504) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130522264866586662) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204444672183) (lf 882806693175001126) (lf 140204444672183) (lf 140204444672183)) (lf 139646432993308))) (node (node (node (lf 13355901063) (lf 107214598307894) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 9150503890549486485550) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 140746615554056) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 1108015258624950352) (lf 3162383) (lf 3162383))) (node (node (lf 1946329107) (lf 1117010363385823299) (lf 1946329107) (lf 1946329107)) (node (lf 8523341879) (lf 9150548930943806783542) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 8707601871202370748430) (lf 7449927751) (lf 7449927751)) (lf 3260743)) (node (node (lf 56627600613383) (lf 1144026463994478620) (lf 56627600613383) (lf 56627600613383)) (node (lf 12101460473106039078920) (lf 1130511267736879112) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1144045712696983726) (lf 7305658340891777351716) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391869)) (node (node (lf 8707709974640019669132) (lf 819749694476828716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14161584277) (lf 138001864130628) (lf 14161584277) (lf 14161584277)) (node (lf 66528440393817) (lf 108863999754288) (lf 66528440393817) (lf 66528440393817)) (lf 1116999921246863400))))) (node (node (node (node (node (lf 548871) (lf 878300894926897196) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 9150404810258172526636) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449493) (lf 138004682702958) (lf 16443449493) (lf 16443449493)) (node (lf 141303956300021) (lf 135252279214128) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 2751537157) (lf 109955995164736) (lf 2751537157) (lf 2751537157)) (node (lf 11437512784544503480342) (lf 1144009971320078382) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126021967398977738) (lf 1062950676256882696) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3408153) (lf 9076870070726705397868) (lf 3408153) (lf 3408153))) (node (node (lf 98966046916740) (lf 139646433230915) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564847) (lf 109956397858880) (lf 1564847) (lf 1564847)) (node (lf 13208400242012120989734) (lf 828753600431046670) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 117654187327516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1130534357481406472) (lf 14564270277) (lf 14564270277)) (node (lf 17181819116) (lf 882795691481890852) (lf 17181819116) (lf 17181819116)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1116999921515298860) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 9150503889449974857772) (lf 26941189365801) (lf 26941189365801)) (node (lf 103366625961301253300994070) (lf 1130538759688732742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089211) (lf 140753863868464) (lf 2089211) (lf 2089211))) (node (node (lf 24740957888523) (lf 13087014976) (lf 24740957888523) (lf 24740957888523)) (node (lf 101717107974313) (lf 98961281515572) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520556818512) (lf 1071931485487497224) (lf 193520556818512) (lf 193520556818512)) (lf 3162407)) (node (node (lf 5972860937) (lf 1116987273641295900) (lf 5972860937) (lf 5972860937)) (node (lf 1663171) (lf 1144031961552699456) (lf 1663171) (lf 1663171)) (node (lf 1876169) (lf 9076861011850404134926) (lf 1876169) (lf 1876169)) (lf 3391835)) (node (node (lf 22542605918217) (lf 783718700582027304) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 140754333843470) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662517) (lf 882795692287361060) (lf 16443662517) (lf 16443662517)) (lf 95668450738204))) (node (node (node (lf 13221568645) (lf 1144009971319816227) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 810743595673223214) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 140754334695542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 1071975470918910040) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1215997189164187654) (lf 1117002671837872200) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548467) (lf 1116991671688085556) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 9076536751577721241612) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 352291) (lf 963869282075574300) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1144024264971386952) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 882786896194338836) (lf 7315742797) (lf 7315742797)) (lf 3342691)) (node (node (lf 828755251310133384) (lf 918826689403387944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028331806791) (lf 137999715794980) (lf 61028331806791) (lf 61028331806791)) (node (lf 65428660084791) (lf 140748494864420) (lf 65428660084791) (lf 65428660084791)) (lf 13086867484))) (node (node (node (lf 2617434119) (lf 107214464090164) (lf 2617434119) (lf 2617434119)) (node (lf 103915996881045) (lf 95663954591790) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 7305649318299359805448) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1071964470836330564) (lf 3514795) (lf 3514795))) (node (node (lf 9530605704) (lf 117653516173379) (lf 9530605704) (lf 9530605704)) (node (lf 499765) (lf 900819987475267638) (lf 499765) (lf 499765)) (node (lf 1941733) (lf 1153040261258608652) (lf 1941733) (lf 1941733)) (lf 3522881)) (node (node (lf 125906229502117) (lf 139646432968732) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 139646433230926) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 140747555078166) (lf 69826438291503) (lf 69826438291503)) (lf 3162487)) (node (node (lf 59926403915789) (lf 7895990184446622285868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 16845832240) (lf 1728595) (lf 1728595)) (node (lf 140204310421687) (lf 140749837746214) (lf 140204310421687) (lf 140204310421687)) (lf 900812295390167080)))) (node (node (node (node (lf 1138821) (lf 107213926957100) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 94563235004460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990910679371776148) (lf 1130512371275055172) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712130777) (lf 140750642249776) (lf 16712130777) (lf 16712130777))) (node (node (lf 13490004103) (lf 112163272884288) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669479) (lf 1116988373153349678) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338127) (lf 7305793433487435923464) (lf 6510338127) (lf 6510338127)) (lf 3375389)) (node (node (lf 5838659591) (lf 900812289282998300) (lf 5838659591) (lf 5838659591)) (node (lf 1441187619047702576) (lf 1144024264971190336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892519) (lf 972855590743572494) (lf 1892519) (lf 1892519)) (lf 3178833)) (node (node (lf 100616656707719) (lf 139646433230876) (lf 100616656707719) (lf 100616656707719)) (node (lf 972888033719779464) (lf 138001058463756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852679219) (lf 1062939679261065252) (lf 7852679219) (lf 7852679219)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 95661806960675) (lf 1409359877) (lf 1409359877)) (node (lf 11215908654132681343016) (lf 1116987273641574444) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441748119) (lf 138004682096720) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502253116) (lf 972885284000301124) (lf 25502253116) (lf 25502253116))) (node (node (lf 42334217805837) (lf 139648916504640) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717040857256) (lf 1144013269854847028) (lf 101717040857256) (lf 101717040857256)) (node (lf 827459) (lf 6051171644292049518604) (lf 827459) (lf 827459)) (lf 3309863)) (node (node (lf 153937533632520) (lf 95661806960668) (lf 153937533632520) (lf 153937533632520)) (node (lf 11953832472922519257092) (lf 918844280381472840) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2039977) (lf 828752501322055700) (lf 2039977) (lf 2039977)) (lf 3318163)) (node (node (lf 1333091880732508196) (lf 7896026211044618059816) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12249124497688531386380) (lf 1130512368053829652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443547829) (lf 891802891542118436) (lf 16443547829) (lf 16443547829)) (lf 100066497314844))) (node (node (node (lf 11074183301) (lf 98966985769012) (lf 11074183301) (lf 11074183301)) (node (lf 11363464594523139899412) (lf 9371756733043346669614) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526963769431) (lf 639585919246123016) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059064) (lf 1108015263054217324) (lf 17249059064) (lf 17249059064))) (node (node (lf 1216014783430647814) (lf 112161125417036) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564843) (lf 9371909858729212428340) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 972854491231944716) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1400995) (lf 100059853537308) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 1117004865827618892) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005)) (lf 3309933)) (node (node (lf 11745468587) (lf 92365419823144) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465414) (lf 1130538757407031332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 65427854778423) (lf 9076861023945032040484) (lf 65427854778423) (lf 65427854778423)) (lf 10939531292))) (node (node (node (lf 10134560903) (lf 100066497396790) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 900815588220796974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 7231871349203642138632) (lf 778267) (lf 778267)) (node (lf 3227913) (lf 9076861041537218084932) (lf 3227913) (lf 3227913))) (node (node (lf 5570207763) (lf 13087014990) (lf 5570207763) (lf 5570207763)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 8412526040113757855906) (lf 109957605818396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 9372062999808240975958) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 1153030366324899862) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408249)) (node (node (lf 130303739125925) (lf 6715425585324827770924) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761491) (lf 138003205521456) (lf 1761491) (lf 1761491)) (node (lf 9372063017957968363734) (lf 891803991053746214) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 92369916117032)))) (node (node (node (node (lf 1138823) (lf 94568939372588) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 1144008871808335916) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854576788) (lf 1130534361507938372) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114393) (lf 140750776483888) (lf 16712114393) (lf 16712114393))) (node (node (lf 900812293645844612) (lf 13086867520) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322663) (lf 7379517383576880857140) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604047) (lf 8781532959386884407304) (lf 8523604047) (lf 8523604047)) (lf 3490077)) (node (node (lf 14429642899) (lf 783720896249823260) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011888) (lf 1117004865827602496) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577781959) (lf 7305793436785970806798) (lf 16577781959) (lf 16577781959)) (lf 3277139)) (node (node (lf 127005338427527) (lf 7379472340983537303592) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 1130538755796418572) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 140748494602276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939293760))) (node (node (node (lf 2483134469) (lf 900827139535339566) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 140754334449752) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640414) (lf 972886383511928902) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11610988677) (lf 109962102161480) (lf 11610988677) (lf 11610988677)) (node (lf 136351858458792) (lf 9150485879449511854132) (lf 136351858458792) (lf 136351858458792)) (node (lf 942147) (lf 6125057699778824273932) (lf 942147) (lf 942147)) (lf 3309867)) (node (node (lf 1279055281468424204) (lf 963865983540641820) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 13758963909) (lf 9371864833728054919240) (lf 13758963909) (lf 13758963909)) (node (lf 1925227) (lf 972858889278455828) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 11342766245) (lf 7527172394363048755240) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 138001058545686) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511271) (lf 9002902910864219226148) (lf 69827109511271) (lf 69827109511271)) (lf 4496818204))) (node (node (node (lf 1105927) (lf 918833290969448500) (lf 1105927) (lf 1105927)) (node (lf 101716973740181) (lf 7896026214343152943150) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 891820483728162884) (lf 3219847) (lf 3219847))) (node (node (lf 11745222791) (lf 963882483530252364) (lf 11745222791) (lf 11745222791)) (node (lf 2056363) (lf 918834384642506806) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 140749837533196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 1116992771199516700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371909871923351961676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 738672807629848598) (lf 15906676941) (lf 15906676941)) (lf 3309935)) (node (node (lf 15772016811) (lf 9150548923247225389096) (lf 15772016811) (lf 15772016811)) (node (lf 44535523156041) (lf 1130511269750145062) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775538391) (lf 91264834207782) (lf 136905775538391) (lf 136905775538391)) (lf 136347495456796))) (node (node (node (lf 11208351879) (lf 100060793167926) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 918829986730311726) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 891787497708060680) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 1153040265150922822) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 139651063988302) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 100062001217590) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 7305649321597894688782) (lf 15369543845) (lf 15369543845)) (lf 3162439)) (node (node (lf 1368103) (lf 963882476215304220) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1130494775062216712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 747687701318516772) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 1062952877763674276) (lf 810742497369554988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 138005219033136) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 9076861025044543668262) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 92369916264488)))) (node (node (node (node (lf 1204363) (lf 94568939520044) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 9371846803936382615596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1130522267014070342) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249018041) (lf 1071975465952673840) (lf 17249018041) (lf 17249018041))) (node (node (lf 11476770955) (lf 117660831105088) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 9150404814656219037748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 8707754990291166740488) (lf 53332690018385) (lf 53332690018385)) (lf 3227941)) (node (node (lf 963870385950048390) (lf 900814488306286620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 136347495546944) (lf 614467) (lf 614467)) (node (lf 1892553) (lf 1107963581578215438) (lf 1892553) (lf 1892553)) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 774711501327269928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 138001058480142) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121131061) (lf 972878685588357156) (lf 8121131061) (lf 8121131061)) (lf 92369915805724))) (node (node (node (lf 4630814725) (lf 95668451147822) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 6715425586424339398702) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 140754334613612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884494345342271550) (lf 130854232637520) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 918828891447050372) (lf 963880284506996808) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516123) (lf 9150503893848021368884) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 122058542596238) (lf 819754091852234780) (lf 122058542596238) (lf 122058542596238)) (node (lf 13490495621) (lf 963880277863219272) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 972878684514615316) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 101716168319113) (lf 9150485872852442087464) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062962225558880396) (lf 137999715532836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528440279095) (lf 1062939679261327396) (lf 66528440279095) (lf 66528440279095)) (lf 109964249595932))) (node (node (node (lf 4764803079) (lf 963869287243235380) (lf 4764803079) (lf 4764803079)) (node (lf 134702859493557) (lf 900815587818078254) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691900407449987498056) (lf 828744803935240200) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935))) (node (node (lf 9597722761) (lf 112163273048140) (lf 9597722761) (lf 9597722761)) (node (lf 4362575901) (lf 1116992771199598646) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 891789697402585100) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 95119098552453) (lf 5235015708) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035937878814244998) (lf 117654187327566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 747680006884605974) (lf 1957999) (lf 1957999)) (lf 3195253)) (node (node (lf 59926403964941) (lf 6715398563727063498796) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502292552) (lf 1130533259983028262) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775440087) (lf 891813892429758502) (lf 136905775440087) (lf 136905775440087)) (lf 139651063988252))) (node (node (node (lf 13356032135) (lf 1116992774085738550) (lf 13356032135) (lf 13356032135)) (node (lf 11437260579116744491030) (lf 9371864819434403758126) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056415) (lf 882806691161735176) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 140753326932048) (lf 3211535) (lf 3211535))) (node (node (lf 1946329093) (lf 1144031964036055126) (lf 1946329093) (lf 1946329093)) (node (lf 8523341871) (lf 9371909859828724056118) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 8781388847497343172622) (lf 7449927719) (lf 7449927719)) (lf 3293511)) (node (node (lf 30239724199943) (lf 117653516173340) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512069) (lf 1130512367248523272) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 747687703466000420) (lf 1958125) (lf 1958125)) (lf 3416479)) (node (node (lf 1062952877763625100) (lf 7527091331768779194412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482329) (lf 138001998348358) (lf 16443482329) (lf 16443482329)) (node (lf 206716307161204) (lf 12348686384) (lf 206716307161204) (lf 206716307161204)) (lf 1144006675268616232))))))
set_option maxRecDepth 524288 in
private def p27199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e3e0d48d8a9f17017c18e814d0a1e3bdc0cf8d57051e37147ad86f90ef21bb47c58f8d824a36f27c5c31d0b8e048429b8d329f073e0c6ce4f89841215ba7c3c28f033d030e0618f858b0a371a21dc5f50532355a061c0c30dee36f47c28d7f00ba10ec33687790dda1a941bf8da71ebb0c6c7c3443b8a1a0c945e3808b024a049c01580331eba355c6998da706fe13ac1a2836107de10241d9843b090d3e1e01983329f0b1bdc7bccdbd0a1a3de27c1c61f1b8d3e061bf835e9e433c843764f778066111a37bc50d064a0e0c1af40c39b7e36bc06186f68adb051428281868343143c77b40c380be171c04586730db61c0418e80c31afe06846e28f5b0ada355a7bac61d1b8d15b62878ef71b3914de20283331b4d068602f85c7011619cc36d8759018635fc380860f03420a3c6ce41a18a1e05340d082011b8e14dc27e85831b8114de18e8357083217cc31986411b8214e42b640c380be171c04580c30a6d171e019802f1eed14de6e28505028a0c745e3866d0ce619c43bc86db0e5e1d0438086af06ae061c0c285c7040212e429b85391b8214242be85830616127432340c380be030c6ab8f751efb022c09080331eef34cc2028da69eeb14140a286710e5e3e046c540c38a0a051402f831d086e3674148811f01d203c4699802f01163c7433686710ef21cbc32a86af00160614061813919f11bde6de86f71b3a3dd46bf850f1eed3dd66de8daf1eea3df46c54f818d5e06141048f7f9b82160c6e34f7d8a0a051402f831d08aa0d5c37f81390e5e33e43578f7b840e06127a9c31d028a14140c3835704ee10642fa46f79b7a36747ba8daf1b7a3dec6bf83fd0c220a4415a8d8b0c22141402f80830a62231446381271a6603c409c8cf901ce3d4c024809900510ff66d78505028a36f402f8dc51ee61bfc37b872f0eee1abc3358187011609dc13e81270066355c6998da701e2047c09e83fd087d3dee6de850f1ef336747bbcef71eeb04946ab4f73863a140420d83569ee3162c2e94f6f86663db676386f89ed71b6c3804f698e5e1aba7b3c47d077510c6266857c885f10c421784869ecb0f346e04f6380f635fc03e8daf0a0a01d467c800300023d4a7b0c2090309111e18d84e106651116222847b088d3b6e03f8eda9ebf0fbc2214f5d806200b46604f5b8a0210941ab42a380de025a150c2a1059a0a8a7acc4e90c2e14d27abc4e90c3214d27aac0610136002a7a9c145040e06140638f518d563d3e3b486809e9b10d41b0460b8b26182c2fa435b864a0d6a342c7550d093d2e03c835e84eb058c082827184ea0b1c1384ec580fe3b127a4c43306b53d1e17082eb13e13d162ee8ef49e87052c025816c9e8303c408346bb8eb61aea79fc1cb042505d627b81749e7b0ff42434f3b86020a6a360c6c10425055e0a1803703ce055a2fbc6270c9d17ce2f984c70bed3ce628c81a08db30b0c37486d89e6f0a0c79ac78d0d9f1dcc3674f338a2219042f84f3187e2165a3afc6f90ef21d7a797c14f03a200a278ec05f1e393cb600d84d69e5714141aac31d06a93ca618e806b06ad1d8e3aa87629e4f053428a84d69e4b1b9c3354f1986de3c62791c1b90a2a01c40ce469d81161a74790c7790cd93c6e3bb86c29e333c6478d808a9e3f3c4c3874f1d863a0d5404586f71e371ddc3354f19863a051435386f7030e17041ab4f1785861b743c486d28efb0bdc18746618efa198439984a49e2b0bdc188478185be0c423b8c7810c02198e331877086630c6c1984351863a0d42789c7770ded3c460a181569e1f0e4c1d64649893a0c2c3244f059e0a1292786c489066e0ef2777c2f71ddd3c2e2dc86369e130bac2a7862e9e0f129c782c3131e071ce439d86e49e03052c02284f504c606fc0b946578016195c32a436380fa0d8a77fc4a71dfb18f477dc7870e611a263b9868886c70c9421e851706c53be6184864a9def053414681bb033d3bd618286449de7091c16c4ef189120f02777c2e106253bb6078811e8c97189c3254eeb8646052c02980289dd30fbc2434ee786fe1a923a8c7770ea13b9627b805306893b8e39786f29dc31de434e46a58a1a3b7a079c0f305b1197e32f86a48e471d54391435d864a0d7276fc32506bd3b6e1928eda9dbb189c0d085150a32192a76dc51b06bd3b6628c819e9daf05340d04ed5839e088a769c489081d3b4619283629d9f0c9428d83629d9b053428d81a09d970fbc20a4ec98dde19e63b486788e171e24385474d8ed21d32763c7790dd93b1628d819e8e371e2438d470d8d221cca332c6650e191ae63bf86b89d873a5439946a38de61cbc35147218dda1de43904ec18d961dcc34946458c4e191275fc59f05ce18b275ec6cb0ee61e0275dc1cf043d3ae618b87829d6f02942a28eb09d6b14442f84eaf85ca3aba759c14f02a20b62758c1cf03f53abe2cf862c9d5b3a6c1884eab8dbe1a463bf86909d533a6c1874ea782ba0bbc0fa4ea5864e0ca42434ea381f616642084ea180fa0d7a74fc23f1d3b073c17782d8826b04c409a4e9b9d2a1b7a74cc23705051cfe34d86e78eee1a9a334c6690dcd194e329873f09711b0631e878f0eb61b0235fc7890d7d3a5e1f784109d2b1dfc3be47878f121e1a749c0a503f53a4617781f69d1f0c4c333c7870f121b7218bc6670d2d0c5618b82b906293a3609882df0269) (q (ReplayFast.packedGroup 6 0x14343ac8d570d4f1a9c7c64759864a01f421e83608d4f01d428683250d4e030a2e9c0750a1a0c9406183650ba635fa3a5c48908210d7e039835e8d4f0d947a4468380ea030c1b286a48ba701fc1af447589223bfa03acdaf08ea015c03a85fb0d0631a4037807100da355c6bf8cf9028a14146ce86230c2218646de8dc51b86107413e858b0ba61dac3aa86ad0312081c6c5468380ea36bc06183711eea36f203ac47500ae36bc18e807518d201bc038806d1aae35fc67c81450a0a1a0c284850b1b82371410683cd084a09f477b46839b1601d46348d9d018636bc0e283650a6a139c6df847500da33e40388d7f00ae3dfc1038505079a1a9c3ac86db0d06033a353c3cd0d0314e42b7442f8972371c2c185851f3d01d623a8057001a00746d780c306ca2f1c1b8836b1b7a369c2758405068a34cc24486a709f2143c2848d7f1b8205146c581a9041204840c28d570d5601d43b48cf90d020f34065809b19820ecc21746a79b5e030c1b58da706e236f423a801d001a13ac1b28345091210146998057178e14d40d18d9d0376362c6bf85050242355c03a8cf9040e3dec35387770d8608c421783b307623d5466046f38ef21d2a23acdaf01860d9423a8d9d0c461bca77bc1891dee0d623b6c1bd012d1d4e27085a088eb36bc06183651b3a11d4379cdbd06e20da46348da7038a19f602380968ce31ddc33e45378ed21d4a23ac31d01860d946c58671038a171c04b8d33008e01046d38cc10a6e13e428785091afe11d46e046ed83ca13741d48f5288eb038c15a8cf904ee0f3423a453781860d9429a84d909ce36fc0f283a90a6e1bcc397874f0aa214e47bf467198d2030c1b58da7080a34cc338850f1afe362c0d481211aae13e402f81450a12370410481850d561da434084eb06ca1bb40268cc1027233e404d80c68ddb06a437646719b1631a433880c306ca0dac6d384eb0a6a06ec6bf81a30dda013437bc13901cd1bb6282832300be2f1c1a28489085e0ecc1d88cc11b7e079409c8cf9040e3dec369cf1b046110be21784688ce3030c1b58da7080a34cc0908d568b8f010c04b453789d6369c26c803d06690ace3c486d30585030e06182b300f233e40398c6900fa355c03f8d7f00ae00747c68d8b070614340d48f7d0ce21cbc3578f7b0a063d246e2452b8a56135a159c0c300ae36bc6ce853700de01c46ab8d7f056614142fd86230c2218646de8dc51b8610747b9858b04fa1db2159c0711afe01b467c8d8b040e015c0378d570a0a05140e2831d0b8e36f420e83570df21bfc3bc872f0dda1abc0c4827704fa0acc6e2850b1f26369c0918d3304ca370c223803901ca33022e3c0711afe01b467c8d8b040e015c0378d570a0a05140e280e51982171c69986f71f3a062432ac2770569171e07580350ca914de0618daf0a6e35fc2828c690b8e3d8c6c54fa58b1617f42e94fa385de09ca7b1c07519f2015c0d48f7b0d4e1ddc3358f6301153e7e6e085391b7d3dee0a281a91ef5171e6348d57024a36f42e385371b5e35fc02b8f8f0116141418e86730ce21b6c39787010d5e0d5c088856c9f07164c2f7453798d201ec6ab85371f193dbe1e68f991ec914de03d8d571b3a06ec6d780570b8e188c0908d33056a0c741478dc51eb61be43bc86ed0dee14da7b2c4fd079a0d521fec3251ec9030e0618c6907fa3dae192850d1ecb0e141af4ec5829a3b1223ac14501ca038c6608cf90136081c0318189082f3d4406543fd9f060ff2209c41308ea105a1fecdaf018631a46ce81c51ede355c0d08d7f07fa0e347b58dbc87fb3dbc6ab81a11afe071404b80471b4e00ac0e2850500d6051415a80e304ee362c67c820703121ac41fe86db09b21c0429a8f2b0a123d927b7c1c5063a01a47b7838d071636f46d38123083a34cc0728cc10072038c6c58cf901363e8c6bf8505040e0d5c7cf86fa9f4701a418e814d0a1e067c1478dc51eb61be43bc86ed088e370c7d0c265056d3dbe03481c5063a025c009802b008e010c0208da71a66330407580e31b1633e432a8d7f0a1e067c29a828f09b237147b78f5a9ed701ac0718d8b19f2081c15a8505028a09dc14881891b8a1ac47b58f729f3f1da434080c69eab07946df465580d6051418e809b040e3d5432a87790cfe031a7cec31d0d521de43768537080a00e46d34f9b86aa3e660658f979e9e1bea78dcf1b0d4d3e4e1c58f929f230a4408f476d8dfe1db42e946f7880a101c37b8da69f0b0a4415a4f81856e0ad41818f6984ba095c16c4f538a7215427a6c50d064a0e0c7a64ef79ed21bfa1dbc3b70766121a1fec31d0d521de437683328187030c7c183fd1f220ff40d184d90a1e14d46ce8ef71aae3d4c6d384dd1f0a36fa7a9c3871f190ff67c183fc8def13846e1443b8baa135a14bc05f1ee50a5614a829705b10ff67c28dbf09ba369c19183fd0a1a3e021fecdbf09ba369c26d8dc31b5e10ec287850b1afe100c1fe443b80be36fc26e8da709b6370c2018dbd0dee19cc36d87011ee637142c9843a8def022c0928127005636746ab8d3304ca3d0221dc4af095619cc33886db0e5e1c0435783571ea6106420e843b1afd030e37b80c29f171de43a084b88edb1cbc3b64f79829a067a3b3c7770ecd1bde7c88f8b0dee3de27cac50d06fe3e4e27585348def1bdc7c5cdaf034636747c58f919afe) (ReplayFast.packedGroup 6 0x1dac6df8d551afa362403082070eda3c64284877301ca32fc04d8d9b1eae36dc0c48da50072111c3758671018d1db66df8d7d1b12081c2558d5500c201d41ac80e5197e026c3b68d81819619c438783e08ed7068c0e28d81079235e4032876b1b0936060e28dbf1b35102e04d840a8a07081c0c2435986b233fc2814d33838a33ca67fc62308d1105e2828207082d0b1616282a48cb31964065476d873a0e946d28745808e1aae27583448a070d643bb8da28307060c067440b840e1d521acc07508160d6467d8dbf06da33da205c745008e01c43b6435980ea1d142558d331b7e33fc27581c500c203947a68dad01363d440c4836d079236046e58505040e10940658f9706b106262758f5100c236c46be82070a0636e4798827d03121aac3568f4f0e4a032c0918f191a62142420585351b6e17ec7b84f518a16184429a450389f2140c29a86111b7134ce03a8dbf1a653d366c6836d1b113d2e28586091f053d2612280f88cb33d3c32c4f3d881e3ce624083bc9e63107420f8db89e571c4c37747459b7e1d12791ccb5083a330a78cc3cb079236d26dfc07306b936b665f836d1985356624e813e9a67366c1b68d9e99ff35641b68d548f130e5c051477985a60a92357c65d0d5d12ae03a806f0f1200440158047008236b408f827719fe34cc2558caf19ea33c41d28cfd1b7e33bc66385050eb6142478c8cf31eae340427083310dd61b9c0c4822b0ef13c660c386a91d8e0cba67ec1a119e5331e6778dc71dee1bea255c3c900ca3b7467e8c690a1e067410080cf0cfe3d3c76386fb06aa12ac2808dab198e3c3e1d2833099fb01941e48cb71af633f404d80c91e1719fc7a78ec70df63bfe19884ab06a934ce67f8789002201bc08f8dad06ba0104023802b00ea33dc65f8da501360e946c48d330a1e0674100832f0dd61bbc3388679019a02c41e581e51b6a36ce2bf8db29a67362467b8cbf013609dc6be8d9b00c6081c14880c71b723d3c2818d329b5b01bc1ae8789008e01d43a2877700ea36ec1b38dac8c2f185c20a4ef98dde3bde38983e09dbb019477286fb1e9e0324067809b040e32e2699c6ab031133fe048878899fb32dc1d28d7a941736641d28cba8f1301bc03a835d012e068c0de81c51b0a35e46798d9b0a0a018c10383c9030a1aac7a780cb0136039465d477f80c6081c0c28f51019d1de66578cf10afe07e467e81e514151dde30e84688ee711a430e8dba83073d440c1476b8a0a081c3a4c7491b8d13c627883448ed33b9428282070e911d6e1e483c719fd1d560658f5103091d2638086b103091d1e28a819c8e8b1d146d883671b511d161b9836d1b49105e20b818886c3146c1b047438a063c6239dc3870cf91ce60a68edc8e5f01ec699472d80ba3dea395c31d1eb51c9e24a8f0a8dd30f64787415b8286056a0acc14302b104de0988136826704c4099432d86360cb2197c31b065d0cd618d8334831305140c44183828a060a1abc31d06ad06160a2818486a70c741a94359863a0d6234cc6e90d311a36374868c8e131cec39c46db8e761c22345c73b0d151ade36d86b68ce71b6c33946c98e5e1b2232ec72f0cb91bfe39786fe8cf71cbc33d47078eb61c1a381c75b0e051ace3ad86b28d971dcc36546d58efe1b52362c77f0d891c163bf87048a0f1e2428346d78f121b5a366c7890d991b1e3aa86c68cb71d5432d47258eaa1daa389c7690e2519de3bc867687db1ddc1f646518eee1942283c7490a0d12e63a384b88e331d1425c47178e8612e2238c72d08e11c5639584708daf1c9423846d58e4e11c21f6c71507d91b2638c83ec8d8f1c5c1f642c38dae0b0a362c6d5058508f6363823c8d6f1b2411e465b8d8a08f20e6c6b70399002e32d800a8cb3196400546518ca2002a32ec65d00153b96282806b07920d5276cc51306b53b360328f648adb01ac2b6429786e20a5a750c3251e9505d60a581749d3f18a4798415789be055a6e3c06b1e55165e314859683b7053c0ed46478c4e191a0cec14d0339066e0a6819a87370c9c1cd4173829605ca0b7c14b02dd05c60a58170833305340cc45438c56150a1b0c32506c105b60a5816c9b8b0bb4316434586460d12634c07b18d11d6628b8758834301ec0d046498c4e19226e1c07f1d9937061918ee49b7f01940358cee9b7b0b4c167829c9b5f00a4264819c9b4f0fbc21f4d9d8ce21baa0ffc2910c1507e60fc82c903fd362e0398ede9aff026c06546978a263b7a10cc3011d3d085634b82c30e761b5a0cfc1b900e205347918515042a08640cf4d3381e234ca6abc07103720d7a358c6db0d6134ce14c811e85130e5c1e0419f833e0a2416c471f8a221c7a67cc04707120a8a660c4991df131a60a682991db10d7e0a6835e978f188423447299d560c32341c31d0d0510262048f3c86670c6c1994187828a061a38fc6410bdd1a9e03d814d05323ce2341c41d06ad174e0a28f60885f11c438f87730e510d7e28c8f86818701fc767407580ea143419280c306ca10bc1af8c68885f174c7c780750a1a0c9406183650d0610bc2e9827d0d4e37123a0c07d1e990fee1fd8486885f01d4286832501860d942178dbd024a1a0e7508d56885f174c0a2805d178e371428181870d521de43a080750d0601f46ab81211a66101c2028dc31b4e162c270831b085d2f1e061836500ea))) (q (q (ReplayFast.packedGroup 6 0xa7a199c3330dea19cc0454ced882e32b41b2837506de0de47378e791d023e5403f846306b933ae4cc8d4c998f13fc02e820d011633167928184997f13f465ec3c71e39195632a8417195a388c0d481ab1bee393c6e781a1009e12d625a8d729417143431183830a69266620b8cad0242049c6b987411d01195620b8cad0caa373c0d58e228ee7105c656867586de39f232ac417195a393c32a8df70352388a32ac1a3082e32b427681a102e635cc13084b58242353220bc0e5197a39f47118ce9096a393c33a80470712025c02b807300e201b473c8df71a4e0f2404d84170c46195233ace2319d226646b98e6f063600e41d28a0b01c6349c04d80610cea01cc0388e791bee0d9c1e487728ceb26646b98ce91c46171c04b8d4d008a03ac6e7814303c2194433a80b094170e3425a4999896a0e3467484b5197a33e47378e23054601146e781f91416078473e83a5077e266265ec1c51c9d102e031840a997700dc0f08f10996f0e3402281c3054532d627a81729963011404b4a1b85de3ac225ac68509691d460388096896b39e474084b506da39f225ac7511cfa12d46e781c3008a13b40b98cb1143639e40a580e5079201941778e2319d207ec04d82d303a634c474385090a6a35ec737832309ae16b474f4cb1896a373c657c04503862e6e2768170943739f473c8095011e12d46e78045187a1d242768df702e6393c1c58e6f06ca12d46e78f0104c23a246a684e1007a0ccc3758f131dca1d460718d26896b038c73e8e23143635cc5058d27195e01bc1c5875107920f2c25a8e788ea30e2c0378e811c461a9473c836d03721d444dc4a1b81ca32bc0a98e2319d207e40f08cb11cfa286c03980471736393a50dc1091d0239e4222841d06da286a658c38b195f39bc01f84e51d02388c07180e51a4e39f4674837303c20e9404d8cc69737071404b4a0b834a1dae6fb81a11c9d1d460de8df68e93143c27687479ef206740b9821902e11cae27b81728d6b13dc0b8468580e63daa341c04502d912d634b8e86880301cc35243fb880a39ba1e2c03f06650efe1df847707890d66282806b04120f1c3a4421b8436145476b419f84361d1a0c4c303053d044e20083fa81d301a434140c7896a0624063836500ea0d6467b86b519da01a404a875119f610743b58d571a061cac37e868501d21d6c0728caf1af60e2c67a40e9973601c428a819f1ef209dc0918ceb0086097408380e902251dae25a8cf28ea30e3406346b5896a33f40c444b5831206f403880e50a1e067410080c707160e141c6836500ea1d441e480650ed6282c35a8cc301360e9401c84b48d6b01c40de850f033a080407283c91416019435a8f23196a0d4c37c86fb1d8e3d3c0658123000632c42238cc5197618647d046b580ca0f2404d803901961ad47a7841d0df60d4a505c0651aa633bc7cb83528ed71d440328075079206240de807101ca143c0ce8201018e0e2c1c68365034231a43b58cc31b96026c2808f9a8ed70f245058cbb00ca0f243b54a0b80ca32f46d5809b1f323dca3a8c18900e20394063838b070a0d9403a8da5197e0e943a88a0b196d1d461c583851b4a039465f8075074a0d943a88a0b9b1233fc6d94751837a01c40728cbf00ea0e9404d850f033a08046da87511aaa01846c04751837a039465f8039074a31a46dc84fb1b120f84388870f1d8e1d4450583309aa736a420e8d528edb026c3b64d7b80720e946994d4f894a1b543994d3387c21c443878ec71e263bfa3b6c3a50ed9282e2568a0a9a630194766820b1f3134be28c819c9a03091c74f4cef9aa632f40308d7e819f075c26b40cd819e00140664cb79d9e3c62505c20b0add0d660c480711d9d06260c48cef00ea031c1c28cf706ca0e2c67a83590eb6160c68243599b8e1bec38983e1074a0394657418980ea062450580c706ca03941c58cb700ca0f246bd803906b106265058075018e0d941e481889417031c50583851af933fe26e809b00720794663c0b11d920cc2505c075018e282c1c28f190b0636ea505c075018e0e141c58da51b120d943b980e5197d1dce10380630ed7026c1d28d808957144c768435981360e941ac84aa8ed31b5c34744ab8dd60cba1acc671019106e60318768818f01d42558359018e01c41b0877319da33dc03481b9012e00ac0238041008633d465783a50a1e1dac7ac8cf31a02355c2708d03066a3db439541b9837233ca3b9c0c700e20d841ac84ab00ea06f42878097033a00ac02380410086080435a8a0b079234c409187731b61282e03a84ab06b2031c0388361037a025c01580470082143c0ce82010d6a010c3b58cff00c2080403a8d991976282c04d876d81963674197476b8a1e06f43b58f5708251dae69781231b3d1ad66aa8d53196a0f24032809b074a12d678580ca8217040c07c40c786b212ac03a8dbf018e33b46778cf7096a1d6c2848d3301ca32bc0858cf31eae340435a8cff19f51ad62828067083a0d5c37d86fd0e261c9435a8b4108b60f9235ac5fb0c22340c13e8f70896b031c6df8cf706b201d40728caf198e042e1ce83a50e8a33d2063c3590956020c03a876b018e0c741e480650eda353c4dc80e5196e026c0d886b50d16032433f8f4f0df60d541a984b5083a042c32b8035025d1db6063807507920d640c4c0e51db9031e03a84ab06b2) (ReplayFast.packedGroup 6 0x3f162f58fc49fc70e541cb81da819f3acc06782d89fc3012c5cd4fdd85ee3f727efc10902ee0a12346c68d0ee93f7617a8a589fb7090c16c4fd9897e12ec2fa41fd83fa09ca34fc74d0d3d3f5e16c8eb303a6135a7eac16703f1007e00f811e9fa701b41d84fd180e206627e7c4611afd3f360b281f89f97095416c4fc98eba16827e3c49d0616192a7e2c5e709ad3f0e2e981f89f67119c7d94fc185ea3ab27dfc66906213ef66e28fbb81f63ee62cc84129f6f0c0c16c4f8f85de05747c782729f6b12041dd4fb3866e104a7d8c4d70db6065414e41fd85a607f236dc5d90bc2135a35ec6db0d79062611f81889f5f0bbc0b381cf03ed3eb62b9857709ad35ee1b38d7a8307018c0c1475580c61d52785c2e11e15316e1748c5a9edf01947b7415989c605627b8c05f1ee13cc62758f309aa70b946a94d8185de3602281c0630a051b2619086c887db0c841f646c786421b1a11ec14904791ade0a486b68cb7052432d41cd828e073278cc2e91e3133b617e8cec9eef0bb409b4cfb807e33ea0c2c06b03091d161bb8f768d030f3427e820b0d011ad602986b486c30e2c3a2407f80fe0d820bac05302e93eae1888eab1e313ea6172845b094a1c346a94d7d85da1a4474a81351afa371279dc18b1e7533b624a8cec9f4f12442524fa1891a12927cfc5791f3b19343244f9b894a3e6677d863a93330c044cc4f97893a0c2c3234f8f85a60b1c0ae81f69a070bbc681826c9f1b0bbc156815d1a0636026acc55b03f5191618485790c8910ee21086d4876b0c2c24e86490c8e15d421d43b1861635621afc3b1076a121a143c1b306bd0a1614382bd05093e1e1c584008e7701c40de873a9eff01bc7764f7d88ba116c22a8b3e82b309340ac4f7b807e13947884f2d803a3cb2505c1bb141507ce02581f287730ee405f4f758bda0a920f9c4f303e605c2199c05f00660cca7b8c36b06a91a76272803f0d3a3c427b5c1a701151d5610684ff07961d52795cf2b06613d96176862e9ec7186c2344cbd86de32f2369c2090da612d2780c27d14ad1d262ed843e8d4700fc27287490d460cc2002c3c7074a001233bc66b1e021052002c36700720f846bd8711000a19dc0584f61878e0f827adc4cd0ab93d560328f9a9e9b01447a0453b8a763c9a798c3870c4614d2792c08301cd1d3e3a78ee306613c8e287819c9e3b118c21f4f19815e04da787c5530aae135a6e5c329064a110262dc3d9015e04dc62d8dca9e173ab43174eff8936178c08e844284ff0bd413f83111dcf1b3c3704edd820a16b42094ed7822e046c0144ecf892204c436a4ec983aa088a75ec323064e0eea754c491195a3a2e77d84a49d1312342488b269d0f0e3c2868ed0995b0bf46564c8186ce0dd46404e8183160882112c5db0932191a110c225059e08826aecd5d1e1139f633484709cf3199c31d4e6f8d7e083a0cdc5190335393e1fb80f883d702bc0f5425385c605541294d7d81f635f2711c7711b8937de15d827e82df13cc0b74dcf8bba191a656c4911959372e1c983ae9b7f064c79d4dbb8cba1c626dcc5590aaa135a6cdc4951b3536de17c863a9b6b0d1c21f4db3816e02cc0144db1847e09ba6d6c47d078136ae754862c9b53063c14d4da5861e3a6c3174d9f882212041e04d4d85ce35343164d9d8cd21dd26cdc5b90c75366617685450c5d36060ae826c9aff0fbc2204d7d8b3209ba140c179050135ce1c983d29abb1e0c38484a09aaf156c05d81fa9aab15ac31e4d53820204d26a6cebd04a1349e1398d0385a607da67fc49719d133de331878c87f30fe42434ced8b9a18ea675c111050533a617e8cad8b7618ea638c0d904453186287819a98b71c1c34a4c3d89ea05ba0b6c04f02d926660c5821c8ee713b40b7476b80fa0d72033c76b00ce01ac0348c5a80cf1dac638806718c11dae02d805d00be35723a4c4e519751a5e1c28dbe830b14140c2421b80ee086a33ac0790d2d067e03b819e8cdf3db46e3466b809e354a32ac4e50789150602580e6882f013c27a826902e500ae01585831d150fee36f8310851715040ed402b882e32b41458e790cea3a1c1458e791c4619540158df706b239f2015c66b1cde3a1c1458e7909fa105c656802b0caa30f403b866f1b9e00c41fd466f80a6174a335ce87051639e427e8417195a195401983fb9e3a0f1c73e428b882e32b4145805b00ba1dac6b9428b99d600ac73e8079082e32b41fd828b00663b9c73743fb882e32b41bc837507f63a02145ce231d0e00ac73e80790caa105c656808b0cda19ac76386e7096a37dc337828b19d119be337804f00a2373c67b8e6e8cdf30f4352837f1cde33dc6e785d3836e1d2225ac4ff0ba50a2e070802b9c4619547438417195a349c02c820b1c9e00ac3b986e71e2619c467f8df70a1e06ec4cc80cb0132026c6748d031cf201fc762819d0516088c0e784b5009202fc1ce8e7d19da022c1f087130cdd12d66938e4f082e32b47438e230ee61b9c67f8df7034212d24ccc3cb1cf91dce727802b082e32b402c86550cd6022c20b8cad0ee639e44cc8d4d1aaa39bc2028e8106f239f26aac417195a0dd473e402b882e32b40158031005e373c6a68d53838213b4698c26102e5340e3b98ecc99ff13fc3964cfd80fa1a9267dc4e5066133de2728f0e997b13f40168cbc99eb0e542a14cef847e)) (q (ReplayFast.packedGroup 6 0x446687a8534a22f1ccc2534a1f88b2287a026c411081e16bc02683449693116c22c8b48a22b31a421f41d983b2150a889c48108ee1042888c2e9026937ce6f987909f333e64253510f89223e9c17c8efca21b12446db510b89220be4783510989523c0c18a510785f211d2882c3f3021543f612190fc9f570ba47d5510385be04da833c2e120cd440627484ed04d943fe156864ea1e3014c8784f9b89223e6a63dcd8d1bb2069c63d4f5b897e3d6a87ac14b21e9090605c80288217090408550fd8b4e3a7a5a0c45b08a211645a042698d6a103c134840c87f30ffc1fc50fb85de09ba7ebc2ef1fad43e63f182290fc143de58b8a151e32259287ac14d038d39be1148e6e9a4f0bbc69350f385c20c427e5c25b1f9543c6177804d00a207f2877c2d3059209ca7f2ceb31fca0b626f9c709094d082e10582071be5387e1068e1e9b570b846d550ed9d2a3c22875cccf03ce3632874c2f514b535967008de30412391a69bcd6518f6048469b50e78e1212a2872c45b0c05438e2a78f0a803f114422d8b24802f005c00f45a98b4616a2870cf191d5641ba868c2ed0d223a547bb862f014a434286fc4f50b6141fe155818b1b7a266279ac30b2062089408f428185fa173483f8f35050143760aa89b2a1b73a6c3be4cf799ee180a61ec2b71c1105be24d8f5e82db30f40b78f4302ea05b484b50d985c218ba2ebc5d707ea10fa86bc0830259131e26384309dcf40a47738284a1ab0aac14e50afa15e04d2823c529208d430e2ed90c2a1a7122424383b3082943462a281f8a19f03ec20a4ff388aa3fca760cec11aa508566a982fb046e0852855c2e5020242ac6a950cd85f2431a843c2f9210d09fe11b827ea197125424b8b5ea1930b6c860507f892a41fa85ec1351b8a03ec85e50c7a0ae354a862c15f017a07e2861c4631ebd430617c8310a17f0bd417c8b02a03b0c1480e505d8a1a135a357c30320b9061603586af03093cee79d8998a17b166474b4f3b85a63cea836d06d0d25085e32690308143085c0504eaf9d5e354a149c293043942ee0fb804b809642e62768172a16f091c85ac5a31d3d42ce1a09096a16315141df4eaf8d321e1475750af849a3712856c6df20513ade17686911d2a3ddc75b862e8e57014c39550ab8d261b2c12750a989d216c2853cec104a142963c183171aa516a62d484d6a0930bb48248f76996b012c65a50a386520c8c206504fa146413c58150a3a1462dc42e08b6ca14716ec2e68b6aa14304641d8509f84de013c136509d8086071a84dc5f31ca942661a181051da5425e24483c30902105284ac047077d3f9e7f3812ca1273f1c14883b0a12311ec09f508f9c860f2c68a468b8d1604b2846c2f9092e0c443338ce8899b133426285f4a11711841f783371da536fe08c8dbe82d705ac138508998ea35840908d34a10f403c31e5085829e053410f50839c0636140f38ccaa103157c31b507f8b9a18fa7d8c23f0b5616947d8507d98ea04846b0507b87de11842448337081941e608c8115005141de774907580f60872839c4891d2d3f6e3148fdaa0e3012402582709dd3088c10e85151ef10a2e2448ee8814302841454ceb8b8233aa837c2dd062541b6344812aa0570c0c815506b91b6237c0144dcf860a373a834c07d023d36a61818da89f6f08fc7db4fe39fc60b62688cd1103ce33c2833c2f9062505fe0c0817f1b75403680681e89fff0bec7ff4e9788c63a5a806c0fb2019419624d813ea0c7177414f50619d3637126e1c23f1b8533ee1d18cfaa0bf12241dd505d8936047409f504d821205dc82650498d3241222a9c5710aa5416e2418479081d416624e8ea4a08b142482250579d560c4282ac06d00e208720ccc1991ba931f663e8ddb034e365a829c2ed026941462cc826ca09f2c042dc8afaa09b08fc14d4fd380de3f4a81dc0a52075412e63e8d3d0242359a803c2ed200d41263c286309f9f17d43218fcea08f148426b50458a16192a821ce951b89410616981f4a07f142c2f8503d85fe366a12cc25905b140ee18b8f76a07308fc2ee829ca047408c81bc06f023d40d6111821d0a2a40ce0388f789b5304646d450318bba3e5a817c109076140b61838e9c9f5f15647d7502b8bc6370e08e829e888b0e9c317419b8336370c0cc807b088940a617a8310a04f04442e682849b3f12246cf502589123a5a10dc49d0616086a811c24101e209aa810c2d304e5407e170862ca03b17b4325501b82ee088267ac1790359154e2a98cf4a0331ad4138501782ba07e280ac55b03f10ed6324857107691a9e1e688ee8af70c242bd821f0a323f1a10dc6a704363f1a809cc611ba940462af85b31f8d355624b8d54a01f3efc3c9500d82a609c2805c1511fc940262bc8648a00f18bc75c8f769b5b11cc6d650058c56074c16c500385de059c2d5826c9ff31b3435f81791ff140060528ef09fff08d41594ffd84823a7206ec2ed1ffa04d206dc0dd01b53ff675c8dc49ff703041d84ff985020b041074ff780f60672737c2f71dde072c73786dc9feb0cdc1df46a78d4e1ce403b83b08437086c39c807b027d3fce088812a9fe305e46ea40cf85a60b240674fef85a60b2413640db81b600a27f6c2430b2d3fae136826f1fd3013c0b84823903e208c26b4fe78d161b92660c5db19813f9612080289f6b122419b8fb50819) (ReplayFast.packedGroup 6 0x135a002cd590c2e06dc3158629029600142769149066603ec867905b0c363002002c005226630b2002c33301f6416c19980fb1ab2185c0db84790906105420b8005138a26dc23389c8938b06dc30b8417000a27341ec89c4939b26f423389da938b274423389b8882f11844db89bd07b226e2002c1b70c4e001420b89c513aa0f644e649c58c4e16e44ee83d913a5105e4e585b91389001627a81b70c56105c0f9855d03ba2dcc5cb857f000a31025b9c6271e95105e3138f4b00550cce6ac8617036e44f419983a5136e1fb43158629029613b48a34333a27a06dc88e8417090611e42068d59036e105c8a58cb716e60ccc0f984e1187532de0db847f05a20e3465b85c700da04fa199c617036e2dcc0f983331709452e2768617036e18ac314814b22930e8c4db87ed228f147c26b513da23a19ac6004cc38072330a899c585186132fe2c28b9896e7185c5b98b93006615fc65f8b94a23b11e4241841520b6186c5d650df8c4217da867c4790906433a82ec6290c4e146414785f09a63013c6984f7b890611e42064cb197ca06a45fd4c138412268230bc3651962185c6e08c131ed73dac1b7836b18213dae5c0836716f9304e65883650c2e37046a18b7f181e0dd460e46178c2e06dc02784ed02e202ec609461789da0d940db86270c2e14d42848c1303e6193c2c34c2b98562e041b68b8298570dbc1b88c2a9ab306dc60981f3090a11e41dd4c13836e121423c8d590d6a0ef230bccb11a8606dc23c84831ed61cac30b8c129ed70b2c23c82d5090616b4208862304dd356616b82cb1ab132c6658806f00da0b4423f813e9e7306dc35a8dc105ae0b2c6ab4cb186ca06dc6584f2b964e15ac5324837880a44720dbc1b7106d3c6e31486270a3217ba772c6290c4e184c28b84330bdd186e31482630c36437a339c7010ce61d3a41bc1c1106d39b62dc8c469ca718ac314832520b92e2e016802f171520de41b8bfd0a421cfa41bc1c316f6350c5ff836b029613b42908be717aa18ac16b862905a2135c729821f180e082429888369ca7160c6064d438c5618a40a5832509da4172661c3a90661307e60d836b1711304e6618b83183e0dac6094cc399862df41b88c0e99870da41bb8b7e8e7f18ac314814b064613dc26b43e58746137479583e48a0714140d285030e7e3dea65dc1e3198500061b383a309ba0d540008330996b122479c841485270b4c149476d9f4e1cb678190288cfb0be489946098ab6161a0adc03b09c6056a299c263196910be20983ef085e10342398d7e885f01bc2e343f387e610bc73b836f1cf510be1b883791ce90fce6558ca906da328a196c32d1cea39841b98e76845f01ac10484b51e3608ba196c32d1cda0d9c73d432d868e0db48a041b98c22183c3068e4b065a06e41f98c8d1f0e38ec1b68e4287e70d941b88e3b0eb210ba0dcc32d0c2218243068e530c1e14cc64683611f0e38ec3968d6b00de19f40d181c3037a368c7048de709c60fcc07881b919ae32ec34d86e71e2615b47948277083240da0dccf871c76037c72181b91a290fce2448e531a861d2c74b815907e6047c34d82770dce15b233ec06f071619f2396c60d0c220cb42998c8d1f0e38ec3078e4b0c12394c1c58361073a011c20e872d012e01b40388d151bce3ca437d87131c860f241f0472d883a068c0e181bd1b4638246f384e30a0a3ca437c87011dc21ac465d850319ae037c68a45338c1e18343088e4b085e0cb4308860d0a6638ec1bf87588a671834308872d0a66379a396c52f18d114ce308860d0a661c047218ee502723452299c5050d6204e468a872d1c110ff60188f6a865b18343088e091c66183c72586091ca60cb464687450dea19cc019913d0e9e379c1fe805f00b638ec6b587590a6631a21fec08b03460ff23a7c05d0352022a217c1251ad510b6217842c87fb04946348d6a865b18343088e09227a1844304860d1ca638cc270860f1c96142c72180e519ae0e9419686eb0dde1bd478987130cbe1d3c8a3876d1c7601cc1fe476d80720e947b08e511e52379c6348071033a067c6b582011a2a01a41e4876c9e531414794514788321a5c71d841d1ad631a46f38ee501c634523a7c1a3038632ec6d146ed875200e43a786eca27b18443068e330c1e392c28583652279451671a83691c59450e1b9836d1cc1450673583691ce9419e3948e8c9cf30be424a8e7920cd44fe0398096a01f403c6db4df3892237cc6db513d86d20ddc6f2cc8d1b1638ea23bc48108ee10326d0cc871b42069c6f24f9989223e6289dc489081944e6038819c83fb0bbc0ae81fc86fb02241be513789423b0c6e250b18e661a4474a8f771eca0294858513589220b8417c9131094d44ce1708fa722633efc39e512f8ee2407a896c45b0951439e18890e70dc944ae0aa8074a2533c0c86050cb85b60c42227c48d089e129203bc0771e4540e617f8f9a9dfb0aa481c4e1f8922432a6aac2ff1aa9056601d81589a670d9c699474380d61d0a708c33f220a00a26ecc2df1c2134862488efd0949297617c82f705ea2972684c20b1a1234841048d0e8417082c70f8dd8a24f0bac316512585d204da891cf09123936be0a68daea2433c644fe4e11a0ae04da63fcddd035231fa63cce0d18f20dac708511f880a417a88ec40304dd446e75c8f089d2735f47bb82d31d25)))) (q (q (ReplayFast.packedGroup 6 0x17fc07d9053025204bc34c810908aa1e1447d8dc51b96166423990a28bff0c9419183290826103c2cc84730bfe18142d98455087e23ea3a3c3230e85186e19187990e8e186a3ccc323064a0e3c245849f0ebe372c0848083064604b43a186868ebf123c24688e88eaf0bb43a7c6911d2a11147bb461b894a186c39fc52d08b623841ec88f282fb230c0be832506521cfc3a784a9094e122c2468491117e232c21f85db08b6231a3a7c17d06461d1e39987438d223a547de90528e7f230c0be88b907b2186c45a46f38de61032387c3a50746401a37fceb91ec91bce20786a38b3203ec06e468186460ca43488e9520a6371407d8599082905f6379841908961a0445a86a30262230c25287330d223a548298f771e3237147b280fb006a02941d080a9102615141d4854b0a8e1b541f583e90b321e6418c8027003a0054191802308d2354c2fd88550b4207f450d875d0fd236bc04b865302fa1942379c44b0d0222d4351879902620c64013801d002a0c8c01188c3094a1ccc3488e9520a63ddc78c8dc51eca03ec01a80a5074202a440985990a8a0ea42a585470daa163407786c70e2e002c6a9885503fa286c3f48daf012e05f6042817d18dd1a0634086a39186123c45c46818646230c85884a48cef0c9c1918ebd077a19be2a2866b814a401a30dc32706460ca4244840d20be0ef430bc5990a8a029482445df98fe37ea2b7c32506460de41b88e5680070f1c00145518902417a29bc0e519c201d40f08e188a6701c42e3451b81363dba27cd0f50fc912c60a684d71e5a00543a34359874a1a8a0dbc4dd1985032e0f286d280070d9c3378cfa8003000c6008359036e000439584f708f2120c06544178bbe10fa1acc1b700021cac16582d5106e437c0018c3086a30bb47568f648667308c620841b186907ce5f58bf708362fba0cec06b0b163dcc3af85a08007000c000838b1e720002001c00109ee06dc199819d1a6207cc6a180010e7e13e430b8baf0a12143c0178beb1846000c5ec41f38666350c5bf419d96f60ccc000873f033a146c5ff419d86660d440db8c0503e62ffc000873f09f2185c289819d17ce301c0018bd48667000439f850f0665032e13180ca8667000439f861709620ccc5e9850917e60f1c5f38dc70cd61bec5d58713024e0f845f7839d06b10cce30b80010e7e12c4284805f00021cfc27c861706662f841e3835517aa1bec335871317523d84093839d17ba0d661c38dc086670d44000873f09ee06dc35a86170c5618a40a581a906b230e40f9850b082e310401687430666156c6e044b185ae0b445bc8b770a12087c5c383c70412147c5374417971a0d645ca419d800213dc0db802d033a2e2a1a8c545036e000435a82d7059607ec39f851f0176370206fc05d03521b4a065cd31082100ae2308dc0800b116c33e40019a860002001c209000900060658001181e00cc001861706a2308426e83a306621bbc3a6802b03ba3d4c20b8c2280570004607800306a230841d180cb0066185c26e83310dd613b418d81b70c5618a40a587731736005426b802b184a098c5ff40cb8006356400086170c560b5c31482cb029613b46a18c0f16fe32bc1a88c2103f60e8c20b8c230c36037c06544178b0630a21a8c0011a86161461440cb87962e8a015c4f90a12142c2878c23184e2f6429c858b028a194a002c1a900ba33143a740038002350c60e4001800244cc2768001000a18ac31484790906052c00184d70a1e2f6c5f681a9170219dc6004003836e00545cd800105ae0b2c23c848303f6300433583508003105c0028617036e18ac314814b005613b428484d7002a2e6c2bf82d70596160c0fd800307462fec0008ba7033e32c406f8b888007160c61f400189ba01941e483e11a661c4438780030de63b1c78986710002032c25882270aa112b603283c91af500ae01584ad1872161462144ad805600142568b8717e606a46038be10cd606845d88121177112b620b83a30a8a00ac6ac86170c560b5c31482cb029613b4657861b07922e9406f81fa86a314cc20a402b9ab200ac20b419d9a622e3a015c3c709fa185c0db862b05ae18a41688627029613b437f84d71e5a22e447b88d307460e94296868111e61d5c0ce8201044612b41a884190b723c6c01544ad8df21bec76385370ade12b41d183a51726185c7ae80df17091d5e5f882d705a22f7c10f820910751bfe1e3850f09da185c31582d70c520b440a5851f0c360e8c1d2868117be2fc410f820914dd1a060db81f3197d105e20b8c150b0a306a20bcc111372305c1e389b9182e13f420b84ed1822356430b862b0c52052c30d8681074e1d5c5c886ff06aa017c3fe49b9882e151427681b70c560b5c31482cb0296142426b801502e207ec0db819f17ae00145f481a90ffb037c5be468189da356430b81b70c5618a40a5861b17d21a0427c85090a1e305c5eb85391f111a0631586291e5a151c60d8583182e13f42b7820104123c8c5eb461b965e234c8a3441789da304430b8ba10792186c37d841717d1186e032862b0c52189c6e3835506a63b345eb84f90a02106460b8f27183222e429685ee882f14dc3408c170b06306a002c0050c2e06dc0a584ed082e304431586290fd2135c2848c17078e26e220bcc110c5618a428f8c1b09ae160c60b83c70fe10cce296851f0ffa) (q (ReplayFast.packedGroup 6 0xc94191837d04660e7e1cf8c8f06da32421cfc37306d2326a119c365099213041cf8ca5046632a21cfc36509921304192839f06ce32741198ca2873f0d9426484c1064632641198c9286fb00f41b284c909820c94191839f06fa1ccc1d684a906ea0dbc73082331cb10eb61bb856e86fb00f419186911d2a0df47bb8f65014a15141df80890fd90e7e01e80890ff50df601e8365099213041918757075615bc7358e630467187429a4231899e13242608027003a00542698023046241ac1198783062e414c78c80fb10460ca6177815d20423a9a119c4cf099213042698f651e12151480b882284630c9c1918329091210541e180fb0a8a1bfc82941b78c9a242486688a682fb446c78c4113864600f422c84a90e661d0c3488f771d2a3d940f285451b8a414c07e8d530e6e1c0c1768131022605f442c881506fa405c3f6417d891e1164254873d0cd21cdc38187310726357436b858d07da1b0c1be82331e2a08c2097c3ed1f91044e1b28325064610641a484691cc21884715409d828e0524362403d807a027448481b702fa009c00e801500460e7c23c848920d6044c29689048227044c1d5878b007a33a443e812f1aaa23ba097c12f10850e7e01e809d121206dc0be8681073e1e2c233890508c223ec2dc8db7114d027624e817d007a0274233890508ca1e0c18b8f77014a11b431383ad1d4911b6193832309120ef2232c32706463d942a2905f0c4e3a9401e817d013a119c48283ad822600540138023003a00f483583ab0dbe3abc43382ed075a1a643c28464875b044c00a80270046007401e906b07561b7c757886705da133c26484c109a63c641d64465899e132426084d31e120eb63fe8822825f133c26484c109a60eb43c183171e32354c09743ad899e132426084d31e123afc097c8230432219a04ec03d05da0c8c3a186df073e11cc097809d11f50e7e19183290de504be20c803d08ca241419187430ede1a1c01e817d003a3a1c041812e836f06dc01e817d08c20e7a0dbc03d05da0c8c3a186df036e0e7e3cc88fa836f122c04ecdcb023a21f481488a6807b0e7c0be809d036e00f419190b0836f044c0db873307571a4474a8f7707523d920dbc39f02fa027625484a7091e027422d88f2813b122c1d5403d873e00f42ff84a7091611b201ec79b02260e7c0be831906461cc4399870b0e361a4474a90531eee37147b2803d036e13841d687430dd61bbc470844b08c21d3433c859b11ae03f424688d3102602c404d809d1ea60f4a236c325065212a4253844b091a124446b874911c9044e08984658a5a05f21d5c32506521234247849111d20eac47b43ad88ce1d0a1d5c4650e91044e1cf83270646044c1d58f770d2a1a4434c87070e661e142538f6508da15141d6905f0bfd0eae052817d064e0eac2588f0d11a512c61cf8113014a0eac25883250646395c0be8319091e129c399873d0d223a5433490531b8a3d9475f80fb006a166426d859b0a8a0efc3cd88590e86118446b80fd06960d3430d8815014e15246dd461b86460efc60881fd0fda38b415a888f04320c54115883889630c8c47088f3077e123c2a284a71d863d921d5c0a5073e044c0be81310982005405680af0152186c47988270a62123c1c984a70e621ccc36b87051d2a43441d58dc502e6151c2c682490961186e1cf8113225a02a405780ad014a1cc43998e951b8a3d9475f859b0742151c258ce951eca15146e284db0d22414c1cf8323022605f409885310c3612c43f888191c1a286c41d822b112d12c619283231cae304426784c909820c64269848f0dae03bc3218075096237ac0a2806b0a0a36ea321c0ef0286056c34d8651069a0fb230dc4c1002a05cc86888068bff44b44704113822605f419283230bfd044e0be8461073e23ec482832509a60c8c7358e570c36044c68c88ef079a399c38f8e690b72190c4844113864630441938139022635b46a3812101c63242321c61b11f624142d985c110fa0c142c1864a8c370c8c47d89050c3639a42dc849d1211186e26484d30c8617ba1cfc17d0e26186c3af84670cee186c3af8757120a118436f844b05da04c426784c909820c942698323065223ec3f4877b0f060c5c8298f771e32354c07d839f1046219c3cc86d70ffa10542cc88a720520c44897887d05e60bdc210823f1086303c74e47fd914e11e43fe47e98eae1b7c3c582ed099e132426084d31e123afc411886711de1fa431388a70ffb40a4188887d05ee086442147e991f6132419284d3064624242f785b90e4e0f1c72f4799892623ba3afc61b08961d7c3ab87330f311d7e30d875f0e661fa23afc61b06461a4474a8f771eca02942a283bf0fd21cf43348d5310b20c8c3488f77014a3a547b28545077e0bb419288d30ebe0f2c1e48e5d0b0639823afc545014a0c8c3af883901b2286c68681e510291d7e78a888e8e2705f430d844b0e1e19dc3f487310e663a547b28dc509c20c8c3488f77014a15141df81b70dde1d3423388e108c21d7c46b859b20a603f43cd87130cf21bac01e87350cc61c6c18c83e110263d4c3fe4813814e15243288653021e0d342de842a8ffb1a447bb870b026202c404d809d07aa1b5c21090e48fd3112c3ccc4610e8d19de46f84890ced1d1e3af84a48c370c8c192852d0c3617fe3a3876f0d0e0e3c0418905025f) (ReplayFast.packedGroup 6 0x1f1c3dc87df0f7e1e9417c83db09521cc439e87870cd20eb4837822d1d021e82013c01508960c6400e86c31d16009a00ac01507d9009e00e802687db0c6400e86c30646193c1f6845b094a1cc439987871d2a009c06c83071daa161c2a286788e3f03641838ed48e270b84387d13109491c365dd8425188d1c1617c90f28dff1874327446585fe15ac69041c3860e31c2013c465004e070a37ac2df2181007600e8318804f355401346ed88b60ffa1bec37d19591b0e24886c289bb137437646f38cc218ba353c00100ea078c5f6467785ae19da191c323063110ee00081f4866b35e46c281a918c90c9e17c8dd88647157c1918335220e0c9c19a83230922157c23a84a705fe1a9c21d88330ddf03643574335864e1bbc39f83230abe443c19a46ef8dde234c1ee88b88ddf0f641ed88b4880f101c1354323803a22cc2c1801d064e239419183d911ed0c8e00e832711ca1bbc25387330d220c8c735857f1cfe0ea488187de8ddf0074361c48f11ed1a9e17c82fd10e110ee2af87310e661e1c385863d0c6e0afc17c888f113e225c1c9843b079d1a7e24886368d030bf423a43ff87fe354a193c327064615fc82f46798c5e0b84175880e8cef00040fb465f85d2079409b432585c23c12119c2db205100f62288f04804f008c3d4401d807a007400ac0150a5a08ca00ec03d0c9a194c233802320620074013811f064a1f1c3df87cd0f660d240888d6e8ca71934267465181c60554063464386920f3a310c4e1089d186e270845b09491386170913089830c2426041b787b2129a01ec03d0c4e13840db853108ca123c1f680230f420b8422d84a50e661cf430d866920520c543d9822d045608fc3d2902d0f510fb601187d8836f08cc00a81b709120fb4399873d0c3619a4232848f07b6008c3e082e11aba102c18887a50f660bdc10c87a888cb008c3e343ed88ca0fb230dce9500461eb475f87d88bff128c2e9c70d1aa515be6e98e27034a37e2281c23721550cd619a888e89c3189c82c44d382aa08b46c244cf86160892264cd4d0f0a0af47df44c18af2088a258c23f060a418a243ceab026911b673583a919c5119622584a907ba1d1c230823288170b8481443ff8e1a12a21f6c4a5091e234a1e6d1291f4d0f0e60d836718610eb63d987df19da1f321d5c54f18b50e7e1828efc86fb3bec250433587b2225a0e1c0230fbd05ce0e181728467008c3df41b788b2117448241139c2a36240f38ccc807b008c3dc4015822600f41b28325064608cc00a836d036e451200ac015046600f41b28325064638ac0dbc4c909820cd200ac113007a0d9400e801506d20dcc0db8096866b071430f85348633008c3e94233864a0c8c19641138646044c119803d038a38bc1b38e3c82270c941198113007908ce01e8365003a005404b423181ca07e20abc1e119c9032e24c8486807b032c1928323007a324c64e8367194900f61928323007a0dbc1ba8e58807b0c941918e6306d639c2011c03d064a0c8c11980230196055c0db8373038a38aa0dbc0cb064a071471a4157807a032c191836d06d2071471640cb875a0c94191839e804708cc0d1803d064a032c01183750e1e0d9c0ab8ca30b0616146508c77193e13740db8c67007e078c788869f1ea506de19281c11901055e1b381c5064a0df471d4113838a38da011c0cb046600f41928113004639c41b58ca5038606f403a8df11c32038c29b85031a39008e01e815701ca008c1b58ca90b06329c07086a7189d008e0528f770d321e147b285451b8a166401e80e504660c9400a83270646008c73a8c9b0c3a24142c18ebf1ce619dc4338c7920be3c2405f80df02ba37bc0dd8d0282af08cc01e84cf0992130419284d30cee055c34c87851eca3c242a283a91046337c1b581f9038631320abc677046600f41b284cf0992130426990531e3203ec4118d5310ce057417782311d4e0ffc16982d71d4a09ac24d8f628227068c01e8325064612a439986911d2a0eac8298f771b8a3d9401a80a509c215141df83350dea197c0ab80751aa621640ae881503ca070c63c40cb86460f0c73583251cae032c05280e11eee346434887330952160c3538e6681970c8c1e18c111cd60c9472b8e630466068c26784c909820c6400e801509a6336c0898c9100be18742c185851cce383473284fd0a72032c0f28deb0ba601d40fc814309be055c41188270d3612a432987330b36410a089c323078639ac1928e5701c6346408985450b023d947338783079a1c2425488ee82270c8c1e18e0d19b639ac1198e6503ca06dc25487330d220c8c7068d530646336c73281e5077e08cc0898819202e21720dbc2ed07da06dc757890487db133c26484c109a6208c80b886687870f0c1918325007a39841be8c8f0b0a160c72e840b01c20fb2205c323064a396c7058c0f003a005466c83bf074e079406f88151f8637a21f6c3c3064a0c8c730803d0b0639741be8c0f01ce345c05283cb07d90f0e11981a3007a0c8c1b783c3193203940de80e319ba37b47078d1b0a0a0f2420543c3807a0dbc19185830b0a0df47b58c97078e0f0c05283ed9eee1a4439988ef07ba12942458ea50912234a1e1c323192a0efc62583a711a50df62c2832301ca0efc1be88d307ba23ba1bec027003a005401183d707b641aa119c03d06ca007400a8097007a))) (q (q (ReplayFast.packedGroup 6 0xb4410e8c0b173e300c5f38bd5083e081c78041bb8c1a1d220c3c001177d037e87686de80d31a9c6164031802a00c428781bb007e18a4315814d09ae13ac7ab90df1ef500c601f80690b06143430f84790906437c0188f951eae1032018d0df0c3e000416b82cb05a207142c2821f03ee00c406f8b87186a30bc1ac8379102207ca06fc0010662061c5e48bdd1706037c6194331800201d45ed83311859061e000818716ee2dd45c283318412078c40181f2830f068c0008379030e2f7c5e5820909fe017466283fc830f07cc0008811106a078c1048bbc806307140d180010c4e2fbc5e98bed177e2fcc5bc8bf109fe01741bc80310a72137c6638b9d00f20d7420c83310eb22fdc199818706d217f42dd8bf5119213a47294369918a07ca0c3c145030e21cc5758ae90d5216d47c54333838a2de402e81a30c5209dc153818721521ab45fa87251f490cc65f78125176907ce2948e5281bf078c06f4069807e437c034400397a62fb45f88bf300062fa203fc00117a62efc0d38b7880d300fc2c1803f00d201fc0ac81c505ae0b4410f8015090611fc21f862b0c52189c29085291856135c45d88c9116e20d42b5833282b3120c23f843f00020b5c16582d10b06161410f81f703e605645ed8bdd17c62f841b683c708362ce20f9c48308fe10fc5f781f317da2fcc1b683c7167105660ac833106b208244d089a3069226921acc001179a078c61c4331800206941138bc900ea2f3c20d836d14e105660008159034a2f245e68bcf083608244f341599336265c1a4899c80ff000416b82cb05a22f145ec807f0b06161410f8c2303ee30845f5820903c606944c9407f80022f140d181c516fe2fac018805d0b0a308426f81e31e221a6c37384b50b06308a034c61f08fe120c3a483c50522437c220403f981a00fc0348533034600045e8847909062fec0d28be50a1e3d5c20a403f80d2068c606800117a200fc798850f00fd00fe00a803f185201a40d18c0d09d63d446238533176600045e8862b0c5211fc2418c37087e106c0ac88bb09ae143c5f281a71712011c15181231775056661b8069007e30a40008bd10e8e01fe5f281a517f501a601f8c29181a11fc241806900fe184431184d9087e30dc272837106d22e2460d81c5008e0a8a03fc069007e30a403f84e702b2303401f8c2900d20f0c275847f0c4e120c7a88c4706622eec224842513b101fe034803f1852303423f848300fe142c3a483c5052211040ac851680ff01a401f8c2908fe120c03f843f089205641e1833199f20cc20acc03f1852100c034407f988e01fc034803f185230340ac8bbb09ca30dc2fc81c51712307c09083588bf3303401f8c2900d201fc623815909ca30dc16882d513ae16ec4d782a50a1e145e79883c289cb2eec62382d105aa0dc43a38b8917ca0a940e2827d135d056603f8069007e30a460681a117ca13944eb85bb0ada1aa4770815909cf1cfc61b415980d200fc61483c3000205645e844e5807e30a4201cc0d038a0cc65c4836f186101fe034803f185230340008bd1083201fc5f283c5188e106c2e68331186e15b40e286a9183e3b840acc403080a31140ac8bb2878b18a4313850b0bdd0cc601f8c2900d20d242dc89d080ff10640d08f1b0e1901a601f8c29181a189c034841909b201fc5f281bb1e36270473689be80ff0054606803f185201a426c862b0c52189c03f8c430a120cc429484d7078a232226cc6110c46311c20d8c36878b106431486270bde39b44624331802a01fc621850900d2106401f8c2900022f4431586290c4e1f9c4e084d709b213ac60d83310d5215b413b85cd0bf2311a03fc07f0abe05dc16b82d117f6087c609407f802a157c0bb862b05ae18a41688bfb043e082441a904680d300fc6148c0d078a01fc62184fd00d21c0435884e517ca01ac25a8bfa89cb11fc24181a108921104309905c80d33ca41ab8be500d206845dd407f802a0f1401f8c29181a00045e8862b0c5211fc241850900fe1f9c26b84d909d6306c19886f91e522f940d084490a4a417203fc00100fe2f421e2c03f185230340008bd1137601fe0dd81c517ca2e245fd8f29006219ca01fc03f0a66068c6068479090614347ab841508f2120c7988410807f303403f8c37007e14343a084051e622eec5d981c502422e221acc40517650cc676383c4807f0d645c4851700022f4460d84e5007e01fc61b8bfb0e822eec02d808b0d3a19b40f18ec7187e0cc41ce807f186e303431584e7141615fc2ae8be51886077436943598a2e306c6188bfb00022f441ac87428a2f306c28b8b8906ea30c228bc50d00fe30dc6068479090601cc0e285c71eb2105203fc517188e11fc16882d50906112c3af8c1b19fa2eec221841f00fe2f94152827d15ca0ddc34b8b888ebf1434315862909d63cb476f45178a2e1d7c6c58b888ebf1d645dd8c0d1dca049461b4407800218a416582d5080e42a23a4c6290c4e40fa3a3c015029a18ac31483691836143c27584d68e8703945cc473f86da30c2299cbfb034600045e881ab034a2e242998be48d870b4c164826a8483005405a82408cf30ea473143ed845a0c521d6c669064b0b7c81443238b7236da18cc6690815009e17c84910649008e7d3801d9e061bd200ac323063200741f680150896119c231802701b20c1c76a80230646) (ReplayFast.packedGroup 6 0x1b741a880a7006a113c098814d0282052c2a2865f03be079c6bb8d97056603b43ce827904f61e646a88d950f2a20f40c28363086e116c709479d90ea116c3cdc48f09491e660a6814b1aee135413c827b1aa2365409c8f331a2208346c84797858614bc0c0814d0282052c412879d05ba1d543ea8845026208a40e582f7061a1b7436f86911d2a3a3409b8d5301fe03f40538869054e21fc785901f056615342a481e70b1e1e62161c52f03022034454814d02a21d5445187b51062116c16182a70606213c6a981010d261a24331812b02120a943bfc5b321c90b0e454845b10de0b0c384877e85870bec0e582e902621e5c0a6814102961e0c1618f65047608e42a685490efe1ccc3488135224a197c01a80a703ce1e660bf8d768eff129424788928eab05340a783070eed087e0a6814f061215e410f468d85b60b7440245379aa61e9a241cf05091e216a14ec82508aa206a13ec62706163aca105cd2d1966079c69c4181a1ea060410580951109082e0c0820b21ea068c0a6814f012a0394071827d0452120c41a427d829a052c6ea8dff1996420c685809b0afe1d54702420ba1ea025440841818a5e43d40a6814f01c60604406882508ba082c2d987a305be0ee417982f7043a200a105c81f0f46008c23c8828830343d407180e5010605340a7815104fa04240c082dd02760874105829d0a6e117409686890dc20c541149029105914de16e8845120208a417b84590a6d082e0848365029a052c2d9868d04521e643bf890108b236346678d0f03ce082c2bf8e1c8f3310dc234468d908a20fc22e90e50d1a04b23bfc45d1c0114de7f3830c830309f487a81a3115211741b280e3029a053c0a5813b11460874418879903020474234853707b6224a0c0c8a908ba038c265814d09aa052c2fa886f086e380429b8de31a260f6c0c0877e8f3305340a8829d10de3aa445784799f8e160c7cb427da1ea038c0a68479054209f4454886f08ba0ec44518ea9115d09f63cc845d029a0a840a783b10f4209f411484830f351e86441887900461eba3cdc83f1092008c3d34799829a0a840a7887f04fa08a44228483860e087223cd0f501c605340a8847906060a6a1dcc3b9062111e626584d5076217c21dccd9d0c0509f67038d6104fa37520f1c57f1b2107862af858680ff130c26a85b108f2120c009814b00422f445fd81e103c62e6461f83b90829000e26584c30a6a05340a58bbf00fe2fec7c983850b061614001456f829a052c2b7477781b208720d3cc75034e37523b7c52f0b611d7e8528f648eb33554333877c8e934344856474785ea0bdc41647438b9a3a6239fc14d02a20c0c08e85e305491c96392873f1a920dd46a2473f86d60dbc6a3472598ae31541b38c588e1b1e1433490ca8dff126486146f98bf20c52379c8250b3e2012373c80502021e8a36dc41f1de91ab62bc864a880f088c203821c81b7088c84280da8d5341b482946a7836a40ca34ec2f7045243820cbc19704411a6e114877c88870fdc08b84428ce717a42f282d48cdb11447d0460783ca0c522fccf03094916d617c8d9b0cce1bd22d4c2e11b49121e16f84870de9164e3488e95217914ee2088f4d081914ce17c852b85b6431a0f8c6911d2a414c751862c83df07bc0f882d88a47142c2ca82d48a2f0904859450d84e21ad484b44ff80f20d7227cc3bf02ea01d220bc3ef082d139e2c986070be9005600a8e1089cb00547eb44df802a402a26cc0151fc9135e00a85a8896b005483c4441802a3ec206dc01501b5033e00a80ce876b00541da441f802a3f12203c0150a75100e00a8db8880300547d643fd802a1b6a1e2c0151dad0f0e00a8f0e86d300546d94333802a3cba198c0151e4d0b5600a84d6805300540144173808a05ca0fbc4910de507ce1e48f5483771dec0acc7871aa901a61708fc1203d00fe3c98669205100c6018803f000218ac16b84850c520b2c23c81bb05aa0da40ac861d0b0a07dc1688be706622dec03481f3080a0eec600833307860dd45fe43c3937e265c2cf81e318750cce0008bc317960dd41d189b680d3000416b82cb03ee26a44ca806906ea0dbc19981e317863e545e24333982a3e5461042d1802a43d482341598c5200fc01882d506d205641e182d086630f145bd42d18c5218ac198800105ae0b2c168858307fa0534842858503ee2f9c2008333078a2dd2200d0f909f10ff600a86290c56147426b43c5800206ac5e04331802a43d41984159807e00c431482d506d205641e1c4eb1ef5056600a862b0c52056216ac015000218ac31482cb05aa09b48808615080e05661e18e5309ae143c285852102b22ffa1e1c4cb22310da630a90a883e700045e08c09049a2eb20ddc03f05ae0b440f981bb0a1e06f47fb80e30b06088a0ddc03f03e600c41b481bb05aa0b4414e860d023a0f12001c00317d506ee2fb81bb00de11fc24183c30022004c08f843f0a4a394a1e1c06f0a5e025a1b4c6270dfd07ce01f803101ca121423f82d108f20b5424181f30c3a1ddc203858507820d8420a8369053606ec200844886d301c40de85c683e700c401f847f05a20b5424181f30c1a06ec1e2829b1db611020f9c03105a20b5414f81f306b3143c0de903283e7038c0f94333834a2f520f9c47f0906110c01881f28663148c29541f385a20b5414d8bb705ae)) (q (ReplayFast.packedGroup 6 0xe147148e2106ca067470b402189a2130c00980210aba02fc3d4880d0f563342074c123024e317201dc07f03460534009801b029634f46cb8e0918fa00ec07485fb0c3218442b78e29049a138c2c585a10eca3b8c04b83650716111c70740e980fe05340a58c7d1c12376c6cb81a30996130c00d80250a6a3e4c1b2838d070a383c7108e170caa01ac28286eb1e2603a41ab8f731ace10647c88e2880ff1ebc0a087b3030a08c469e807f0296365c26184d50b621ed4226407f849601fc0a7814b1d223a9c30b826a8463052c009824b00fe06140a78025020e3a443378ea682831ecc00980250c9e0504118827d04ba041a0a0c7b3049601fc261801309aa052c327853103ea09f41a282ef0b6208c41588141178e104a118c24b00fe05340a581c70b0a08c23dac24d1c4d1ece297824a8f5f092c03f81dd02511eb62ed8fc68d830bfc360479f8eaa20c2125c7e50fee1eb43ff87b30eaa1f8c3cf82f70496123c3f747ad8fca1fdc17c84910f5e1eb4125879e8f6704a4114821f0fc5092e3d787e102fa1fac1708dab0496419c78285990fe603ec22590248f5f0b840a581dd02520c4c36f90d10f3d1eb63f087e504521d543f147ab8a9e222a0c2c1850f691ea640687b5015e222a346c4d10996130c26a88a31046236c41f869d0f9d0cd632790930569069e0a6814b066a1a340d347a78d6a013c20947a59d8a445232cc5b91b36115467b44df82ca137a030c061013619623d1c2451c9d0e8e1d18ef919f51d363a687608f4316b4312479d8bb2091c14f479987de3bfa3b8c59f0ee23afa3cbc011001a047a3a8c0450ea11e5624890868de726b448a89dd13b206060c08d528d5b073c260467783f21cac1df4331860218a476a862b039e087419885590595148e16f8f0489db34fc0908c8488830aa4220432385f61bca0f7c00103dd0b36248832285270b34149415182a2148a221c49b08850c2618486ac896301247a042cf855212c20adc24d02b5033e16780ce82e713b40b942cb859619da3a4cfcf0be105fe0a2817e8e0f0b94857444186021102379c22b1ff109fe16d827e8dd300047e540cf85ae033a1dac64d076914de24c86730c8d0c5e123859683eb02ec80a41298eaa1bcc0a7814b03ea07e47488129029607e405287b51eee1a643c2814f1d2202ec2268ebf115237142cc86950e0e4344399888b1146004c01281070cda226c231841306561ba44494129889a02940c2812905ee3762094c185029620fc39f8f77105a1a6409487851d7e21120fac7550de61d242a2814f029606143ca90071eca02943c181f5062e0bbc29b844c8f2b0bdc0c2876f8a8a0d423a4c5450e92029480387b48e931514379814f029607d417787b50ebe213a3a3d0d10dbd1cfe16f87488de7203403f87e104561d54401468d829a052c309c335034a06ac63645dd85be419a241c26505611136241884e84971234176831320ce36ac7828f070dbe03ec2cc844b089a1a4474a84130fce3ddc19b84450fd504a624181850e7e04a42998d5311fe060634887330cd904a639f8303090606140a681510bba09f40c082a505e20424309873d0252092c36f412985be052c1888315057a434434381010cda42ac09481ab0fe5184e34c8d52890706140a588630906184c399873d0cd21bd4436827d21a20bc2309c6130cda1cfc42f461390960bd416f86e720520d446ec85990dbe1b942a280a50d221c2474680fb0c26215c2449097066e164c429885f089a3e82309c2df029605f43a488048907218c0c282df10d21a3442582f50c26116c241468d90d20614431814b08b619f4436814110be09f47d082f121a21cca309c2df02960c4437383511bb21b7c0f290d10de509ae0a8814b1f45097e13686a304d5061612f87d505c21f3c0c287c9089e1cf4334831105ee1d543d3418584be1f543e7845b0cfa1f6c0c281410f5d061612f87d50f9e116c20586e50e12061212fc7cf0c261f6c34687af04be114439f87c884bf0be4170814f02963e9c01381f70e7a097c2a286691d22432c3d5468d85c21db422c852d0f75184e3e7801b004a19341858f971e6a40c411287af0f9204442288d6b0c2635c212fc25f0f450c36761844e84bf08b403f879e84971a446a94181829a054418290d480ff01fc0c0824b0986135415382ab0b61092e0c0807f0b32092c12f82e10d1a0ab43ea830d10fd1b9e83083108d1b01fc26184d50edd097e454880d0f6a0ab415582e9109e21bc6a98101046e429a125c07f0b32060426184d50bf616c4153825f04950c3683090288497092c437827d114622bc161c45b1d51092e170827d04961e8c40f827b1051092e12590290dbe3a54893427b88b6008a13cc4550b821802125c87908b61e8203fc2c300fe09e43468013004a052c3aa881f10c61f3c083883f020204c417b8229039634b469d830d04963c5a13cc07f058614bc0c0814b054e1d5440f88790f9e20fc7ee82dd026208a40e583150dba1b7c34883511eee0acc2a281e70f32365a0a0c303029a054408e8f7480ff14bc0c08013004a0504158810705e20c0c13e8eb30c9e2ecc03f86e682831d543cb82c30a5e06040d182a70e8e1d5417083110dca1c240a0845b030b129424787c282830c4437287090282116c252848f102d050618886e50e12376436f86911d1a) (ReplayFast.packedGroup 6 0xc8418f88f1091e0e144408e7d034d0e8e003811309aa07f6201811302620c8418f8d4f0012100c089848f085a225417681fd10ee40a417a86df0dca3c2c0348dd90d223a5438485450b32029482984a901f6111446890971de20d041a18395063b0e5c18dc20b098507f600480798bda04740fe400988060e8c45882df022604c4190831f0012238c22383a3083e044a004c3a30226107c201811302620c8418f8d4f08960022003c3a30806044c0988321063e001c47a848f0dae353c398844b036e00244714007800e1274201811302620c6c190831d063e19347ce814b0aea3e5c2678dcf0abe16cc03c842d08e239846a783d5067a116445e4471912a102c43b442d885a044a223c6d7078b1a3c398877b1eee1114253400988060bb40988321063e1b5c1e2868f0ef603ec7bb8dc50c5e02942cc85451b3d001e20181130dca1c2433686dd02620c8418f86d7091e239c25985fb096e044c20186e50e1219b41d184af0dbe1a446a98e951b8a16843ae87670ba219c418f83210dba04c436b848f0012001c2ed86ff08c604e40648d23093e347a216c48d088d0fd62d6907a8747044c248840306420c7c7678733094e04c46a783f50d320e8c336845b1aa6116444e88ab10a2221c2d6907b085a22321d1c11308060c8418f8ecf074510b61ec889487eb100c089813106420c7c248847080f33b441b1807907610c8e29290b70041044e45284030226241c0988321063e14cc432832308590f16201813106420c7c1e2432389961b5a14ec3050bce192a112c3f51fd9069e192840282270a7447c8403114a08941f78eaf10ca0bb428b83110dce37641a886df0b3202942a2869120a603ec0898fc71fda15d42b8802103fa045c08d81a711ba05f47ea882083fb3f1c1f7849d096a0ec2089c5371082100c452829d11f20894176851706221b7c348905301f60d442a28dd9014a1b9c2cc8eaf10ca10b4366831d0b6617b443d853d0762441406080d501a2038c21383230ff207f40b1882100aa08a408980150d4914f62d983ef0806042421b82850e9605e446e87f902fa07f44104537914a089414e88f908063abc432842d0d9a127418480d90af216cc2f683b104423f7c43d4517853a23e424e88a505ee0bd4420887b0bda0c22216c40305da1a3c36e877b22060c4418a862f014a0bdc0f28545085a210214ec22511da229420182ed02620c8418f84930dae0a7436e81090762036478a8840844b23b4185849d12063e742af864d0c8e08942d983d511f110b650d882087ab100c0988321063a0c7c2498715085a19940848ffb07a90a76201831f064204c436b877b05da10b414e85fd0c5910b6201813106420c7418f842c89df125484344e3893600ec09f440388061f4226bc70d21b1100e201845b0fae116429687bc89ab114447e44c985c2132480f44d19e06102a265c49711d9130e24c83ef061600ec7e3813f096b05bc22484610ce9113618585ed1b85111e24788e688833c2411490da883f123c47a44038f6e1f4420f84910805107e3ee87c50fa2123c252841f0f961f4424787b7063a0c7c398873d0e1619a4220855f088e0f52220c499203a1102223c0c10d5e110620587b0884f0354068801a883f1edc3e8848d08070b84201430d861a3afa201c321063e1c3c15f8d4e880305e414243fd872a00821e2c76920a50a76190831d05390f0e80883ce876b0b7c3948d5287471b7c37a4385823a17b40b74369847e40aa13ec33704fa16647da84770a8a19ac786429d853a1c7421343458b3218bc2a28fb4866b126c6bf430188b62c7a16ac45b22110a7618f83210da909f624480dd1b8a03ec3c1903b1e7909ae0ea80a284bb08fc87d424d809e42e2125c0d9044106d60da8750848313bc29e80208007000c29b421f80061b6a105c0030ce5069e0018516830b000c1204015800600520b8c00309ad053e00184b4829b000c220414b80060ed20a0c003083d04a6001840280ff000c200406b80060ff201dc003078900a600183c2804b000c1b4402180060b5200dc0030051004e0f78170800700ec009802500fe068c265814f0296161430f8583056e3a4419a818501c60384001824b1e620efc00d881702fa233a001c07f029600940d180130c3e00ec2c2814f056e3a44001806b0b060cd407180e10272193c24e901d06063da414e80e90415006e012801300fe068c2c1861f056e00ec26585850296053c748806b066a0384071864f093a40743aa84c30a6a006c74383bf089600843468315091e17e2035c01300fe068c15a861f0049004e0128583049a04a40a6807f029600940a0861d043e068c009801b034e38046c28dd51c0e025c1c5838506ca37ec6fe865500d63db47b9424d829a01fc11080e3034d050601281410b060c1c842421f804a132c26a860d0b06050410f9085060217c20a0c12900fe068c0d3814b0996130c29a838507160d9401285830b0a36147018dff1c0a37ec6fe83c7074504a60948140849701fc0a6814b18f508c60d58c72833b06a4635412980fe08b4094414180fe20c41138128804b009401dc07f025208b4113879e804b382401d807f0346053c0128bfb1f01009601d8013004a05041548106828300ec03f81a3055e099412485fb00fe068c0a6801b0296365c6ed8c7d037215bc27186230b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x407c29b85450b323e344c844a385de16521d5c3ab0946176c2ffc9e502fa24d22edc48f036e1cc4399873d0e161a4433487b7075a3c6420589de89470b8417b84a30a6e194c2b3ca2f02fa260a251c2f7091e44c40db43ab81660eac251893500f21c5c29587c1148d128e32982f70946260c170853788b6439a251c2f701660b7c2958f150dca1c24254845b0f822b1a1d5c48f036e1cc438587b70e7a19a4399869107560eb46a980b3064a1f0451f43ad881624b21d5c48f036e0e6639e866905ee43ca1c2c935150e124400e84a6868f1cf416f8fbe82b70eb439e402b805617ec0ad8a631122257c3298b2109220bfc23a8f99094e158c2b387330d223a546a98dc51eca136c2c5855c83633a547b2854521a2009417781650cdd056e015815b091e1064530882f125e0e4c098865314d606dc39887330f0e1c2c36b86911d2a08648298dc51eca03f42c684db0a8e1b2429b415b8056056c0d8844b07de3bfc56b8653163215ac34041b1891e128c39887870ca61efa0adc5fb0832056c0d8812f8726123c0db87310e661e1c3488e951aaa259c0988f651b8a414c6a986d70a96163407e812e8363112c1c9848f0936176c3d6855f036e1cc438583cf068e369a0adc393091e126c20c84a30e621e1c385815b07de118c1c28967072617ec0d8438585fe15ac31f83cf0b6636d20d8c48f0bfe04c425187331d2a1a4482991371eca353c07e858d09b604ba0adc48f09461cc438583930936176c3d6855f079e0d1c1f78f1c805700ac5888b1f12be0c040be8eaf0952283c553873305de0fbc3488e951eee414c7b280a501f615143e090d103f61ecc0b2811d0d5e0354199402b891e00ac530895d11122c5c75784a708b62a943988733226e1e1c35f86911d2a16742cd8d551eee414c7b28b19014a03fc07e807915ae0bec3e08a0d0396029c0f2854902fe083c10880c50ad2133a015c48f08320e4c015882f14d224bc22d81310bfe0e640db91371a9e290439887330b3a166c3c3870b0d223a547bb90531eca029407e85470f821b1c535821909a900ae20c802b02b6116c4b283ab1429056e1c9848f09461cc4399870b0d223a5487b912302620bb478c8137026a202c05680a901fa18bc6a7862d0a8e152c2cd86c709aa002c2b480c50ef100ae1c9848f0832077401581b70e621ccc39b87870d223a543598d550cba259c4568b2d0eaa04c47b28dc51eee414c6a785450a8e152c2cd80a5015a02a407e90170d8e26d435084d5001602140ad817b036100ae05987bd02a600ac225845b070a259456f87c10a062ab2015c0b30f7a123c25187310e661c2c3488e950f6e086c3e182b10f8a00ac7bb47c592ca3afc4a0402b9aa602b40548aad152a414c7b28dc50a8e152c07e83a90b3605fc6f1802b1bb91f0e3e080b3861602dc05980e109c51f0617780030f7a07ec0b2816703a2074c18d47b789364074357855f0f6d1efe6aa8b188f6b1ed44b3469b85ba1a6a3dec00303f1110617084408f77152c29b47b9804a07ea3dbc0c10ef11ed64a7896506fb116c248837c8f672c7c5908ad906023aa216ac2d5169d0e6653189e114c2123c2e841d9873207623d8c2e71e8d165674a85948f5f38846fa81a51b9916566cc85948f5715c401047a988b2116c53a479f88b626423bcc48f1ae51dc6294802088633ad428884308197189c065476988e63d9a199c2d301f20cca3b3c49920391d9649d8ebf12551d7685d81fa84a308dc08082508eab116c59647518b0e1474094455383a6154a32bc5af0cad1d361f7843f00fa3d7a394c45b16b91c7619f8edc8e330be417b8a868e2f0bd417b8a548e2b123c1c983d907a11a8e83d86a321151c361f786ff88c63bfa05ec343017a0efa338c4330ce11bae2b5895e8db70fcc023832c8d1b320c33acde1035237fa339c1fb03f2013c19946719f8e19d41d841b383f207ec0d987788aab067c3304003861615542ac820b000616047e3466f866607ea335c22b06290da615483688cc308fc15242598002096232ecaaf1d7e2cb21b5ce33191a0dac71d4657868244ea0b7c44b02dd1956170910a8c8f15e466046378b763cdc65642318462360a30ec5b32102088230cc07f0b0d03d607a821c8c2f16cc14245f99d1e33fa259c2f70965133e26785368be3123c58d45d1894e3b0c78445958d223a4a2bdc497210d15be17c82f515fd159626d855d8b421d8c26a453d8c523bca030c1411f2d001e003806082ff001c0bf400b800e002a29bc0070e31145e0038f8a8973001c25c44d5800e1c5a267c0070cb9132e0038656896f07440a740db860e156c17781cf1f5e286c7ed82cb017a01fc7fe80da896b156c7fa4295839e0c1c313849d1f3e0c242bc857b05b23aec2ca82950be912ce17a8a568433159431b8501079d047e7fe8219023d12be51a817d16a9127e234911288e3116c3b844479ea61d342d04345868a18b2222c23f1af9107e20f8a8a885b14b4598441f9d7e292218fc45b063d100e0bc822b1ba9097e177815d047e097a1eac15d21a107f636f840a81eb03d40fe43a38ad6421a190c2f905ba35541148e8e863f198475f41fd80f6047a0d3c3d90ad6441a01fc2e1007e33a2089c68f0ef6197c7b24009891206141a18f3c800f07f4089845b0746001c45581fd0896002420181130262) (q (ReplayFast.packedGroup 6 0x1ed60be89848f67124417c87c88e7f28c424882f90f9228ba376c3d907ba036418381cf004a087477480e7012a06d4571873f12d50c6632786ed05c20c643d984e108b614dc25482f50e661a443a147b38922174218cc319147a282417a85368633124417c84a70a6e1cf418c8a068ddb036418381cf004a3ba475382b11c850df601580d90d5e0df4376817d0f690df618380d920ca046c08b86af06fa1bb61ec87b286fb1bb450b8a1506fa27f2376c0d9060e073c76a80251dd21ecc2af8ea7091e06dc37687330d021f5a3f1c5d114111f8684387df8a8a07823eec54521b11f6e507817d12bd1f66784891a8faf1a444b38d531d6e0bbc55746ed95be253c3768a948f331e644b343c585da0f123eacd531e3227ea3e9cd53154113ee27d84ce894311644b9445788ae12823e8c48f1461063e1ec818e8f9f14b455847cd948a354c49947cb88b214b459b42c3969e0b0c57647b988b6249a123cf0913d505ce0b980e6848b15647ea418f96d23afc5644129853e0a841698245048e06440c781290f711f0e74a8a93127a3c2475f89ed0b2a293a28ac5151fed05ae2d7810502d51ef604880e68ef324b478c89de8e87256478c8a088e2f123c0db463781661ef2279c2fd0c6d004e27980128ce30f643bc4435886a19c2128c2e504a1096613382588c2f0bf430b4711839e26622c9c2ed0b251b9e16f86e68c2f04443a145bfa286450228bc96904f62cda1f0c2f705ea294a107d0cb08162a5a086c2dd0e1d00ae28b83e1005604345978459041e29dc3298b51004e14bc11589c28a2f0f84015820f169e0434597845914ee0bdc170867d1e160c445a886dd0dbe01e435f86cd0d223a545768ebf203e2ae426d859b0f8625d45108dd920a6072c1148549014e02ac07e817f1cde0844060855f07623f1c084861680570f84015810d041e0f6c28b8a6d0ca62cdc6aa87930cd219ac29789b68a2f083c1f0810d00560f6c53682f7091e186c59a43e1841e00ac1ee810d07b229bc17b8f0b074e37644b542d585c20e8a11dc2f70c3504362968717041e04343e382e104762d3c5a884910f9108ee17087c7091e1f2453e83a316b9043638b8365041e00ac11d8b4f14ee233417b82e11e160c4436e86df00f21b343488e9515da407c75f859b0b3a2ae44ba8dd91d1a03fc07e87c307c2288438880a70a92145c265817f0b7e0434142423b8e2e083c015823b05ee0bd416a423b891e08ec30d897a8477123c09882df0a561f2455f80790f862bcc5138f0b1bb215342a480ab014e29f478a86dd039608a435f82b3047608e40bf8e6f079608423e4c45b0e1d1f1e17b82f914fd1efe17b871985be1c3a38bc52d00560f6410787170e321efc4c1800513091c5e1ec8717130624d4220845b05ee248478580b3074e118403c87c10562334a38bc3d90f7e01e438b47bf9bb20e9c1a847bb8eae1b7a1fdc2df0eae0bdc1fd47b7930a14ac564420f8056083c3d1c7a316220f6c58247a387ba0f64583474f85da1d3c399420f8a5a00ac3d18a611622257458b848f05da3abc22d84a5154a1cc439987870d7e1a4474a8d55026a3ddc6e2862f163203fc07e859d0b3601e43e18ad7141a0bec0e580a703ca15240bf82110796083a3d1c3d912be2c7c0be8eaf141e2a9c3e187a28f5b116c69047a394c62c8424887b3163e0c04181811d0d5e3ea481c80d5154e16cc33085311e451e6678c8a16899f37142c580ad9eee3d9405680a90a8e152c26746c9922a24a44ac894d203e0574156823f05de4142350c73d0cd23c5232ac1d103a60e6a2ffc2ef21a216540ae82b489c3264451e817d16b90f5650b896702fa2c621d5cf19034e32b450b41b19e32354c4f841a7a242253a015c02b034e06c41d58a7f05f2124417084a70a6e1cf453e86692196102c522836914a50eae17b83ab16a2195424882e1045608a4253853713862884399873d169e3a5433490d9203e432c2a285991f1a2ae21d5c48f0756129c398873d0f0e19a46aa869b14510eae24782f7094e1cc4399873d0f0e19a46aa866b2196272c560815d21a225f20d8c1a7005606c453b848f094e1cf4334840b05ab01e452941b1834e00ac0d883ab144208a432982d487570bdc24782e10a6e0bdc78382290ca6289a0d8c1a7005602cc17b81b1091e25d429587c1157106c617b84e1094d069e0158419075606c40d385ff091e06dc3998e9507aa176e784891687ab123c0db87331d2a1a44398870b0f0e0e4c78c8e8d13da200407e91071be63b3c10c90d90ac216441c2c6c90f75069e17082f70a6e069c2b38385130a24841148654870b1a745188655039b08ac297899a834f0bdc1708537091e069c0db8f070e7a08a43348a3d0816118c3cc8a0883630eac1ea8385091e06dc39e866903621c1449e41b1891e06dc39e86690e663a5434887310726077420c813105be3a348818d5301f603f405490d9203e102c36b85470b1a1b240e6823d05661bd452e8a4f023a1abc3d180d503610f5617b85db07aa26141708655092214dc11584a713062444399873d1d2a19a486c901f219615142cc8f8d12890f5617b83d5068e129c254849108b214b459e43d585ee0b7c29b852b16d22b1c32a84910456129c4e883d50e65176e17b848f034e06dc399873d1d2a19a433590cb0f0224544a682e121b2) (ReplayFast.packedGroup 6 0x1c44379818f0a79152e5278d53127914f60d182b71c85145e567898b1aa61a44399871716c5141e17b84cb091a1144270c4a50e7a19a486587811299132e567852b131512de16982c904dd0f5615980fd07a7196c26a43c594060c9449142c193ce05f449b42bf8882248a0c4c4b703110ae6000801d057e124438286df0dca1c247d384a7000a0b0422c875705710b063ab8988857f114433e424f8582093a15cc52d12d909760c5861d20fd06c6265867e823f41d408f41a787b22c6a097cf09141d000600e8001025e069c744896712c2114425287310e663a54891870b0f0e03641838ed512be157c1c983d90c7a1a7c1e782bf08421b5a0d3ce8904ba0ae433684510e621ccc3c3869103621e6467681a7055208fc3488f190e161e1c09882ed026e07dc3ab8d7d07420b2436b81c30abe283c34f8421079d0ae65088f190d221ccc0db8b1a84bb03641838e89039e3b54376855f078a19b422887310e6634843c3870b0d220ae434f8d53026a172407e825d1d2a1a444268aa7099e1d5c1c9834d079d0f1644c8b1b078a0e4c1ec81b70f0e1c2c10c83cf07a61ccc34f80650d223a5426780fd20a504be000801d025e3a2400f896712c22594252830701b21cc439987871d2a1c9c2af8ed5224504be000801d060e0364744801f094a1ccc3488d53025e1e6455781cf04ba3b52097ce89003e129439986911e32354c39a86630e621e1c06c8307025e0f5428b90f687ab073c76a855f0e4e2ab412ecfaf05de083e7ed807e825f2c945548a111d523ebc17781cf1daa2b6c29e807e80030074000896712c224bc228808585fe1bac6904001803a0004098820f025e2c9c246866d08a21cc439987350d9a1a4474a86891aa629ac4568ae10f322abc08882ed1eee414c31790d102ba03f41d089b50dae05e41f4812d050a02142e780ac825f0074000820f025e19b4398878719da29446aa8ad8825f00740978000841f083c593866d05da0f5439986911d2a354c829862d155e03ec2cc82a904b9083e2fd812f0cda114439887330f0e1a4474a8d531e32083c176880b13c207dc31690390a8e152c1d5c5c3063317242ae420f8632083c52043199aaa083c553412f8bf629940978b1a841f0aa42514001803a0004107896508b6141c4b3420f803a000418c820f08b6141c2b4844f0e621ccc3c386910755083e10784e086330c6422d8507164e113c3998e950bfe1972283c4911d521294398878715b640f45284319965a083e248820f094e1cc43c38b2519da2b7a000c01d00020c6428385610ad2113c39986910f3115a60be8a368ac3116c24884a50e621ccc3c386911e32284481e89e08a0f12bc33687330d2243da000c01d00020c664b3849112ca116c25287310f0e258481e892e80030c0c0988319165a116c5938e89115a29ac227830d05da0f143998aaf0d223a54868823f05de16547bb90530c5e18b4000815d02ca0b6413080fd0742166c4da81d11a9e053c1f383331642015c05685bd069605ec2b4850688eb12342478b628633124418c845b094a1cd4331847505fe299428bc5b921c911d6248845b094a1cc43c387ad1b363cac58d43198922083c18c82ff14d1083e00f820e863311d4534856b163d083e3a784a481bf1b74089906e8057354c552401d8056083c32380df01b21abc00e8b1915ea0b8417a8b51091e1f2c387401d89220c6417c82e1003a1c3c22c8560803b0be4248830701b214ac00e8fa7089611643e790871bb2157c0528ec901ce138c0238edc8633124418c84a70a5a1e8a18cc46307de03643578ad705fa0c1c832849b0e621e1c31e855f049614bc3d242c3891e1f22107c02b01be0b0c18380d9041e1abc8328b1912fa1ca457a810905ea0c946ec86e1014a1a2486b80e6858700ac06f82c301b21abc24886330c9e0c64252845b144e25ec58b82e905f21f8478543198e7a19a418c845b1d522b5c37a895086331cf433487330d2243dc37a897a85871644319802b01be0c1c06c86af20ca0b0c08b811b07b60c6458285171669164601581cf01be03640e186af0abe441c3408ad68ac314b44b444d18a9215721eeca991aa625421c2c97b1aa62afa18cc1cf004a1cfc774427f92420c94500415b945e249c503848f02b606da06fc0df0056083e24d83090bd217942bc80d90442070c1d88c690a52033a077c48f09222c8206fc38507b20f74077802b01b21abc1839065022e046c18c820f06fa0b8413f80df218109fe248802b05c20c1c06c906502121abc50090870eda157c225824b1d9205dc271827f13e61c7450c438581de00ac06c86af060e419408b811b041e0b8489a837d091e06dc39687e286fb1ed451840ef80560364357830720ca045c08d820f01de0f643ed40ef80560364357830720ca045c08d820f08320f543ed8491072606dc2e887310e66202c4fe891d0f0e1c2c3488e951d9e1a0417e82ed0c760864829862f0b2215840778384841f036418381cf1daa0094774855f1d4e0df4268849105f2441c31e83dd0f26039c3348095041d13463d982f50f6e123c26881b68f67256457c8aa1091e174c0db437d839e3a9c376837d0f461cfe04a80e68ddb1f5c59085678e661c5a1bec4910d02129c4a785d315290c66015830701b2419408d81170d5e0df418c83d90dda0b8439f85670f66))) (q (q (ReplayFast.packedGroup 6 0xae41e240a9825e00bc1708001003a02a42468451094a1ccc39e8e950cd240a4117815b0bb606dc3ec415b805e04bc00e8001015208bc1708451091a129439e866920521ccc3488f191d1a03f40c7815b091a129439e86690e661a4478c87350cc63a54398871b093a0c240db85b304fe202430080d90b360ec40568109085506de24e81b682b712740ad81b781b215e418482bf0761063e228848d094a1ccc3488e8d01fa3c6409887350d123a54398871b0e16091c4f288010726407c36a859b031e02b40968715085601642de84ce81531274054848f036e1ccc39e8e950cd20aec16080d907623c241e2857906120afe1108e8118d10aee17082f7057e1f24257411f8616189c08f42958a7a0f3a097c12f0256000213cc2f7219504be097837d000104be00e8001005e04bc2468451094a1ccc74a873d0cd208bc13c83ad02821d9213cc48d08a2129439990d104f20ea42ff427988a2123409884a50e663a5486c869122060e846a783e91d1a03f46a987570e6a1a24398871b0e16291c415818f015a04b421583cf0e2a016427d422f891a11440a8c399094904be095837d025e0f644bf83fb150104be097848f16c22a0417082f70a6d04be25387330e7a19a48798e9505ee12cc49b8333083d00be0178001003a05442468451094a1ccc74a8f09091a114425287331d2a1a44398871b0e16202c48e81311eca414c7bb8757074203f46a7812f07d2063c05683c3085502b61a6834b0159063e08484230762030438a4151942225841988f1882531c5c054ca2b02fa25fa017c129015200ba08fc1cf01b2047c1d840a980020074054812b8a4a052a054c0a9091a114425287350d121cc4385873305de0a5410d81dd031e044415d83d904f2068c0ae822f087604ac21080fb1f2e19242668fd90a2205440ff82728877408c0e34421893a0c2c09580fb208a16142c18f8f09ce3f1a117c3d90762030433887151abe08bc6b14279856a09e433a812c857717fc4af42798bfe24320c7c5ff129d02a64b08b1b091e06dc39985ff21a2059c0a5402f8252000400e837d031e123422884a50e661a4405487310e361b34017811108a212343268f970b6614b42158279154e0d2455142799aa63a6417d892e81532a546a9894e805f123422884a50e6a198c34487331d2a1a4439886cd0f8a0aec54a8aad148204447f982790b823d947bb859b025a00bc07e859d050a151c054817e825304a4000814182820ea60ae83a88283189c1778fb703a20c1411f9005084209cc2d385af09ca05042ba8fc688430414081814f084e0ec21d4c62705de3edc0e88305047e40140b381650282053c7e3855507610cce18282ef047e40146be90d102ce098c0a0833286fb0364356418f831e0cc634885671635069e07083b08253000400e81a7093a0ae42468451094a1cd433187331d2a1a4415d8941155a3a5434887571b8a3d948688f770b32151405283a9066205840af8129058e1dfc199cfc71d3e06ce2ba87aa82530c140fd81d103a6053c0a081b302510cc615b872b1c590aee6a987c4834f12744b08aa9034e0ae63268dce834f007c0d383fe831f25846a98aa8821b114438740018572000400e818f05760cc44c589591252123422882f502190cc616f83310cda1ccc39e86910cd240a43a143318ade3eac51b42bb803a000415c818f0576123422884a50e663a541988f0912510cc615c8001003a063c15d800105be123422884a50e661a4409b80a51d1a03ec15c8f190faa04c43988e950e161d5c80f862f0b320e841d48d4f059627b419882a90a5e09c435a8e2c8663193c23683310d6a0a9c721433181b208fc181827304e20b240e1821d0abe0df4147828d079e10842118d74859712342288332857715a44c5418f831e0b2c198848d08a21294398873d0d9a19a415d843b127a25640e7830701b20bd4088821d205205dc6fb443b85be129439982ef0e1e3adc52e42bb891a1144252873d0cd21cc436682f70cd60ccc15d82df12b22454675852f13210cce35084a486630b2c177898b0ade2bfc16f90291bb21b7c0528e950c5e0cc42a28eb115190cc616f90290dbe1a4474680fb0dca1c2437186b31d2a01a43ab862f0b3214dc254854516de049c7c68d2713b2054c1158cf485970b2c2468451094a1ccc34884e105ea1f4c4ac42cb8ade132a0c7c18f0662123422884a50a2e1ccc74a823f066624f481682e10c5e1514165433385be123422884a50e661a4409b80a5047e0bbc1f38333055235f21f3c2ef039e10ec816433385de123422884a50e66145c39e866905be1a4409b831105e63a3407e80fb02621cd43318e95108e1f0c549901f0c5e43442cd83a102ca1ba46a781d107ce053c1998057015a16f4872451784ee129439e86690cd60bdc3998e950492077438c86c90a0f186c4c84331847e262c2838a8d205a036419845078a0e0f645b1450785ee0b7c11f82ef0a6e2dbc15485ad1afa360436f866b13b1063e28b848d08a21294399818f0a0e0f643ab89848a0f141c2468451094a1ccc348854b091a114425287310e161c7c2af8561130a0e4c1e783490a5a25ca2b0c48d08a212943998e950d221cc438581311aa63a344358ac901fa0e4c1e78d4f0a7b0d341a583e90159063e2838517091a114425287330d22152c74a864f01b2) (ReplayFast.packedGroup 6 0x17ec3278063025e0fee17786091aae074c222406385c217ec03183fb045224a43dc867c87f717ec0e682f706261b743c383fb1aaa141a0e6c491091e2612031c2e105ee018c11483fd0f91018e2fd864f05ee0c4c36f8e95039a123c1fe80630fbe43620e6c2f70f9100f60e6803d002a127418580bb0ab607d480b81b1075203e421dc43b00323fd488280970ded03e605d87c0807b005409580f9095e11b417b82e1124e2624114803c895f03e417b82e11306249c24782291e0a12a6225844681f303e423684490f7d11b6246848f16c1113608a91048893112c13e8b40833f0c2c3578767089a17b408e8661054e067a07cc2df02621274185862705ee122414583ef072e111c22587bf091e28bc11481cb01be36ac2ee82b30b3203ec11a8415068600ec07c4447893a189c1458397072a0fbc32b820b09861d34221842d820a00220e6c015039a02ec1778d57048a0b4c0e9842d088b14242be443b884e039c81b813e87ef138c01d844907ee109a216c6090c9e147430686151d3e00821f3d105084d0e762b587948423119c1a241cd85ee0b840e680150422249c49489210ad6348422c8451123e0fd4491421185ee08a41e989851b5616a42478f050b32151422584591f6a25ca031c2f70452072c34d85dd0dba1b7c35f80fd0d223cfc881809b006a018a0e6c2e1002a08441fe82f7039a1c4c225827d143d07361ce82f70f2a15ac5178489039a28bc18983e70dbe164c51542118d361b9438482f7045219b41e9821116d22dbc24786a316923c12108c69b0dca1c2433682f70452177407d83dd05ee2d8c2d68fb3091e2d0c22c8f0480c70844109814500c5108e32f90d88843001449e441f8b723e6a1fec4910fa10f4e22083d287f7186c4c143e98bb242da1f3c2e1091a0c4c6d585a90dba1e1c26d8e790c7a170c22343e1889618921eec5ad20e50f4e17b869b04521b743728dab0b521e1c38483d287b312242c943d389b612446aa910d1f4e129c2c584590b423bdc3b0415b891a0bd40ad43cf8176156c33b43c58bd6179c01483c2835f1514800417b82f606ba1e1c3bf1de20d041fe42c5858e0b12047c093011e006a198c3311efa2daa074cd3701d234a40928c5081f303e4213813e836302dc7e6404d88d20132083c7971e810326006810680c7018c0d880c8873f087c76f439981a63b221c2c22d0452269a1bec185059d0d6e5418179139d0d365488b0302f227721a5c39709850cce3b98d848663114c22a8b44859f0efc1e08343072e006a165c2d30486101a160c15513610afe2cc8fec8293284c0578962828f051c0a482b28577196c005427f89260e4c1eb864283e30bb40f8426d8fc20d4212dc35b09fe087e2898edb0441047e2cf86e680ab041402a406b80d6354a00ac015025604ba00ac0150002007410f811f0cda1cd43318451091a09b458b825b12f5047e0008015003a04bc015821f0cda1ccc74a869108a2123456b895115e6436438c822f07c2197c08f89fe843f2bbc4bb8b551626116c17a821f0e3109b62e090e484b70bd438c402b802a000412d866d0e661cf434886690056102c1ee425b803a000400a8aef12ee2aec6a986910dbe102c58940a18976028210fc48f169502862ba821e802b0004097801d04da00544ae848d042e25ec30d82f7036e24ca00ac27f025e0074000826d0cda1cf433487350cc61a243998e950d2212341768f650666005405087c9045e0bdc32f81b713c5028610b8a270d3606dc53e4015825e0ccc74a8f650d223ddc052905301f6085c2288001003a2c5c50681e503ce028400a82b90272038c83e4015842e096c6c6846905720354068813901c600548828055084d028619986911eee02943138fb7057202843bf8fc685730ec4073810921ad09fe00e8001025e09b433687330d22354c55282e1091a085c1c287c905ee06dc3e6426d96260b845a5848f042e2d543e482f7036e29e2117c45b0df106d622882fd0b9a3e6a0adc4510e2504be0ad8001003a0b84097897712fa123422882f90e1d04be170812f091a19b4399873d0d223a5433491031aa640a40da8ac115ea43641178b5d031e181c514422fa0522bd411f80a50f920c543e381e507ce28a20dac4510045063e2d6802e825f23545ab849105f209ec299812f15de102c034908706a21b7426d85390f0e44342e285cb0ab904be13d8b550a662aec2d6802f144604bc17c84911e0a3e9c0fb87330d22197a0adc15b0cda1ccc74a86910e621e1c39e818f08a20004117824911122c644ae8ced02620bb48298f771eca371456b80fb01fa029426d859906060aa4094802f04e20b2450681df0a92091c530852f01b21ad410e841308ce06d4073424785fe40e436c85c30b920f4a117c15b0cda1ccc34880010055063e000815b0cda1cc439987871d2a2c64327895d162e1c9c3ef8f648313075400d402b805625720adc001003a2c4a097c459085904a6154844481533d141cf8515059d01ae080906c805f0bbc18182a9047e36c484f826d200a400c12c806b03110006097802f0002007417080a902b604a42468451094a1ccc39e8e950cd240a410b87d88253248c78487830e1204a20adc0a9025e00bc000801d02b619b4399869105c21cf4334902905963e7c32690310ef1056e24e81290e661cf434886691e32)) (q (ReplayFast.packedGroup 6 0xc452f828b07b611641c884a7226e07dc6a787310e66136c2c687870e161a442c9821920a6193c07e83fb0d8e27842a484d48003007400f8001047604ac03189410aa60f3c2ad81f5017643140b081fd063a3bc2000c0011549018e00f801d13e2072c11d8aa7091e127418586271e8e04ac556845b12820bc409881fd094a01e41458731152a3ffc03141fd955207f4336423b803e0074557812f05fe09043d68aad1a42114411d8aa8848315ac553423b92822a9c6aa83d90f1508be0f389ee834f11644a140238c1e42d200fc023003a007c1e28015013b11340c2822e803f04ac00a803b003e02740d381fd81f21cca0d3c66d0be2129207cc4890d223a548298f771b8a0fdc7b2409d803e25844b2894f089e170439a86630c0500ee244849d0616189c14583970076004400680b9020a0d0c1be8cb50b4e4114120403b80760f9c1d8408592be0f6c4ad4023803a008c09780850c9e259422d896705fe0fec48e809d083e258204ec95f1aaa1e2c3c88e950e12449c04e859920f6256a042c0f912c21144042896681f304bc4b383f512be256c22c846480570e54145402380460074015409d891e0f6c22b4063890a3f8a015c0150056018c17f856b1aaa34843c5844b08a21164244827d0b262c22031c5ad00c6112c22c827d161d018e24482ed091e129439987370d223a542c987031eee414c3178211164e029407d8545161e425c1ed834906560dea01ece950d220bb47bb90530c5e029407d85450a1900ae00a802b05fe15ac3d68d210896116413e8b0c8057193c00a848f0eaa0bb425287330d223a547bb90530c5e18b405280fb0a8a166484b8337161e0f6c1fd8a170cbe386a011c12f003a2c8401584910b5a00f458d81b500462b640178a0e807b12242c983f50e6600f4583402388a2008a015c01d1642193c17682ff163e0c043d687df03ed008e17f81cb05d204c47d08d21207207dc39887330e7a158c2e6854d05661a4404e824701da04d200ec02b003a24ac015801d002a0b7c0118a4d08b609ec5278a47091e1c4c25282f50e661cd42448a3f0d223a5434483c5026e3a3486c80a501f615141e082b906fa120409c8f48804704ac015801d002a293c03183a90045018e24485930d461ccc5218459069500ae03182f7003a00ac0d389448057018c17b82df058603e403182f7003a00ac16f849d0c4e1f24188848d0dbe122456186911d2a0a2c746901f072a0e5c07d85991d9604361a18341063503e6031801d01f22514247823a81f30b7c03182f70586018c00e827b1591018e00e802b01f2018c00e812b129503e6031801d01f20bdc095846d159a114433685230e6608a43488e9513f23a3480f80bb0ab603ec2cc83fc81f3018c17b801d0d46194c5638ab7091e116438c406380c600744a6849105aa2512031c12f003a018c16f82f701f2123c0fe810d159d03e607c8ac907a627cc29783ce81f30b7c563839d15a9018e00e848907de018c0fe8ad50dfe03e20fec2df073903e61f78ad51542118c0f881fc80c712245638ac90d46164c2488ab30e6600f622c84a4803b007401e801500c6108407c8937089e056c399892d1d2a113424490d90a8a0df41e2c0d5214103e621082e1033e24b417a87c9091e24d2031c44500c60b7c2fd83a908761ccc3488137014a08bc2ff80f8845f0f147cb8fc70aea16041e185a71a0103e639e8669064a1ccc74a869114ae277c2468423045d018e222819f0616189c24d8489088e0a2c2258461086a0e541cb80f90d223a5474680fb203e166476583430682018a222c5fb088a193c1fd444584f627b422d8a870696123c1b4c733045e1a4474a8422807b005400e803d127604ac1b4893708a2123449e83ad85f21c4a1b4c65306d224f4248892d05ea0eb417087130dbe112c22c8e95068f0d14498403d803a00f41a3443b894a3e842478a80868f0d1c16f812b151611b422884a50e661a4474a81371d1a407c86c848907ef029407d85990a8a0f047fa849e868f0d1c16f83a906961ccc3488e95026e029422683f7089a122418190d90a8a36b41be8119027d0fde16f834b0e661a4409b80a51d2a122406a87dd059d0d1e52e82df068e0ea6225845108b209f453840f98dbe1ccc3cd80f8868f44c41a540f9864a295201ec01d007a067c3298a5b150a0bd424780f90e2500f600e803d06d22a4c01180f98d461ea201ec01d068e0d2c01e8347091e129c1ed80f90896297416f83110dbe3a541d4834514e90ea607d83dc868f29741a3434b9f4e12942478a8681f3297416f90571d1900f65428a55064a0f6436f401d803a00f2031c20b07ed007617b80630696007407c81a7891e186a07cc62112fd007617b82e10586007407c82e1033e0bdc490895303961a6c30d80691e161b7423785990a8a111c159907b086a08d41d485e90bca10dc0d383c287531274313828b072e0c2c7e38e9f07ee15d405c83c28697018c1a5801505be0bdc16183a887fb3fd424f8ef08753127418583fd0ab607d405d81b1202e0ea421d43fd85be0bdc3e485fb05ee123451586e71e1608a46ec85990a8a17740528ff51de203ec24f434b80c60bdc00e84a906963e5c2d982df07710d2e031834b0b66007425482df05ee0ee21a5c0631f8e160400e849d0c4e0bdc6ec80a5077e0a2c1a1834a80c7) (ReplayFast.packedGroup 6 0x334069815b011a018c06c83b1086e10e424c8627051601cc23b80f71da5056e24c80cd002a189c03c828b072e01cc0ad852b1276260c4ab848f00d205442cc844b08ed056e17b90e881ef03ec2cc84c881a7031c066801d131214ac17b82f5151606dc57e40cd802a25940c08b250d462c3422c83ff07b62c7a063c45b1d5e11c475f85b30f061c24252848b091e257c12082f305ee192c2bc8934815314bc054408583221784150403b81c6031a013c0b90f7900760428451091a0054000816101b2004c013849d0af200ec0db83b10612092c08485b302ee129439886cd050a2a5454f893f003a27ba013c015010a00040b0801308a2123406987b1094a1ccc3488e950c5e15140138941154e27c47bb81e7014a13e410883db1545009e00a80850002058400987b108a2123425287331d2a18bc2a2869101b20c1c031841902b6009c7bb80a501ce0efc6d6804102ea04fc063814f045d009e228848d010a005400081610026034c25287310f0e03644a68919019a009c12e822d1215034e00a808500020584228848d094a1ccc74a87310f0e004c3d8864f01ee18bc2a285870abe034c55787271559034e069879515a9034e002801d12990216042812b08a21234252873d0cd20c340c0808512ca056c865895705ee06dc49d408588a21234252873d0cd21cc43c3830d03020b9c00a81f501a6058406c808512ce24a41f6852f12290216228848d094a1cf433487331d2a1cc43c3818105ce092400a81b52192253c12e8211010a060a069c25512ce034c8654255a19224bc6aa895e83eb25941e6899082c30364183871f039e02ec0fa82190e2215dc0b0821c849f0fac14a4241a1963a6c75f42198ab607d40b680bb1435028e0b280a2841f122416740d789120df2004c00d001101be06b806e8083010484a416d879e05b2050c4c5014107a60008a4a80130044004415782ae065e87581e51975055e6e481571c39063612781e8807719342bc86450baa00ea0c5cb0f07b62c820c1c91d02da44ac48640f793f627c416689f881b708dc27940d385ee0be449e40cd929a33b449f40b599da199c11940a384c61e9a046c49d0611018e0ea80d3072e02d4051402f830a0efa011c47d08e602e410c4013802a092400080db002a09240008489005e16b4183802305520ab406c80630306004c882813f031211ec23f81970c46104432b82571ed2033c30890b480270c1c2d682ad055203640318183002641dc16b90ef1dda3dfc0cb80e7027a188c04083b308110206244913b08ee062c1dd4023805e14bc011406f811a0634040402384920004244802f0b5a0c1c06c80cd027e11ec011865704d23fbc111807f048606e485a40238492000401780d9060e16b403780f7019a44140c48197027e083c2ab80290596008a107c47d0ed2447c80c40cd8492000401783070b5a036403780f7019a41da0c5c3f10051004e244825504c2004c35a85510829060e2448343020a1e5c848841482d7124423a40f781b208fc2268dbf01ee006a037c489068604140b5806f030610541f8840680c7118c031810c83070d0c0829071212d058635380e6821b036418390650236045c27180f7830a058207ac221043a142406740cd85a60b2402c406f85a60b2484f4059a2023faa017c02f002900c618381cf1f5e0bbc107871e805f092400080d9006201bc244827701b6062c804802f08320c1c100845100b23494066813f08f609a407a8e4b051e08846fa87af0aee060c7c1824722760cdc12d40f59ae210647428661084a030c73b40cd889a036408c818502c210b40a740598492000406c803100de062c017841900b211a2037c0f502690166244833704de0fc42d3841521fa12fc22680db01b20c1c7f48059027e11f478680e5030a064c1c1808080b331a47c282408063062c124800101b240240178419040217cc87e826f168211a4018825b1d0a34940868e77048e04f43cb850100ca03347a786fb00b20d54072903700de0cb407b80970a420d7c1e1426f8a3e00a42938618847701142a0418983123ba20fec1d70445065e2bb8196831700bc20c8249000209bc32740599a4a32ac02c8e77048e0fcc2808354821b10640864135854e3cea07ac18b13320464153811503aa03d400d410d968211a46b88e77084a3a1207ac163213a1b0a065c2d301e901ce1f7848901960e54086402f802a092400080d904f609bc327823b091e00bc22482ed094a1ccc3488135026e03ec05280e704e6349473d824700e607f2139c4690712147c7fa8cb50b4e00a2017c02f12c109be06c849d036e1304804857906120ec416982c904421cbc28c807b09ce09cc143826e84f7036418390650d5e046c08b818502c2039c2718091008a010c15a86c31dd107f611d81fd1da1091e6928e77079239ea120cfef043908ee58d897f16c609ec5b0421981ce011c1de41fd87960f2474185131ced05860ea878880c70fbc84c403d817612d201dc5870a3a00a2017c989000a262a00fc5250041007622d83690949000600f8001003a2904531848f025629a422d8015125e1294399803b01f1007e000801d148204bc00f8a6514d606d4528892f14ca19b43998e95047e37147b285990a8a122422680f906fa0aa40178da90079007e24d8419125e04c45358491105e0bb424486a314c6)))) (q (q (ReplayFast.packedGroup 6 0x3640718739208a11e42f283ed007219242b8820b05a2149c27583df1d420daa01cc65308f20fb42f285b30616126c82280d901aa1ce409c80e101c60344320858500720f4402a8051038e019c27587490a69019e34685b30c4e177c1df8c8100ce0f7c0908087024a149c19883e5041635046d081d3049a099c0798672838f1a347508f9508660d942ef8067010e04941988e4480cf31d46248c8909ba321a02ac273046609ec1e682df1d5e0c9437383b9050e1b7c2cc844b220a128c19a801b1f2a1e9c02a40398272038407180d90346071c2988ea100ce0f0c19a8dc107d607741ec80391c990f661ec86d31bbe33246f08cbd18d90f6663a8dfd199632f46ff40399c7e335471c8e3119120dbc01c83d887db0ad42f485e50b6604e407080d9038214c429486371d42082c2b886490b0a0cd41f5c44b07860f941d4825502fa0ae21f2c6030eea19a41f183e504d205f418d43e5879a0b841dc43e38582102c16643d1861a0d7c0c8840304210b6617782d909b2137c05b83d087bf0c5c06d821908060dea1edc1a702f20da21e8c2c720810cc61ba83d8815b02b41e8400180020cc21adc00106b50e160008384869b00041a64149800205221ecc00107c90f4e00090be879b00047ee43c180022bea1dec00110390eee00089e8876700041ef43ad80022d321d4c00116b10e8e00088d8873b00041f143978002117a1cac00114b10e4600089548713000454e437d80022bc21bdc00115cd0da60008adc86bf0004580434b80022c0a1a3c00114650d160008b5e8687000459f43378002261a196c00116a50cae0008b22863f00045b6431d8002228218dc00116290c5e0008b0a861b0004594430980022182180c00113ed0bce0008abc85e3000456542e780022aaa16ac00115a10b3e0008ad2859b000450242cb800228b2161c00114490b060008a128573000451c42a180021fd214ac00113a90a1e00089aa850b00044d3427d8002267a13dc001136109ce00089b284df000449242698002258a131c001131d0986000896e84bb00044bc42578002252212ac0011319090600089dc84670004489422f8002271a10cc0011379084600089da83ef000447541f5800226020f3c00115ed07660008b1c83af00044e741cd800229ea0e1c001127106d60008a888353000454141a78002299a0c8c001151d062e0008ac4830700045b2418180022caa0bac00116b505be0008b7082d700045484161800228ea0adc001168d05460008b3a825f000446040f780022cca077c001168903760008ab481b7000453940d380022872067cf41082503366408e2e818f403409940b980fe033c11140a98c5218ac01040519ab635840d48c5e804f19040ec820a803f000450990dd1555007624b83a2802b176418b401180020042009c001209d00461608a04800b2d9c000c013002a000400880d905da009c002810d0172039c02180410a8a07dc2258008800b0044013849105da000400a8161003a014455489f505f200143ca80df159a157c3c381c31b6e0b4c0eb85b3216a147400f40278002036400a801d00a2009c5678aaf021a1bbc05c8aa101ce0bd478585450081004600a800100c60144013894d003a251c06c8161021a1bbc4a08f47002202e449f80e70eda023c0d34051800202a42258015018e122413e80cd08b2040429980dd0b32034c1f780510821034e00e8b08819b005406380a9089609f4244801d0002009c5a4845902022d0c06e83ef0b323a5c028c40d00a20432063c0150152000401380c708b203344b9849112b60b9c17c84d7210e14bc2a2855f043205b44878587123e187c26940cd815214b4063c2e7002a112c063845b08b225c41a287850cd243244b240c7804e1e7a054c0c70922034c06680c701de124417e8001060e06d407b80d920ca042406d82e7002a009c25281f50e663a5424483ef08c602a431640f78e262582077c491075a253a063c0cd004e03bc0138967004e0b9c06680c712b103be6a986910dbe1ccc252848f15f208cc01380ee819b03dc24880d300021bbc00e80f7019a258207bc0f70002354c3488733094a1bbc013816a81ef0004013801d0dde262a069c5d30949031e17a81cd0e1d02a62cc853a8003009c09780c7000202a424880d305b60be486486df0d223a546a98713089611641a340d381521244013812f018e0004531892f1aa61a4439984a7094a0f6c225827d14bd02a60638001004e02a45358a8d127a2a1c6a9852b091e1a4452e8fa90e66047454984a50bc605ba066c2db0799031e013812f01a6124400080f705b6432484386df0ad61a4474a8d53018e0544066898281ef03dc013812f003a1244252844b08b2056c6aa878b0d223a546a9895b05ce0d120adcb1b12be1a8c58340f78e621ccc39e87870d2219a46aa8d532192257a069c00105ce009c097801d01a60bdc12082790a56264436f81cd1316118c74a8151068a1282069c027025e03bc4b38b271aa61a8c348818b222d0336108845912d5031e248831e8153000401381811279009e009802680e71934054402780e6127400083090af216cc0638015003a06dc06c871f04960ec47a38177021231a40668027021903367738a9a818f01cc0008579093a0c241858015003a0364031824b15520ec4271802718d101ce0958015018e) (q (ReplayFast.packedGroup 6 0x18c1cc81d513320874151828d01ce00940e380890b063232040c07b023206dc06c830706ca020404c839903aa12ac10e828d053214b406c82010c9e0542040c07b022a04640db813d01b20c1c0a7808f067e08ec0738e87004a061423381fd0c9e147c2988527038e02e4054817707f20a64680407b810201ec05f85311ef21474046c08d056a056a05fc0810186034c05f8469002600040d0808d1c7a38dc1b781bd190902fe040852f00f614747bc40818f2e0c1c06c80cb002e04f412587770af215cc2bb82d7039e057400981710a5e0a8c07380bf0a4a03d41f890b5076e183c04040138c9e004c2f9846900023a120aec53102ba14b415a415d849615e4296815b8c9e004c84d41519c86395468a8e3b0a0207ca0a5c241054209ec01f8232826f0c340b782f905c2084409b8031057208b4187802b0dbe1bbc74a82551e1203e41d44137861a0b542998254811b03642bc808d076231a411040f7885611ac21440ef8b3e1154302405180a23bba063c6b90d22031a06ec48905da1a4474a81f1026e3d9424081ae81a7034c18b40db854e097a069c14b01de056c03c814b01de056c0db80db05ee09846ec80a5029603bc0ad81b701b60bdc17083110dbe0984295835101ba15140a0812f01a6110407b414b81de056c1bd82f504c20c9429583510dbe03746ec8545014a000c09780f702fa034c2518245202e052c15a412f877e03e41a0814a81df04bc0a8849701de0dec130803f85f20b8429583510dce00fc055815d210d03be10c824d0e1a03ba10cc23905f20b841a1849501660c4484380ef0dba157c3c381511aaa036c06c871f0a5e0984069821904b60c9c1168dfd0a36342a11cc63305c2094c11c825306f60be413083250a561b7406e84870f0e03ec676834307ba054407b8d5502fa036c01880d284a7093407782a901ba14cc130424d84c21bd42da86dd06861e1c37781511aaa036a059c495016507f61cd853f03f908d671d8e3306ce390a112c50f0a1208840d48d151c860f2c728421f8bee30320f0c13907cd077e75781c282cf15640b385af1a4d05762c585390b961592035c1550202354c8558693046a1b2c14f8253021216641f0806a8293052418d402b8c9e00ac0188e0902fe0ad40ae818d033a076416881a71c5210c4712856b030106761768747061d0636134839104c609540fa82e10bf100ae133802b031a09a41c8826304aa07d41e985f8831b16cc133864f050606340ce818102de05841e9830f1b4a1b7c370854f0cc605d41f7848903e2112c301419d8b66099c17e81df05820c340ec8cff0f161e3474a86631b8a3c242cc831b20f6067418b41df8b660c3c6d286dd0a8a1e1c0f08638831b0da41a5821f03cd00ae133864f0506126c1248e2905a20f4c1878e0917f21b7436f82b5028e3a541268dc51eca166426d858b044a00ac166835f06960c9c2a485b7090e077c1ea402b9b8a162c7b284db005605bc15c85cb09a100ae5fd85bb02c2153c0c6802b02e90b461b481810b760c32141c0130be638a2133c2e105d60b02128c25105ce0b7c12b425185b60b94134401180220e22126c39104aa16ec131423982a2056c0778317211a0dea118c1f507220954846826280ff149403f8750843f125c055420f8f0e082e6aa81d883a73b0412841a5843e362a0cec45d0c0505de0bb8c7d034a06720e3c27d046605f411741338ee6374468283cb00e900e6171803902650636290877082ff05fc0d382ff030105fe17c82f702d505de1188dda82d307347f8837c81e705e40f440e98272038c07440cf848209cc2438232819b0c9c11940b38b7202ae17c900e810f03ec35440678a5607a202ac161060214cc160405189461b7a01cc6950d261aec365818c805f317c6b481271a55009e18d82c102fa09a2001c4790616126c01c813f022e046c21b80510c9200bc31b800301660154013824502d213d40674027805e000c31b80510c920c2c24d8039027e10dc2f2811b0ca6189c105802703a6138c16c8543009e16c488940559dd613dc013402f8ca60c2c24d8039027e046c08b80510c9210dc1b18109005e019c2f485e500aa00a412e40558bd217942d98055010e00a60c28029041d021e17682c306fa0c6c07b83a900d23b9c17a845d0b3616740bb8dd906a21aa411080a70156152407e80f280ab0bb42d980cd010e01541be831b0dba01a477382f50d9a05dc6ec83510506088405380ab0a920ea42cd859d047203ce0bf81cc810f17a42f2802906720cec04340cd8d460b0a033c65300720c2c24d813f0212046c08b8363086e0144324802f0b6603340be82c1059a0bd40338351067e0cf42a28087804e006a033c0cd05da05f416082cd0572034c773845d02ee342411083ba805f17a42f285b3005e019c043838f011e149c2c28026810f021c066c39104d20334170901b1dcd021e0be82b907c6021c36f40cd84de070c2208268810f3a5434882ed1e32034c09b8f650eae117433c406784ba0b0c02a837d06361b7c03486911f764442017c029005d01561be840b0635014632985710416014429482b480a315c4105830b093600e409f843706c60144275852909d2149c21740518ae2082c2bc821b0c820c2c24d8039027e10dc1b1865309d60e3c29483d107be11740668e7a8073194c185849b01aa) (ReplayFast.packedGroup 6 0x11540cb86b51b8203a439f40b1800e07341d6832102ea026e03c800280d30b0c04d837d00d20bd417085fb06221b7c2ff825c80d30bcc2cf80688137036412e809b023e0bca04dc2c304ba03ac161825d000e073407682ef049204c406c827705c20e8c3be8dab0b521b7436f86e30b3a166c2a286bf0d221acc0ce8dd920a6054c05280ff01fa07ec0e482b302f608f432d867b09aa02c429c809b042503b611580eb81b608ba06cc2f7019f001c0e640af8a9e033c35e80ae81a7098c78c8160819f0ba40f540cd84160602065c263019335540fa40c782c205f40ba40c585c201cc0bf80c50386098c18786dd02b207d2062c30300e605fc17083130dc21a2437186b30dbe1a442d682a90b52414c7bb854501f6029413881530d6a104c84b844b08ce071c04481ad209a04b2061c2a900e605fc13b81a7065606042d6849504d204c416081cb04ce0c7412481d91aaa15ac3c586c10d223a5436280c7013603148298dc50b1e03b401a82ba817f0e541a58d5503cd02be057854f075d02e617382d501660b3a045c365011502d61b283b281570d941ce40a986ca0cba051c365072d02661b2835681230d941aa408f86ca0d4a046c37701a502061eb80d280ff1174069407b86ea034a038c37901a501be22980d280d70dc4069406386de034a02cc36d01a501561b380d2809b00cc198404b82c6028a021c1a30665010605484e480330064064403986e6034a01bc385077608ac13e40318caa0fe2017c4550259009e01784ed024604946294023896e136200ac0d306ba1c92009c34901a5003e6aa82ce800f0c1c06c80070d5e126c83280030236045c0078185021a039c01187bd034a011c02080d30aae004c32782b50469004e23185d70a3a02e2007c00f01860364003830720ca046c1b2839f001e1abc08b80030936005400980a5004a009c1e98dd904de438c12e401588c6105a009c0d901ce003c29780d9000e0c1c832811b06ca0e7c08486af000641dc7bc81cf0496160c00a400f800e03641839065022e046c3578003001e008c069839f0025008e39f80e701260622009c0d9000e1abc001830720ca193c0848013002a073c1ac821c802b020c133802707a60c443708689025a0d842df401381b2001c3578003060e419408d811701ce003e052802504ce009c1e98dd90461001e06c8201001e0ec400a864f000e004c15b82250c9e34547048e430046039c64680a5009600dc0d58da2804703947c9869719ae38cc2568e3a8027036400783b1002a193c29880d304b6004c2348f3b038a0fca003c0d9001e0ec400a8007026a14c4009400781b2003c1d88015000e029401b808d00620c1c09f8fe10072008a01bc273019a0902011c47b1e923f84072864f08e605dc0c98195006e008c05c8527009900e606c800f0762005400380e5011a00c43278307027e11fc07d8049019e05dc0c98195220a00dc00d85ef03aa3da467740378326122c88290fd004616cc14780631c11001e00a80d9001e0ec409b808d0062193c183813f08fa11ec10080e704d61a5c657803b000e03ec06780370206023a01bc0d30b8e11a422e80710f5d001e0a18f49011e034c234845d1ae2339c69282471a9603ac01b8006802b0c1c06c800f027e11ec00a810b01b20c1c007813f08fa00e41358015006211ec02c85770ae6039c047825b00860034037905517360b4c02c857700aa3fbc29280b91ea2165a02ac5ab0b4a02e2021c01b0476010c0488055206a05c4877405585520534138401581b200e40738081060e003c09f847b07620154195818104d20b9c6a9868f0d9a185c1b4852f002a01fc341801f0075015629780d90072039c0408307001e04fc24583b100d601ec0a582af206a073c3418055007608b426980111ac20444178407b860e036400783b1027e122c040806b0072039c23d807b059e090400a807f0d06194402a407b85f20944245826c8073020418380d9001e04fc24583b1013202fc01c806b84a207d4131833704ae01ec05a80ab0abe0e442d9907f1daa04cc119815504dd00e605f830701b2003c1d8813f0916020404c806b014a11ec19382cf020214bc16782af0482005403f805502aa08b401c40bf860e036400783b1027e02040728099014a11ec195818104d20b9c7bb868f0d9a185c1b4852f017e01fc00ac5a3002902fe1398f43003e31ac29680898112034a035c0a504a214bc06580bf065606040ec827305ce3ddc34787870d9a185c1b4879d00fe3d0c02a801f00d601d467990ab0b660f2c15e863e817f14bc05f40cb83ea423c03d40bf814a3ddc193868f000a0c7c12082cf0e1602fc76a80bb0abe05d413f80c38a5a034a05fcf4309a6015204cc30701b2003c09f848b08f60ec4018809900b3088c29682d3059214bc28e8525017216947f68f5100b1026613380a50aee157c03d8f770d321e1429281b91b8a0afc05c4081860e0364007813f08f6147429285830c2a06e405c822305a6165a03dc269210e098a031c1c7004e08b417080ab02c1008e03180230035003e06c830700f60a4c040876b0132147400780bf0b06092a007c51d01b2003c0a780d3060e030c3bb86db0372188c6de40c3852602fe14c90b5064612f405c409980f602043b5800f029e034c0db84690c9e1b6a007c0d3022a046406c8307001e))) (q (q (ReplayFast.packedGroup 6 0x14bc13e82850642090200dc015001a0b84009817f034600dc03080c50dbe05b43488e95003601743838056802b003438682c1002a0b9c00381a70a5e09cc11380c2802b06040098d530d1e1e1c003820b034d00360c78007002600342a280150ebe0b9a00ac01302fe14ac16781e921b206ec028400d8026001c0c7870d004a003405b81f900a6057c02780450a5a005408082cf05ce07a402b822b050d00960c7802702320454012842702e607e2013c30300ca001c0c7852f004e01ac1628069054901ae28e852d00ee3c8c355813f003211ec23984151eb2103a013c18f0a5e001c2f0861100d644e469780190c1e009a035c30305360b1c034c2d30eb901960c783e90912156c05d83cf017a0a241e182ab029e0212030c0370625015e0f480570315017e3278c3c80bb05841208155059d016e355841280af0b843ac4041848a010202ac037034e0b04113827280170b7c09883131b56015436e84db028e002c16183470a8e02cc1d58e7880170b7c18981310dba051c6d584db02fa15240e5832d056602cc73c858f06310016028802900260b7c13b813103ee001416582f900b6092400381a90452072c1898dab0b5205f406f86df0a8a0eb415986910b1e414c7bb80ff01fa029c22680d70cb6015c005405b80b6004a028c0290026001402d82ef05f20c0c16f80070352036c0eb866b04561b7c028819d02521ba40b28183089a07440a780b3084e41941a2405b8a66062a02ac1cd21c20eea01dc17d077500be0e68229009900a60038217002600a4017803585ce3abc186402f842e004c0178d531d5e1a440c886df04f100be10b849d002600a41288305061207a416a82f706a21b9c6ec83110a8a166c05286dd0dbe1b8403c812f0e161a4474a868905e20bcc8298757074203f4017813f0316030424980ac805f042409c8f25005d00a6009807302820bb4014819f006a0eec15c834705ee115423c85b3077100d600983c500e600d40be809d039900d6009819f049209dc09882f70d3a072c114869b0dba1b7c38d814705661a448298f77006a03f4053803b075202c41968dab06a2112c2ce859b0a921adc32d84b9001616f41a7810f01ed00ee009869b0dbe067c07c402982820b04009803b089a0f1424e85831f8e0a742f5817d005100ee160844d078a02843248f9703b200ec2f38055005300a418d4055834e004c1c981cb0a52149c1398081044e02ba009c1f5000e070c00982630ad609a4170857a802704ac04d825504d2001c0e182f705c20154137833700260e4422a83110dc2050433182570b3e1812009c26905c240a436e86cd0e3604442e08007038607d420082330a62004c03780f680ab09a402a8263000e070c19081f480ab015402e825700b60e4413483c50882027412e405d80aa017402d839100f209a434d86e10cc6017402d8391066e085c077825480bb09a413182f921961b743c380070192070a02dc269000e070c11482f504ee0b7402d830f0dba1b3438d818d000607d419b82550b82001c0e1811108aa100407b82330a62004a02dc269000e070c11482f505ba0c3c36e812b0f0e032a02ac0070385013618d8069075101260698174808f193c704403b8ae20182019c2e7061a167c0e9402d83be064200dc0471b1a00ec631801b00e201d200dc0330bf600ec63180471b1a049c0928d2d1aa2361400d8d89005a36542fe82971b261c040d082650d6235dc24182b704ee068c2b6402d8066011c6c6803b18c604946a88d85052217ec29882b48037011c6c6803b18c604946a881271a5a03c46c2801b1b2a10f41489068803700ec6318187008e363402481271a5a04946a88d8500fa006c65c802d006617ec2fe8d9306fe09946c38075056e0e940d180a91e42022a024c03b18c6016c02e8d511aee06846c240338076318c0198d51008e04946c640338076318c0238d8d024e34b46c280490076318c0198d8900aa361c0238d8d0832106c6ca850b0c2207fc6c987450de21d8c02685f50b121d4c1248106809300cc6c481a11aee141401d8c6300be011c6c680551b0e01ec0464033808e363401d8c6300aa361c0c3807d00ea049c6968d85003632e41d28032803703c402484b10036027c09d8f68806700ec63180471b1a01546c3808d00fa3a1c01d8c63008e363402a8d87011a00cc20c806480ab01ac1bf8d891b0a06846bb85050076318c02f807500aa0f1c06c8d9080ab0154048406b8076318c0238d8d00d633f46c4403b80da0e2c01d407b8132023c37e403b8076361a032c07b014500ee01d807500da038c0728cf119720e9403286851b11023e39180a280cb01941e480b5011d00ee20c803a80f71c84054404d808e363420d841d009a3652036c0471b1a01b46c4805900e901b603a80471b1a00e47c38d8680ab3c7c055404d85223542023c04d18c60e3403d8d89008e361c02a8074808f01d46c2804d18c61cec6bb8047071a01ec6c481c51e62025c284806d1b220884678875b041a06a2026c04d00e902d678f80b4809b01ec6c48063070e361c02680e91b1e13f40f140e980c601346c7857f1b220f1c0558f1f1ee101ee34280750e8235441c1807a81b3160c6cb407b98c601ec0908d87080a34b2058c069000e0734114869b0b5236ac36f85990d223ddc82980a501f6104c058832d03ba) (ReplayFast.packedGroup 6 0x1c0078055014a1514002800b001a09c46ff86b5074e31841df8168801f14bc004c00500260004003817f001600ac3278009002a14840ad821f1c86126c00785450b0e10c42be8e550a7e0b441458dd9074e00ba004c005000e0ad4630800880070014001801500260bb4000800702fe002c00b801906221b9c6ec83510dbe166405285450d22414c07d801b02d609041a6822b01ba104c024817521e21d5c0f08dd71fa2039a00dc00500060054000800702fe005c00c82b5017e004c176813106221b740a3801b1c3e00fa00dc01300060bb418886df0d22414c07d86111bb2029437385990016126c1f784130e9a10fc3528381067e07840734019800e03340d34017800a000c00a801305da0ad4000800702fe002c3c5878d0f261a4474a86cf0cd2414c7bb8dc51eca0c4407d80a50b3215141b4827307b6060430890270656126c221874d01ba104c0a482ef21e219ba00ac001000e05fc0058005055a43fc015801305da070429880150f161e4c3c390d10cd2044c18882c0802b001400982ed00160004015800702fe00442a285870abe00541888dd90dbe079486882b9059a058403f85bb077100560c082d10c710046009800f8002001c0bf8f6506a21dec0d3820f03010036002801305da0004003827b050a09cc12090290dba1e1c6aa81d68007000c003800518c20024009800b000206e40068583002a003c6f18e491aca391c0a28011069900560098001000a001c6ff8de11c7e0054720400f8016000c003800518c20024296800d0b0606e4009800100b201c401c800f18da322463a8c8b002b05141a68209002318d40d3803f0729003e0058003000e001463080090a5a00342c281b90a3a43f4007836101ca0f0a007cedd227e38aa006c1b90f410026009800b00020014003864f07a2379c023834d00aa128c3c580bf19fe0d6a001c0010a5e14c4290864f0006390c02c80711bc9000e000864f1c9500060058005000e127410d830b002604ac00780150006002482284790bea13342d3824307e2004429882751b0200040f081db1bc638040068d1304b2081c3a5803b019d0046005812b000a001c10d800f0006002423c849d061641142fa82430b4e3f641e880110a6a11547008e3d001a01540f781dd003200f4722804d074e334a008c005000e0cac1e081b508060a52004c005000604ac005800f00260bb415a800903c20ec4084801101063dfc04a8001025a1a1c74a80dd002e15142788fb90c61005e002800b0026003c09582b5002200240f083b10006020c0848095000204b434380dd0d223ddc34486e101ca06fc80b815702920c941664011801600240f083b10212001409582b50006003c00980e70a620044000808680230c2c24e8627208a11e42fa860b07e2434c02d4009800a04ac00582b50006003c00982ed0616001c24e81050f2e002402583b10a62411423c80e1000217d42d9860b06523d6c0ab82c105720f341dc400f800a002c0958011056a003c003800308d2005c0b28093020a1e5c02a9088802f04ac0028015000611a40058011001e112c00981e10762042435480fb1736001424e830b056a189c0b3803d0032039c7e9801680330bbc185800503da3f6c28f80210bea15c47e3401785de0b640188022802304ac0028010802b03441d88003002d003e0958005001e0046298800308d1003e225812b0016004c002800704360ad41e8800d0b32169c2d78e230b6606cc7e3400d8016004c13880fb020a1aa40f0902e801700342978013000a001c005800d0562003c10d8531000611a40008de31aca380471e82071db2344c71b858301c6018c655400f806a001400383cd05da002c29583110cce003a006c005000e004c008801500160034115803306d100360068286802b004c003812b02fe0054143852b04e50056003812b02fe0014008801305da04c400a81a706d20b9c0c08215046e0814140832b0032118c0cd4019800a004c003801102fe00541b482e70a06054c0d382ed0262085410183db055e341c0718612802b08ac0334011802a00441e78013000a001c1578dff003604ac0bf801d02020ed469a83db0032066200ec2e705e61eec18a401b800a0abc00980070016017c10d8dd507b605e41e683b5071100560028013000e0a1c13d828505f60ed41394011800e015400282af002a010c0089012802b00541434011800e01540028013003e00441e683b501e60a1a00ac00500260bb4098800704fa09ec14281cb0429003e007818a801b3abc108400580520012005c02d03d1001600686af01c6002c08e864f0026001c00a8005061a069c0ec8eaf1aaa0b9c3c5878703c23a540828f652096151408981b1058100160bf801305be00142bd855f0ede161a00ac00d0d5e0354003817f002606042958351059e151422681e101ae06c4063400d800e05fc005864f00260c0c0068181063e0b7c2958351062202e42a286df1bb208fc0528587098e03e40638509008100360098007001a19640c8830d05be13bc2b58004801b004c19581b5000a0b7c00e400b8e1a003400a801b000e002c0098131004a0d1c0b083bd07760b0c24a8005072615ac6aa878b0f1e1a4474a87570daa19941274025845205f40e6400b800e05fc00d8015001a1c3400983b5018e002c2d4401b800e006c00a8005001a)) (q (ReplayFast.packedGroup 1 0xda40c0827302f2118c19590270222119c36880890d15002e004801305da0004003817f0006002c0088dd906221b9c36f85990d22414c07d86230946) (ReplayFast.packedGroup 0 0xa001c000800308960024007800b034e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27199 : (runProg 6 (evenMask 217) (s27199,get4 s27199 0) p27199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h62 h64 h72 h76 h79 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R Z5446 u103 103),Z1148,Z1148⟩,⟨(R u106 Z2175 106),(R (R Z6504 u28 28) u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7636 u28 28) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z139,Z4503,Z139,Z139⟩,⟨(R Z1382 u28 28),(R Z5560 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2322 109),(R Z6830 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z471 12),(R Z4698 u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1590 93),(R Z5699 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z7092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3651⟩,⟨⟨Z954,(R (R (R Z5167 u78 78) u103 103) u112 112),Z954,Z954⟩,⟨Z1848,(R Z6000 u104 104),Z1848,Z1848⟩,⟨(R u120 Z2868 120),Z7494,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4351 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),(R Z5473 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2203,Z6584,Z2203,Z2203⟩,⟨Z3097,(R (R Z7672 u64 64) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4533 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5597,Z1410,Z1410⟩,⟨(R (R Z2456 u46 46) u64 64),Z6852,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3493⟩,⟨⟨(R u12 Z567 12),(R (R Z5094 u78 78) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5731 u96 96) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u116 Z2661 116) 120),Z7154,(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,Z3726⟩,⟨⟨Z988,Z5330,Z988,Z988⟩,⟨Z1934,Z6132,Z1934,Z1934⟩,⟨(R Z2970 u42 42),(R Z7517 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4403 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R Z5510 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,Z6696,Z2237,Z2237⟩,⟨Z3242,(R (R Z7710 u28 28) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z300,(R Z4569 u112 112),Z300,Z300⟩,⟨(R u29 Z1477 29),Z5624,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z6951 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨Z830,(R (R Z5116 u78 78) u96 96),Z830,Z830⟩,⟨(R u106 Z1755 106),Z5776,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2720 113),(R Z7243 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩,⟨⟨(R u116 Z1030 116),Z5381,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1974 u104 104),(R Z6360 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3009,(R Z7542 u104 104),Z3009,Z3009⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4449 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,(R Z5533 u96 96),Z1347,Z1347⟩,⟨(R u106 Z2270 106),Z6770,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,(R Z7740 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4612,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5662 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2530 49),(R Z7009 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨Z922,(R (R Z5142 u78 78) u96 96),Z922,Z922⟩,⟨Z1815,(R Z5825 u103 103),Z1815,Z1815⟩,⟨Z2801,(R (R Z7332 u28 28) u88 88),Z2801,Z2801⟩,Z3845⟩,⟨⟨Z1107,(R Z5420 u96 96),Z1107,Z1107⟩,⟨(R (R Z2053 u8 8) u56 56),Z6436,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3034,(R (R Z7580 u28 28) u104 104),Z3034,Z3034⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4321,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1155,Z5453,Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R Z6524 u28 28),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u116 Z3080 116),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4517 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1388,(R Z5572 u112 112),Z1388,Z1388⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6835 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3434,Z7846,Z3434,Z3434⟩⟩,⟨⟨Z512,(R Z4708 u112 112),Z512,Z512⟩,⟨(R u93 Z1594 93),(R Z5711 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7100,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3677⟩,⟨⟨Z962,(R Z5180 u78 78),Z962,Z962⟩,⟨Z1859,(R Z6028 u64 64),Z1859,Z1859⟩,⟨Z2893,(R Z7503 u88 88),Z2893,Z2893⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,Z5480,Z1203,Z1203⟩,⟨Z2213,(R Z6600 u64 64),Z2213,Z2213⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7687 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z256,(R Z4542 u96 96),Z256,Z256⟩,⟨Z1443,(R Z5602 u96 96),Z1443,Z1443⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6862 u64 64) u104 104),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5101 u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5744 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z7176 u88 88),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,Z3737⟩,⟨⟨Z995,Z5342,Z995,Z995⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R u106 Z2986 106),Z7524,(R u106 Z2986 106),(R u106 Z2986 106)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4418,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z5515,Z1307,Z1307⟩,⟨Z2241,(R Z6720 u28 28),Z2241,Z2241⟩,⟨Z3261,(R Z7716 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4586,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1486 93),(R Z5631 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R Z6960 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5122 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z5787,Z1770,Z1770⟩,⟨(R u62 Z2743 62),(R Z7257 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3784⟩,⟨⟨Z1042,Z5387,Z1042,Z1042⟩,⟨Z1984,Z6376,Z1984,Z1984⟩,⟨Z3016,Z7547,Z3016,Z3016⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R Z5539 u96 96),Z1353,Z1353⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6798 u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3339,(R Z7746 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z406,(R Z4628 u103 103),Z406,Z406⟩,⟨(R u29 Z1508 29),Z5669,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7029,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3620⟩,⟨⟨Z928,(R Z5148 u78 78),Z928,Z928⟩,⟨Z1820,(R Z5836 u103 103),Z1820,Z1820⟩,⟨Z2806,(R Z7346 u28 28),Z2806,Z2806⟩,Z3854⟩,⟨⟨Z1116,(R Z5426 u112 112),Z1116,Z1116⟩,⟨(R u45 Z2095 45),(R Z6456 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3042,Z7588,Z3042,Z3042⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1170,(R Z5458 u96 96),Z1170,Z1170⟩,⟨(R u106 Z2185 106),(R Z6540 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u116 Z3087 116),(R (R Z7652 u88 88) u104 104),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4521 u96 96) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1396,(R Z5580 u112 112),Z1396,Z1396⟩,⟨(R u45 Z2385 45),(R Z6840 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3452⟩,⟨⟨(R u12 Z522 12),(R (R Z5080 u78 78) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5717 u96 96) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7113 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3690⟩,⟨⟨Z971,(R Z5191 u78 78),Z971,Z971⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u49 Z2907 49),(R Z7508 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4378 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5487 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,(R (R Z6628 u64 64) u104 104),Z2222,Z2222⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7693 u28 28),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4551 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5608,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2495 49),Z6903,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5105 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,Z5755,Z1735,Z1735⟩,⟨(R u120 (R u116 Z2673 116) 120),Z7206,(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,Z3758⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R Z5358 u112 112),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨(R Z2994 u126 126),Z7532,(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4427 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1330 u28 28),(R Z5521 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2249 12),(R Z6752 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3317,(R (R Z7729 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4591 u103 103),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1492 93),(R Z5644 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z6977 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,(R Z5795 u103 103),Z1786,Z1786⟩,⟨(R Z2757 u56 56),(R Z7308 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3818⟩,⟨⟨(R u93 Z1076 93),(R Z5394 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1999,(R Z6400 u64 64),Z1999,Z1999⟩,⟨Z3020,(R Z7563 u64 64),Z3020,Z3020⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4472 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,Z5545,Z1357,Z1357⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6809,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3357,(R Z7769 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z434 65),(R Z4639 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5675 u112 112),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2554 113),(R Z7083 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩,⟨⟨Z932,(R Z5154 u78 78),Z932,Z932⟩,⟨Z1827,(R Z5867 u112 112),Z1827,Z1827⟩,⟨(R u120 Z2815 120),(R Z7382 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3860⟩,⟨⟨Z1139,(R Z5432 u96 96),Z1139,Z1139⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6476 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3047,(R Z7605 u104 104),Z3047,Z3047⟩,(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4340 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,(R Z5465 u103 103),Z1192,Z1192⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R u116 Z3093 116),(R (R Z7660 u88 88) u104 104),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z194,(R Z4529 u96 96),Z194,Z194⟩,⟨Z1406,Z5589,Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R Z6847 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3458⟩,⟨⟨(R u79 Z555 79),(R Z5089 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z5724 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2616 113),(R Z7129 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3704⟩,⟨⟨Z983,Z5318,Z983,Z983⟩,⟨(R u109 Z1917 109),(R Z6100 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,(R Z7512 u28 28),Z2946,Z2946⟩,Z3934⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1266 29),(R Z5500 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2231,Z6676,Z2231,Z2231⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7701 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4560 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1468 29),(R Z5617 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R Z6947 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5110 u78 78) u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1750,(R Z5762 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2682 49),(R Z7233 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩,⟨⟨Z1023,(R Z5374 u103 103),Z1023,Z1023⟩,⟨Z1969,Z6280,Z1969,Z1969⟩,⟨Z3005,Z7537,Z3005,Z3005⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,(R Z5527 u112 112),Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R Z6756 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,Z7734,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4601 u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5655 u96 96) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2522,Z6992,Z2522,Z2522⟩,Z3596⟩,⟨⟨Z907,(R Z5137 u78 78),Z907,Z907⟩,⟨Z1791,(R Z5808 u112 112),Z1791,Z1791⟩,⟨(R u120 Z2773 120),Z7313,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3825⟩,⟨⟨(R u93 Z1088 93),Z5407,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2032,Z6416,Z2032,Z2032⟩,⟨Z3029,(R Z7571 u88 88),Z3029,Z3029⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4494 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1374,Z5553,Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7789,Z3375,Z3375⟩⟩,⟨⟨(R Z455 u77 77),(R Z4675 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1557 29),(R Z5686 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,(R Z7087 u104 104),Z2575,Z2575⟩,Z3644⟩,⟨⟨Z941,(R (R Z5160 u78 78) u112 112),Z941,Z941⟩,⟨Z1836,(R Z5984 u88 88),Z1836,Z1836⟩,⟨(R u120 Z2822 120),(R Z7490 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3868⟩,⟨⟨(R Z1144 u88 88),Z5440,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z6489 u64 64) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3051,(R Z7631 u64 64),Z3051,Z3051⟩,(R Z4295 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4314,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1151,Z5448,Z1151,Z1151⟩,⟨(R u106 Z2176 106),(R Z6508 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R Z7638 u28 28) u88 88),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z141,Z4510,Z141,Z141⟩,⟨(R Z1383 u28 28),(R (R Z5561 u103 103) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6831 u28 28) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3390,(R Z7829 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u106 Z495 106),(R Z4699 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5701 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2590 49),Z7093,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3656⟩,⟨⟨Z957,(R (R Z5169 u78 78) u103 103),Z957,Z957⟩,⟨(R u116 Z1852 116),Z6004,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z7500 u64 64),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4352 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z5475,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2204,Z6588,Z2204,Z2204⟩,⟨(R u116 Z3098 116),(R Z7680 u88 88),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4534 u96 96) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1411,(R Z5598 u96 96),Z1411,Z1411⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6855 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3495⟩,⟨⟨(R u12 Z569 12),(R Z5096 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5738 u96 96) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2663 116),Z7156,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3729⟩,⟨⟨Z989,(R Z5332 u103 103),Z989,Z989⟩,⟨Z1936,Z6136,Z1936,Z1936⟩,⟨(R u106 Z2975 106),(R (R Z7521 u28 28) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4404 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5511,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R Z6700 u64 64),Z2238,Z2238⟩,⟨Z3243,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3243,Z3243⟩⟩,⟨⟨Z316,(R Z4572 u112 112),Z316,Z316⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5626 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2510 113),Z6952,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1756 106),Z5778,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2731,(R (R Z7247 u28 28) u64 64),Z2731,Z2731⟩,Z3771⟩,⟨⟨(R u116 Z1031 116),(R Z5382 u103 103),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨Z3011,(R Z7543 u104 104),Z3011,Z3011⟩,(R (R Z4158 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4450 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R (R Z5534 u96 96) u103 103),Z1348,Z1348⟩,⟨(R u106 Z2271 106),(R Z6794 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3333,(R Z7741 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4619,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5664 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z923,(R (R (R Z5143 u78 78) u96 96) u112 112),Z923,Z923⟩,⟨(R Z1817 u103 103),(R Z5827 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2802,(R (R Z7335 u88 88) u104 104),Z2802,Z2802⟩,Z3847⟩,⟨⟨Z1108,Z5422,Z1108,Z1108⟩,⟨(R (R Z2055 u8 8) u56 56),Z6444,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3035,(R Z7581 u28 28),Z3035,Z3035⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4325 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R Z5454 u96 96),Z1158,Z1158⟩,⟨(R u106 Z2182 106),(R Z6528 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3082,(R Z7643 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z164 u8 8),(R Z4518 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1391,Z5574,Z1391,Z1391⟩,⟨Z2382,(R Z6837 u28 28),Z2382,Z2382⟩,⟨Z3437,(R Z7848 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z516 12),(R Z5075 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5712 u96 96) u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7107 u28 28) u88 88),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3680⟩,⟨⟨Z967,(R Z5182 u78 78),Z967,Z967⟩,⟨(R u116 Z1860 116),Z6036,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u49 Z2895 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4369,Z35,Z35⟩,⟨Z1206,(R Z5482 u103 103),Z1206,Z1206⟩,⟨Z2214,(R Z6604 u104 104),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7688 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z264,(R Z4543 u96 96),Z264,Z264⟩,⟨Z1448,(R (R Z5603 u96 96) u112 112),Z1448,Z1448⟩,⟨(R u49 Z2490 49),(R Z6868 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5102 u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1712,(R (R Z5746 u96 96) u112 112),Z1712,Z1712⟩,⟨(R u116 Z2669 116),(R Z7177 u28 28),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3738⟩,⟨⟨Z1001,(R Z5347 u112 112),Z1001,Z1001⟩,⟨(R Z1945 u46 46),(R Z6188 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2987,Z7529,Z2987,Z2987⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R Z5516 u112 112),Z1316,Z1316⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨Z3263,(R (R Z7717 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z323 u8 8),Z4588,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1488 93),(R Z5638 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z5790 u103 103),Z1782,Z1782⟩,⟨(R u62 Z2751 62),(R Z7277 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3811⟩,⟨⟨(R u29 Z1044 29),Z5389,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1987,Z6384,Z1987,Z1987⟩,⟨Z3017,Z7550,Z3017,Z3017⟩,(R Z4167 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,(R Z5541 u96 96),Z1354,Z1354⟩,⟨(R u45 Z2302 45),(R Z6805 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,(R (R Z7747 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4629 u103 103) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5671,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7039,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3632⟩,⟨⟨Z929,(R (R Z5149 u78 78) u103 103),Z929,Z929⟩,⟨Z1822,(R Z5854 u112 112),Z1822,Z1822⟩,⟨Z2807,(R (R Z7352 u28 28) u64 64),Z2807,Z2807⟩,Z3855⟩,⟨⟨Z1119,Z5428,Z1119,Z1119⟩,⟨(R u45 Z2096 45),(R Z6460 u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3043,(R Z7589 u104 104),Z3043,Z3043⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,(R (R Z5459 u96 96) u112 112),Z1172,Z1172⟩,⟨(R u106 Z2186 106),Z6544,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3088,(R Z7653 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4522 u96 96) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1400,Z5585,Z1400,Z1400⟩,⟨(R u45 Z2393 45),Z6841,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3454⟩,⟨⟨(R Z538 u15 15),(R (R Z5083 u78 78) u112 112),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5719 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7121 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3691⟩,⟨⟨Z979,Z5313,Z979,Z979⟩,⟨(R u45 Z1873 45),Z6084,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),(R Z7509 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4380 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5494 u112 112),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,⟨Z3211,(R (R Z7696 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u72 Z276 72),(R Z4552 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1463 u76 76),(R Z5609 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2497 49),(R Z6905 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3512⟩,⟨⟨(R Z692 u16 16),(R Z5106 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1736 u42 42),(R Z5756 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2674 116),(R Z7207 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3759⟩,⟨⟨Z1017,(R (R Z5368 u96 96) u112 112),Z1017,Z1017⟩,⟨Z1957,(R Z6232 u64 64),Z1957,Z1957⟩,⟨Z2999,Z7534,Z2999,Z2999⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1333 u28 28),Z5523,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2251 12),(R Z6753 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,(R (R Z7731 u28 28) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u72 Z329 72),(R Z4592 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1493 93),(R Z5646 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R Z6985 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨Z883,(R (R Z5130 u78 78) u103 103),Z883,Z883⟩,⟨Z1787,(R Z5802 u112 112),Z1787,Z1787⟩,⟨(R u120 Z2763 120),Z7310,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3821⟩,⟨⟨(R u93 Z1077 93),(R Z5396 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2001,(R Z6404 u88 88),Z2001,Z2001⟩,⟨Z3023,(R Z7565 u64 64),Z3023,Z3023⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4475,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1358,(R Z5546 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z6817 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R Z7772 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z440 65),(R Z4640 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z5677,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z7084 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨Z933,(R Z5156 u78 78),Z933,Z933⟩,⟨Z1829,Z5956,Z1829,Z1829⟩,⟨(R u120 Z2817 120),Z7390,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3861⟩,⟨⟨Z1140,(R Z5435 u103 103),Z1140,Z1140⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6480 u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3048,Z7614,Z3048,Z3048⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨Z2197,(R Z6568 u64 64),Z2197,Z2197⟩,⟨Z3094,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z195 1),(R Z4530 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,Z5592,Z1407,Z1407⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6848 u104 104),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3488⟩,⟨⟨(R u79 Z556 79),(R Z5090 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5726 u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7136 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩,⟨⟨Z984,(R Z5319 u103 103),Z984,Z984⟩,⟨(R Z1920 u103 103),Z6116,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2947 62),(R Z7513 u28 28),(R u62 Z2947 62),(R u62 Z2947 62)⟩,Z3938⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4392 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1267 29),(R Z5502 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2233,Z6680,Z2233,Z2233⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7704 u28 28) u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4566,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1469 29),Z5619,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),(R Z6948 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5112 u78 78),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1751,(R (R Z5763 u103 103) u112 112),Z1751,Z1751⟩,⟨(R u113 Z2708 113),(R Z7235 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩,⟨⟨(R u116 Z1024 116),Z5376,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1971 u104 104),(R Z6292 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3006,(R Z7538 u64 64),Z3006,Z3006⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4438 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,Z5529,Z1344,Z1344⟩,⟨(R u12 Z2261 12),Z6766,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3323,Z7736,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z340 79),(R Z4602 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1501 29),(R Z5657 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z6993 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z908,(R (R Z5138 u78 78) u96 96),Z908,Z908⟩,⟨(R Z1812 u103 103),(R Z5810 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2776 120),(R Z7321 u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3830⟩,⟨⟨Z1091,(R Z5409 u112 112),Z1091,Z1091⟩,⟨Z2035,(R Z6420 u104 104),Z2035,Z2035⟩,⟨Z3031,(R (R Z7577 u64 64) u88 88),Z3031,Z3031⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4495 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,(R Z5554 u112 112),Z1375,Z1375⟩,⟨(R u109 Z2318 109),(R Z6822 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,(R (R Z7802 u64 64) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z459,(R Z4676 u112 112),Z459,Z459⟩,⟨(R u29 Z1564 29),(R Z5693 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z7088,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3645⟩,⟨⟨Z943,(R Z5162 u78 78),Z943,Z943⟩,⟨(R Z1839 u52 52),(R Z5988 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2831,Z7491,Z2831,Z2831⟩,Z3873⟩,⟨⟨(R Z1145 u88 88),Z5442,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z6492 u64 64) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3052,(R (R Z7633 u28 28) u88 88),Z3052,Z3052⟩,(R Z4296 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4318,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1152,(R Z5449 u112 112),Z1152,Z1152⟩,⟨(R u106 Z2177 106),(R Z6516 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R Z7639 u28 28) u88 88),(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z149 12),(R Z4514 u96 96),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1384 u28 28),(R Z5563 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6832 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R Z7832 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u106 Z505 106),(R Z4700 u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1592 93),(R Z5708 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R Z7094 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩,⟨⟨Z959,(R (R Z5171 u78 78) u103 103),Z959,Z959⟩,⟨(R u116 Z1854 116),Z6012,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2877 116) 120),(R (R Z7501 u28 28) u88 88),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),(R Z5476 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z6592,Z2209,Z2209⟩,⟨Z3101,(R (R Z7684 u64 64) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z247,(R (R Z4535 u96 96) u112 112),Z247,Z247⟩,⟨Z1412,(R Z5599 u96 96),Z1412,Z1412⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6856 u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3496⟩,⟨⟨(R u12 Z574 12),(R (R Z5097 u78 78) u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5740 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R Z7157 u64 64),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,Z3733⟩,⟨⟨Z990,Z5334,Z990,Z990⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨Z2976,Z7522,Z2976,Z2976⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4410,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z5512,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R Z6708 u64 64),Z2239,Z2239⟩,⟨Z3259,(R Z7713 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z319,Z4578,Z319,Z319⟩,⟨(R u93 Z1484 93),(R (R Z5627 u103 103) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6956,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5119 u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z5780 u112 112),Z1761,Z1761⟩,⟨Z2734,Z7248,Z2734,Z2734⟩,Z3773⟩,⟨⟨(R u116 Z1035 116),Z5384,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1976 u104 104),Z6368,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3012,(R Z7544 u104 104),Z3012,Z3012⟩,(R (R Z4159 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4451 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,(R Z5536 u96 96),Z1349,Z1349⟩,⟨Z2276,(R Z6795 u28 28),Z2276,Z2276⟩,⟨Z3335,(R Z7743 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4620,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1506 29),Z5666,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z7017,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z926,(R (R Z5145 u78 78) u96 96),Z926,Z926⟩,⟨Z1818,(R (R Z5829 u103 103) u112 112),Z1818,Z1818⟩,⟨Z2804,(R Z7336 u88 88),Z2804,Z2804⟩,Z3848⟩,⟨⟨Z1111,(R Z5423 u103 103),Z1111,Z1111⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6448 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3037,(R Z7583 u28 28),Z3037,Z3037⟩,(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4326 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5455 u96 96),Z1167,Z1167⟩,⟨(R u106 Z2183 106),(R (R Z6532 u28 28) u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u116 Z3083 116),(R (R Z7644 u88 88) u104 104),(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4519 u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1394,Z5576,Z1394,Z1394⟩,⟨(R u45 Z2383 45),(R (R Z6838 u28 28) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3439⟩,⟨⟨(R u12 Z520 12),(R (R Z5077 u78 78) u96 96),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5714 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7108 u88 88),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3684⟩,⟨⟨Z968,(R (R Z5184 u78 78) u112 112),Z968,Z968⟩,⟨(R u116 Z1864 116),(R Z6056 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u49 Z2901 49),(R Z7505 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1212,(R (R Z5483 u103 103) u112 112),Z1212,Z1212⟩,⟨Z2215,(R Z6612 u104 104),Z2215,Z2215⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7689 u28 28) u104 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z265,(R Z4549 u96 96),Z265,Z265⟩,⟨Z1454,(R Z5605 u96 96),Z1454,Z1454⟩,⟨(R u49 Z2491 49),Z6876,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5103 u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1733 u42 42),(R Z5751 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z7203 u88 88),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,Z3741⟩,⟨⟨(R Z1010 u28 28),Z5351,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1946 u46 46),(R Z6192 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u106 Z2988 106),(R Z7530 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4425 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5518,Z1327,Z1327⟩,⟨Z2247,(R Z6723 u104 104),Z2247,Z2247⟩,⟨(R u120 Z3295 120),(R Z7723 u28 28),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R Z4589 u103 103),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R u93 Z1489 93),Z5640,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R Z6973 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1783,(R (R Z5791 u103 103) u112 112),Z1783,Z1783⟩,⟨(R u62 Z2752 62),Z7285,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3813⟩,⟨⟨Z1065,(R Z5391 u103 103),Z1065,Z1065⟩,⟨Z1996,Z6388,Z1996,Z1996⟩,⟨Z3018,(R Z7551 u64 64),Z3018,Z3018⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨(R u45 Z2303 45),(R Z6807 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4631 u103 103) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5672 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7054,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3633⟩,⟨⟨Z930,(R Z5151 u78 78),Z930,Z930⟩,⟨Z1823,(R Z5856 u112 112),Z1823,Z1823⟩,⟨(R Z2809 u56 56),(R Z7354 u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3856⟩,⟨⟨Z1127,Z5430,Z1127,Z1127⟩,⟨(R Z2107 u42 42),(R (R Z6464 u88 88) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3044,(R Z7596 u64 64),Z3044,Z3044⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,(R Z5461 u96 96),Z1187,Z1187⟩,⟨(R u106 Z2187 106),Z6552,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u116 Z3089 116),(R Z7655 u88 88),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4523 u96 96) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1401,(R Z5587 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2394 45),Z6843,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3455⟩,⟨⟨(R u79 Z550 79),(R Z5087 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5720 u96 96) u112 112),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7127 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3697⟩,⟨⟨Z980,Z5314,Z980,Z980⟩,⟨(R u109 Z1905 109),Z6088,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R Z7510 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3919⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4382,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,Z5496,Z1254,Z1254⟩,⟨Z2224,Z6640,Z2224,Z2224⟩,⟨Z3228,(R (R Z7697 u28 28) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u72 Z277 72),Z4556,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5612 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u49 Z2498 49),Z6918,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3514⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5107 u78 78) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1737 u42 42),Z5758,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u116 Z2678 116),(R (R Z7227 u28 28) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3760⟩,⟨⟨Z1018,(R Z5372 u96 96),Z1018,Z1018⟩,⟨Z1967,(R Z6248 u88 88),Z1967,Z1967⟩,⟨Z3000,Z7535,Z3000,Z3000⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨Z87,Z4432,Z87,Z87⟩,⟨Z1335,(R Z5524 u103 103),Z1335,Z1335⟩,⟨(R u12 Z2252 12),Z6754,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3319,(R (R Z7732 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4597,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u93 Z1495 93),Z5651,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z6988 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨Z894,(R (R Z5133 u78 78) u112 112),Z894,Z894⟩,⟨Z1788,Z5804,Z1788,Z1788⟩,⟨(R u120 Z2764 120),Z7311,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3823⟩,⟨⟨(R u93 Z1082 93),(R Z5403 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2003,(R Z6408 u28 28),Z2003,Z2003⟩,⟨Z3026,(R (R Z7567 u28 28) u88 88),Z3026,Z3026⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4482 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1359,Z5548,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R Z6818 u28 28) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R (R Z7775 u64 64) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z446 65),(R Z4647 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),Z5679,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7085,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨Z934,(R (R Z5157 u78 78) u103 103),Z934,Z934⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R u120 Z2818 120),(R Z7397 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3864⟩,⟨⟨(R Z1142 u88 88),Z5437,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6484 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3049,(R Z7617 u64 64),Z3049,Z3049⟩,(R Z4293 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4349 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R Z5468 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R Z6572 u104 104),Z2198,Z2198⟩,⟨(R u116 Z3095 116),(R Z7668 u88 88),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4531 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1408,(R Z5593 u112 112),Z1408,Z1408⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6849,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3489⟩,⟨⟨(R u79 Z557 79),(R (R Z5091 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 (R u116 Z2659 116) 120),(R Z7145 u104 104),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,Z3718⟩,⟨⟨Z985,Z5321,Z985,Z985⟩,⟨Z1924,(R Z6124 u88 88),Z1924,Z1924⟩,⟨(R u62 Z2957 62),(R (R Z7514 u28 28) u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4398,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1278,Z5507,Z1278,Z1278⟩,⟨Z2235,Z6684,Z2235,Z2235⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7705 u28 28) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z292,Z4567,Z292,Z292⟩,⟨(R u29 Z1473 29),(R Z5620 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6949,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3533⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z5114 u78 78),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u106 Z1752 106),(R Z5767 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2713 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩,⟨⟨(R u116 Z1025 116),(R Z5377 u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1972 u104 104),Z6352,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3007,(R Z7539 u104 104),Z3007,Z3007⟩,(R Z4151 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4440 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨(R u12 Z2262 12),(R Z6767 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3325,Z7737,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z343 79),(R Z4603 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1502 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z7000 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨Z920,(R (R Z5139 u78 78) u96 96),Z920,Z920⟩,⟨(R Z1813 u103 103),Z5815,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2785 u126 126),Z7323,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3842⟩,⟨⟨Z1095,(R Z5411 u112 112),Z1095,Z1095⟩,⟨Z2041,Z6424,Z2041,Z2041⟩,⟨Z3032,(R Z7578 u28 28),Z3032,Z3032⟩,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4496 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,Z5556,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R Z7810 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z460 12),Z4683,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1566 29),Z5695,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),Z7090,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3647⟩,⟨⟨Z946,(R Z5164 u78 78),Z946,Z946⟩,⟨(R Z1844 u52 52),Z5992,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2839 u103 103),Z7492,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3874⟩,⟨⟨Z1146,(R Z5443 u96 96),Z1146,Z1146⟩,⟨(R u106 Z2171 106),(R Z6496 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3055,(R (R Z7634 u28 28) u88 88),Z3055,Z3055⟩,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1154,Z5451,Z1154,Z1154⟩,⟨(R u106 Z2178 106),(R Z6520 u28 28),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3079,(R (R Z7641 u28 28) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z155 12),(R Z4515 u96 96),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1385 u28 28),(R Z5565 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6834 u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3433,Z7844,Z3433,Z3433⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4707 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5709 u96 96) u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2600 u52 52),(R Z7096 u28 28),(R Z2600 u52 52),(R Z2600 u52 52)⟩,Z3675⟩,⟨⟨Z960,(R (R Z5178 u78 78) u112 112),Z960,Z960⟩,⟨(R u116 Z1858 116),Z6016,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7502 u88 88),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,Z5478,Z1202,Z1202⟩,⟨Z2211,Z6596,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7686 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z255,(R (R Z4536 u96 96) u112 112),Z255,Z255⟩,⟨Z1441,(R (R Z5600 u96 96) u103 103),Z1441,Z1441⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6859 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R u12 Z580 12),(R Z5099 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5742 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u116 Z2666 116) 120),Z7165,(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,Z3735⟩,⟨⟨Z992,(R Z5335 u112 112),Z992,Z992⟩,⟨Z1940,(R Z6168 u64 64),Z1940,Z1940⟩,⟨(R u106 Z2982 106),(R Z7523 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R Z5513 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z6712 u64 64),Z2240,Z2240⟩,⟨Z3260,(R Z7714 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4580,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1485 93),(R Z5629 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6957,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5782 u112 112),Z1765,Z1765⟩,⟨(R u62 Z2742 62),(R Z7249 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3774⟩,⟨⟨(R Z1036 u88 88),(R Z5385 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1983,(R Z6372 u104 104),Z1983,Z1983⟩,⟨Z3015,(R (R Z7545 u64 64) u104 104),Z3015,Z3015⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4452 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1350,(R (R Z5537 u96 96) u112 112),Z1350,Z1350⟩,⟨(R u106 Z2282 106),Z6797,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R Z7744 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4627 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5667 u112 112),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7021 u64 64),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3619⟩,⟨⟨Z927,(R (R Z5147 u78 78) u96 96),Z927,Z927⟩,⟨Z1819,(R (R Z5831 u103 103) u112 112),Z1819,Z1819⟩,⟨Z2805,(R (R Z7342 u64 64) u88 88),Z2805,Z2805⟩,Z3850⟩,⟨⟨Z1114,Z5425,Z1114,Z1114⟩,⟨Z2083,(R (R Z6452 u28 28) u88 88),Z2083,Z2083⟩,⟨Z3038,(R (R Z7587 u28 28) u64 64),Z3038,Z3038⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4328 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,(R (R Z5456 u96 96) u103 103),Z1169,Z1169⟩,⟨(R u106 Z2184 106),Z6536,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u116 Z3086 116),(R (R Z7651 u64 64) u88 88),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4520 u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1395,(R Z5578 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2384 45),Z6839,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3451⟩,⟨⟨(R u12 Z521 12),(R Z5078 u78 78),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5716 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7111 u88 88),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3689⟩,⟨⟨Z970,(R (R Z5186 u78 78) u112 112),Z970,Z970⟩,⟨(R Z1866 u104 104),(R Z6060 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2902 49),(R Z7507 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4377 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1223 u56 56),(R Z5485 u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2219,(R Z6616 u104 104),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7690 u28 28),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z267,(R Z4550 u96 96),Z267,Z267⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5607 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2493 49),Z6887,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3505⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5104 u78 78) u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1734 u42 42),(R Z5753 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z7204 u28 28),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,Z3756⟩,⟨⟨(R (R Z1011 u28 28) u52 52),Z5357,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1948 u46 46),Z6200,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u106 Z2992 106),(R Z7531 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4426 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1328 u28 28),Z5520,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2248,(R Z6740 u104 104),Z2248,Z2248⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7725 u28 28),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z4590 u103 103),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1490 93),Z5642,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R Z6975 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5127 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1785,(R Z5793 u103 103),Z1785,Z1785⟩,⟨(R u62 Z2754 62),Z7307,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3816⟩,⟨⟨(R u93 Z1070 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1998,Z6396,Z1998,Z1998⟩,⟨Z3019,Z7559,Z3019,Z3019⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4470 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R Z5543 u103 103),Z1356,Z1356⟩,⟨(R u45 Z2305 45),Z6808,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3353,Z7761,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4632 u103 103) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1531 93),Z5674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨Z931,(R (R Z5152 u78 78) u112 112),Z931,Z931⟩,⟨Z1825,Z5861,Z1825,Z1825⟩,⟨(R Z2810 u56 56),(R Z7369 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3859⟩,⟨⟨Z1128,Z5431,Z1128,Z1128⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6468 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3046,(R Z7597 u104 104),Z3046,Z3046⟩,(R Z4282 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4338 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,(R Z5463 u96 96),Z1190,Z1190⟩,⟨(R u106 Z2188 106),Z6556,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u116 Z3092 116),(R (R Z7659 u64 64) u88 88),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4524 u96 96) u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1404,Z5588,Z1404,Z1404⟩,⟨(R u45 Z2396 45),Z6844,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3456⟩,⟨⟨(R u79 Z551 79),(R Z5088 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5722 u96 96),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),Z7128,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3703⟩,⟨⟨Z981,Z5317,Z981,Z981⟩,⟨(R u109 Z1906 109),Z6096,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R (R Z7511 u64 64) u88 88),Z2942,Z2942⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,(R Z6652 u64 64),Z2225,Z2225⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7698 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4558 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5614,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u49 Z2502 49),Z6946,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3524⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5109 u78 78),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u106 Z1749 106),Z5760,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,(R Z7231 u88 88),Z2681,Z2681⟩,Z3761⟩,⟨⟨(R u116 Z1019 116),Z5373,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1968,(R Z6252 u28 28),Z1968,Z1968⟩,⟨Z3004,Z7536,Z3004,Z3004⟩,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨Z88,Z4434,Z88,Z88⟩,⟨Z1336,Z5526,Z1336,Z1336⟩,⟨Z2259,Z6755,Z2259,Z2259⟩,⟨Z3320,(R Z7733 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u72 Z332 72),Z4600,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1497 93),(R Z5654 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨Z906,(R Z5135 u78 78),Z906,Z906⟩,⟨Z1789,Z5806,Z1789,Z1789⟩,⟨(R u120 Z2772 120),(R Z7312 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3824⟩,⟨⟨(R u93 Z1083 93),Z5405,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2031,Z6412,Z2031,Z2031⟩,⟨Z3028,(R (R Z7570 u88 88) u104 104),Z3028,Z3028⟩,(R Z4179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4483 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z5551 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6820 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R Z7781 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z447 65),(R Z4648 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),(R (R Z5682 u103 103) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩,⟨⟨Z936,(R Z5159 u78 78),Z936,Z936⟩,⟨Z1833,Z5980,Z1833,Z1833⟩,⟨(R u120 Z2820 120),(R Z7489 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3866⟩,⟨⟨(R Z1143 u88 88),(R Z5438 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6488 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3050,Z7625,Z3050,Z3050⟩,(R Z4294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z5472,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z6576,Z2199,Z2199⟩,⟨(R u116 Z3096 116),(R Z7669 u88 88),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4532 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,Z5595,Z1409,Z1409⟩,⟨Z2440,Z6851,Z2440,Z2440⟩,Z3491⟩,⟨⟨(R Z562 u76 76),(R Z5092 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5729 u96 96) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R Z7150 u104 104),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,Z3719⟩,⟨⟨Z986,(R Z5322 u112 112),Z986,Z986⟩,⟨Z1928,(R Z6128 u28 28),Z1928,Z1928⟩,⟨(R u62 Z2959 62),(R Z7515 u28 28),(R u62 Z2959 62),(R u62 Z2959 62)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4402 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5509,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,(R Z6688 u64 64),Z2236,Z2236⟩,⟨(R Z3237 u61 61),(R (R Z7708 u28 28) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z298 u78 78),Z4568,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1475 29),Z5622,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),Z6950,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5115 u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u106 Z1753 106),(R Z5774 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2719 113),(R Z7241 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩,⟨⟨Z1029,Z5379,Z1029,Z1029⟩,⟨(R Z1973 u104 104),(R Z6356 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3008,(R Z7541 u104 104),Z3008,Z3008⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1346,(R Z5532 u96 96),Z1346,Z1346⟩,⟨(R Z2263 u42 42),(R Z6768 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩,⟨⟨(R u72 Z380 72),(R Z4604 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1503 29),(R Z5660 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),(R Z7001 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨Z921,(R (R (R Z5140 u78 78) u96 96) u103 103),Z921,Z921⟩,⟨(R Z1814 u103 103),(R (R Z5823 u103 103) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2787,(R Z7324 u104 104),Z2787,Z2787⟩,Z3843⟩,⟨⟨Z1105,Z5419,Z1105,Z1105⟩,⟨(R Z2052 u8 8),Z6432,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3033,(R Z7579 u28 28),Z3033,Z3033⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4502,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1381 u28 28),Z5558,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2320 109),(R Z6829 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R (R Z7811 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z470 12),Z4690,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1568 29),Z5697,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z7091,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3649⟩,⟨⟨Z953,(R (R Z5166 u78 78) u103 103),Z953,Z953⟩,⟨(R u116 Z1847 116),Z5996,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z7493 u104 104),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,Z3875⟩,⟨⟨(R Z1147 u88 88),Z5445,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2174 106),(R Z6500 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z7635 u28 28) u88 88) u104 104),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,Z4310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27199 ok27199)
