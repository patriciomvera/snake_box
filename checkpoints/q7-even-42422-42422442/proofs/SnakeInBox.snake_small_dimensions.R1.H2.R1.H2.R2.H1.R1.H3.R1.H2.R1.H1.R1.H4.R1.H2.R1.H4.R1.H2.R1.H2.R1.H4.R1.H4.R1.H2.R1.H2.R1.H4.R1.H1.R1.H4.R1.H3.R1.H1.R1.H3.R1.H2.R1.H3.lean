import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 1044942872669356080) (lf 57349)) (node (lf 1062952877763674252) (lf 7379472340983537303592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 184723389907016) (lf 1130531058946473992) (lf 184723389907016) (lf 184723389907016)) (node (lf 69826438324271) (lf 17180983304) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 4899282953) (lf 3539327) (lf 1153040265150922822) (lf 4899282953)) (node (lf 11437512784544503480342) (lf 9371765739143089799212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288983) (lf 1107970730417373204) (lf 6510288983) (lf 6510288983)) (node (lf 69826975260727) (lf 8560262104693537964044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832446984211) (lf 1008901980485607470) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114341567) (lf 9371954891426951331886) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 129752774836272) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445872513900345000124) (lf 8560172037099036901396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 963880277192015907) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 9150503900445091135552) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 138005084799056) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 140748494602276) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1108019656671526960) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 7379517376979811090472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14161584277) (lf 85221546786828) (lf 14161584277) (lf 14161584277)) (node (lf 16040960233) (lf 8781623031379431981064) (lf 16040960233) (lf 16040960233))) (node (node (lf 5167489035) (lf 963862690173468712) (lf 5167489035) (lf 5167489035)) (node (lf 417835) (lf 9298077842039919706156) (lf 417835) (lf 417835)) (node (lf 16711885001) (lf 137999715532836) (lf 16711885001) (lf 16711885001)) (node (lf 135805995245751) (lf 8560027918612425900046) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153937533648904) (lf 963869282075697204) (lf 153937533648904) (lf 153937533648904)) (node (lf 581699) (lf 7896107282434980642868) (lf 581699) (lf 581699)) (node (lf 843843) (lf 16846258284) (lf 843843) (lf 843843)) (node (lf 141304359002337) (lf 1153011674626949142) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 22542605918217) (lf 1008918477656555596) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9150548940839411433544) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1130538761970434152) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 8707755005684329529380) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 16375513168) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 9150503887250951602216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 1107970729880502284) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 864785697394393132) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 7896017207143898185774) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 140748495478820) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583272) (lf 891790796914212878) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1335331) (lf 963870386754863158) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 9371954894725486215220) (lf 13490495621) (lf 13490495621)) (node (lf 8929278100447367282850) (lf 1062957274601717828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 127553416003606) (lf 17248821441) (lf 17248821441))) (node (node (lf 1044928033423917192) (lf 1117010366271782998) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710733) (lf 9372062994310682837068) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 81372987424776) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 127554489745446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 972885277557784644) (lf 4764917767)) (node (lf 134702322573461) (lf 7527055302971760164908) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1130531059349127182) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 1135001675037114412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 9371810776238875213870) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1071947981182058534) (lf 2072797) (lf 2072797)) (node (lf 1153058410315186392) (lf 8560027921910960783380) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125905692598437) (lf 963875884313002048) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 9371864823832450269238) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 1153049058022850582) (lf 3383707) (lf 3383707))) (node (node (lf 33538393350181) (lf 1144037461594194016) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1130493675550572552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 91268592222216) (lf 15906726093) (lf 15906726093)) (node (lf 3195205) (lf 140748629082150) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1044943972181000240) (lf 1106053)) (node (lf 61026184060971) (lf 9371720700947792756776) (lf 61026184060971) (lf 61026184060971)) (node (lf 7718232147) (lf 1130537656016338952) (lf 7718232147) (lf 7718232147)) (node (lf 1958123) (lf 8560172030501967134728) (lf 1958123) (lf 1958123))) (node (node (lf 11342520453) (lf 774711505823563816) (lf 1062968266563715152) (lf 11342520453)) (node (lf 135802505322663) (lf 9150449846254446313516) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 10403102742) (lf 66526963769417) (lf 66526963769417)) (node (lf 113038991888536552793096246) (lf 6051207674188580175886) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100065692762246) (lf 1144009973803499566) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 138005219033136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1062930883168305172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 1117002669690388552) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 17181925456) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 118758262374436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 118760409858116) (lf 2483101701)) (node (lf 26941189365801) (lf 9371765736944066543656) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564237461) (lf 882790748511567884) (lf 14564237461) (lf 14564237461)) (node (lf 140753462198504) (lf 639588118269378572) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11610988683) (lf 1008913530189774888) (lf 11610988683) (lf 11610988683)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 1130511269615927332) (lf 1007709) (lf 1007709)) (node (lf 135805189939383) (lf 747675608838094862) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156134677839884) (lf 1008913530995081268) (lf 156134677839884) (lf 156134677839884)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 16846323828) (lf 1990885) (lf 1990885)) (node (lf 141304358969537) (lf 8781397859094644441110) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 57727112241161) (lf 1117004868713644108) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 9298167929425630068808) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196222757233557544) (lf 1130537662727225452) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391789) (lf 9076770951952484466724) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 129757942218856) (lf 13221666949)) (node (lf 12282388627) (lf 9150548923247225389096) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 747682759824424974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867123) (lf 747674507178983436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 9371756733043346669614) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 1044913185855504398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 1116992774085738550) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 7896071254737473241142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1098986071620747332) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 882787995705966614) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 9371954913417183887446) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 8559955857719852957704) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 17181229094) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 140750642348100) (lf 11208302727)) (node (lf 1098981675319574692) (lf 9297942734051098345516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976533143) (lf 140747891392526) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8560172032700990390284) (lf 16712114357) (lf 16712114357))) (node (node (lf 434197) (lf 810743593928343587) (lf 434197) (lf 434197)) (node (lf 4362592311) (lf 9150485876150976970798) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 140754334040102) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 9932505108) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 1008913531800387648) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1107994370387132486) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 747687701318516772) (lf 3326217) (lf 3326217))) (node (node (lf 59926403915789) (lf 1135043453861691459) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 137997836484616) (lf 16040681615) (lf 16040681615)) (node (lf 16980484325) (lf 1153012773199069192) (lf 16980484325) (lf 16980484325)) (node (lf 3162439) (lf 13153894448) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 127550328799280) (lf 1138823)) (node (lf 61026049810447) (lf 7379481348182792060968) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 698136016963354636) (lf 1990867) (lf 1990867)) (node (lf 16040911023) (lf 7969885227341442498568) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 810740302842593320) (lf 140753326932048) (lf 1006739467)) (node (lf 1107989974220161174) (lf 7896107278036934131756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 85222218137622) (lf 15101272279) (lf 15101272279)) (node (lf 140204444672231) (lf 7231799294908138962958) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959222406) (lf 864790088998453300) (lf 117659959222406) (lf 117659959222406)) (node (lf 1441187619047702576) (lf 7379562419573154644020) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821471) (lf 13288824902) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 1153049057888632852) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875364007) (lf 1135017065582231619) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9298276011418640646208) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1130534362850115672) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 135250937036836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 13288210502) (lf 4630618117)) (node (lf 11215908654132681343016) (lf 9298023796645367906344) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443285653) (lf 972862741059141644) (lf 16443285653) (lf 16443285653)) (node (lf 17181819112) (lf 7969660049559096819724) (lf 17181819112) (lf 17181819112))) (node (node (lf 13758734477) (lf 1135014319756378152) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 9371954890327439704108) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 9150697582724241866934) (lf 140747018207246) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1279072875734794252) (lf 1144013272338382900) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 11953940561512800755778) (lf 9298077846437966217268) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 891820488761327684) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 82468741185558) (lf 17249050873) (lf 17249050873))) (node (node (lf 57727649128457) (lf 1135019264605519939) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296258696) (lf 9372081006510169096264) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915945) (lf 7231754255613330292744) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 1153055656032239652) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 135256305746036) (lf 1006706695)) (node (lf 64324987412517) (lf 9298167911833444024360) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 882790748645785614) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329300533) (lf 882782497342357516) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1155209) (lf 963864889196724268) (lf 1155209) (lf 1155209)) (node (lf 499765) (lf 8264961095818015064110) (lf 499765) (lf 499765)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 141303956283625) (lf 1153049057485979662) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 1144014369366499382) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 8265042165009354391606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 140750642700356) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8560181045397803286550) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 1117015860944044067) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 9298276029010826690656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 8707745999584586399782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 1153049061109858372) (lf 13355835527)) (node (lf 1098981675319459988) (lf 7527082324569524437036) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8191327264458147414166) (lf 137998641790996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 7969885229540465754124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 9298077843139431333934) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 138001863180336) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 1098959680723877908) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 9372080996614564446262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 138003205521488) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 90673421238057828838834188) (lf 1144050657881211000) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528134) (lf 1130511267736879112) (lf 130856783528134) (lf 130856783528134)) (node (lf 16980484269) (lf 1098953083654111240) (lf 16980484269) (lf 16980484269)) (node (lf 3342663) (lf 15570108464) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1062968266563715120) (lf 1335435)) (node (lf 131403384971407) (lf 9297942731852075089960) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564352197) (lf 738675560435449868) (lf 14564352197) (lf 14564352197)) (node (lf 17114718443) (lf 1044909887320621064) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624270987) (lf 900812295390167080) (lf 1153056760912593012) (lf 13624270987)) (node (lf 516157) (lf 9371846803936382615596) (lf 516157) (lf 516157)) (node (lf 136904298930391) (lf 140747891458070) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775440055) (lf 738668407435853838) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5972860937) (lf 918833285130903604) (lf 5972860937) (lf 5972860937)) (node (lf 17248559293) (lf 9150449850652492824628) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942040) (lf 16846094424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099197104318) (lf 7231862349700968775702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 8265060189303468556360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 8560172045895129923620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 14496235600) (lf 9463472261)) (node (lf 1466419) (lf 9150485872852442087464) (lf 1466419) (lf 1466419)) (node (lf 1098997070428668052) (lf 1130533258238197772) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896979) (lf 6125057699778824273932) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239495) (lf 878297596391964716) (lf 3154239495) (lf 3154239495)) (node (lf 1466523) (lf 6715425586424339398702) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 882783597659455502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 157236471513102) (lf 900827140072210486) (lf 157236471513102) (lf 157236471513102)) (node (lf 11953940561512599404548) (lf 9298122882434240004148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 972885282054144068) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 140747555078166) (lf 17249050817) (lf 17249050817))) (node (node (lf 128104447385737) (lf 1144026468625399884) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9150593979034708475980) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 7969633025762309292040) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 1098969576328527910) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 11363716799950764785684) (lf 9372080988917983051816) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122610110881943) (lf 85221681266702) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641320629) (lf 140746883989516) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 1008913530458210348) (lf 5570207763) (lf 5570207763)) (node (lf 1024061) (lf 7379562416274619760686) (lf 1024061) (lf 1024061)) (node (lf 1843421) (lf 1044926383417786406) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812360920) (lf 7969669061156398088212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 7896125297933001785398) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 972886381565771846) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 1062931982679932950) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 1135030259721961507) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 698134917183275016) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 90169080578056) (lf 59930162339885) (lf 59930162339885)) (node (lf 3506497) (lf 972868784883367974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 1062958370958999622) (lf 7305658333200028598407)) (node (lf 65424633159703) (lf 9371756731943835041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 891797948303196180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 972854491232206860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 450583) (lf 918829992434565166) (lf 450583) (lf 450583)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 16844980272) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 118757188632596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 1144019866924638272) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9150485886046581620800) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 138004547862608) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 891802890870849572) (lf 3408153) (lf 3408153))) (node (node (lf 130303739076749) (lf 6420241649148895789096) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 137997836746760) (lf 130856783495310) (lf 130856783495310)) (node (lf 130307497500845) (lf 9127460872) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211601) (lf 16509747248) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 1062957271447273520) (lf 90117)) (node (lf 8707709974640019669132) (lf 7527046293573482151976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184724396580940) (lf 1062934733338279944) (lf 184724396580940) (lf 184724396580940)) (node (lf 69826438291503) (lf 7305793433487435923464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9740205152082650513412) (lf 100066497421366) (lf 1153049061244076102) (lf 9740205152082650513412)) (node (lf 93696104730988573316399126) (lf 7379562415175108132908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882121) (lf 140747891441684) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975162455) (lf 8707836057283482812428) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 9298276001523035996206) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 138004547862576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 8560181044298291658772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 963880277192015939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 135250333057104) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 107763145932836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490145) (lf 140753863868464) (lf 1089541)) (node (lf 1071961176664260750) (lf 7896026211044618059816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482329) (lf 137998104920076) (lf 16443482329) (lf 16443482329)) (node (lf 17248936173) (lf 1153049057083326472) (lf 17248936173) (lf 17248936173))) (node (node (lf 5167489029) (lf 963877533915988008) (lf 5167489029) (lf 5167489029)) (node (lf 11585104751533025017898) (lf 9371864818334892130348) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1117015867454570696) (lf 11007123492) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323415) (lf 8707601871202370748430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153937533632520) (lf 1008905279020367907) (lf 153937533632520) (lf 153937533632520)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 843811) (lf 15973179502) (lf 843811) (lf 843811)) (node (lf 141304359002305) (lf 747680004737122326) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241189) (lf 1008918473160097859) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 9298122893429356281928) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 140754334580840) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309863) (lf 1153030367264423972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 16509747280) (lf 11074117765)) (node (lf 12282405043) (lf 9298077839840896450600) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130538755796418572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171591) (lf 864785690951942188) (lf 1171591) (lf 1171591)) (node (lf 9224227824150015983770) (lf 8264952088618760306734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667)) (node (lf 1693419988264484952) (lf 8560181040999756775438) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 15369609413) (lf 9372062981116543303732) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171569856) (lf 135249997512726) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 127554691580040) (lf 1117010363385823299) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162629) (lf 9372081008709192351820) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 7305577260705321746440) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 129753513033766) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 1044942872669454404) (lf 4765048839)) (node (lf 134702859460757) (lf 7895990184446622285868) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1071941932995690510) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 7305793435686459179020) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 1135001672419401772) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 7527172397661583638574) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410180968664) (lf 91269397528596) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 99517145063557) (lf 963875879145463872) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036103) (lf 8265105215404137693238) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 1153052356557783062) (lf 3178761) (lf 3178761))) (node (node (lf 26941055082509) (lf 1144037459110920259) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 747682759421771784) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726061) (lf 7231871349203642138632) (lf 15906726061) (lf 15906726061)) (node (lf 3227973) (lf 8781623047872106397734) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1062958370958917680) (lf 1204357)) (node (lf 26941189316623) (lf 6641611585233067819048) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 1130538755527983112) (lf 5839151123) (lf 5839151123)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004101) (lf 878296496611885096) (lf 1071975465952673872) (lf 13490004101)) (node (lf 135801968320663) (lf 9298023798844391161900) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 10067337238) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672243) (lf 6124994650483552600078) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117657878806662) (lf 1144021519413788718) (lf 117657878806662) (lf 117657878806662)) (node (lf 1441187619047702576) (lf 7896026217641687826484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457315920) (lf 17181925424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 140747421122580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 1117002666804314179) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333810761) (lf 9371909865326282195008) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 127554355527716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 127556503011396) (lf 4630585349)) (node (lf 35737416622125) (lf 7379562412976084877352) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449493) (lf 1130511268005314572) (lf 16443449493) (lf 16443449493)) (node (lf 140753462198504) (lf 1152999579327774732) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13758472331) (lf 1116985077504344104) (lf 13758472331) (lf 13758472331)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 12765696389844770111562) (lf 891802896575283236) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968363734) (lf 1153012773601722382) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 156136825323532) (lf 1116991674574110772) (lf 156136825323532) (lf 156136825323532)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 16846340214) (lf 1876163) (lf 1876163)) (node (lf 17249067233) (lf 1153012774138593302) (lf 17249067233) (lf 17249067233))) (node (node (lf 26940786647049) (lf 1117004865827602499) (lf 26940786647049) (lf 26940786647049)) (node (lf 972888033719779464) (lf 9371954905720602493000) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016103) (lf 1108016360619688046) (lf 16712016103) (lf 16712016103)) (node (lf 3457325) (lf 8781695104366632828964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 17181769832) (lf 13221798021)) (node (lf 16308953267) (lf 9298122875837170237480) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 1130494775464869902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 91268860657676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722761) (lf 918828892922937388) (lf 9597722761) (lf 9597722761)) (node (lf 532541) (lf 7379517380278345973806) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 1062927584633421838) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 1135007172595253302) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1107993270875504708) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8560172038198548529174) (lf 3219847) (lf 3219847))) (node (node (lf 90068884478223274941366282) (lf 1144031964036055126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 9298276023513268551766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 6124994647185017716744) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 7305793449980110340134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8560262135479863541828) (lf 13355786375)) (node (lf 1098981675319574676) (lf 9371729710346070769708) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804653068439) (lf 140754333843470) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 810743601377476654) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 9298059828740921819182) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1269808) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 882786895388868628) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 1116998268757737507) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 140750777180230) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149))) (node (node (lf 90671650296583557193433100) (lf 1135043458626453624) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966907023) (lf 10402988040) (lf 14966907023) (lf 14966907023)) (node (lf 15906676941) (lf 9127198728) (lf 15906676941) (lf 15906676941)) (node (lf 3211591) (lf 13288128560) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 129749620490288) (lf 1204359)) (node (lf 61026049777679) (lf 7527055300772736909352) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 1130481581190922252) (lf 1728659) (lf 1728659)) (node (lf 2089199) (lf 8560181037701221892104) (lf 2089199) (lf 2089199))) (node (node (lf 9597722763) (lf 819747502097350696) (lf 140753461166160) (lf 9597722763)) (node (lf 1107986125593821334) (lf 8265042159511796252716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384969) (lf 1130531059885998102) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672215) (lf 675618014800035854) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1543675913) (lf 900818892459933748) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028272) (lf 7527136372163099492404) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 16845946950) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106334) (lf 6125057705276382412822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6715398561535624495238) (lf 1135017070347386952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135164195684672269221896) (lf 9372062987713613070400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1130538760896692312) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 17181212708) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 118760544075846) (lf 4630683653)) (node (lf 1369121227842879528) (lf 7527172394363048755240) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269854691524) (lf 1044920335097200652) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17181802728) (lf 6051207673089068548108) (lf 17181802728) (lf 17181802728))) (node (node (lf 918828891447050372) (lf 1144006675268616232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 9298276000423524368428) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 9372063017957162926262) (lf 107761669537806) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 157234323701774) (lf 1144013269854871604) (lf 157234323701774) (lf 157234323701774)) (node (lf 11953832472922519257092) (lf 9371864822732938641460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 1130512371275055172) (lf 1892547) (lf 1892547)) (node (lf 141304224751841) (lf 972859988790083606) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 9150548943038434689100) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016101) (lf 630578719991365640) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 11140464678) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 17181868148) (lf 1543577607)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 1130511268139532302) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724918087124272316468) (lf 891789696731316236) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9530605704) (lf 963864884029186092) (lf 9530605704) (lf 9530605704)) (node (lf 8389107765) (lf 9150404811357684154414) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 91269867634726) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283609) (lf 675621311187435540) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1351717) (lf 900825483422728227) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 140754334285892) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1153030366324899862) (lf 3326211) (lf 3326211))) (node (node (lf 11745452171) (lf 1117015863829921888) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 675614716265152520) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 9076680881059448520742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 1153051260133146692) (lf 11208417415)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 10403086356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8560181039900245147660) (lf 2023543) (lf 2023543))) (node (node (lf 188435) (lf 864786790463569966) (lf 188435) (lf 188435)) (node (lf 516151) (lf 9371864819434403758126) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 108862053597232) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 107762072190996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526037914533249156) (lf 1135012667535679552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 7527172407557188288576) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 127553751547984) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 9002758795676143108132) (lf 3244303) (lf 3244303))) (node (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 122059348295822) (lf 891797947497889800) (lf 122059348295822) (lf 122059348295822)) (node (lf 15906480301) (lf 140746615554056) (lf 15906480301) (lf 15906480301)) (node (lf 3408201) (lf 15838576688) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 1071975465952673840) (lf 1597579)) (node (lf 131403384938639) (lf 9371729708147047514152) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449555) (lf 1130493675819008012) (lf 16443449555) (lf 16443449555)) (node (lf 17114718439) (lf 140746615816200) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 900827139132686376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 136903762043081) (lf 140754333909014) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775308983) (lf 90169483231246) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 153933104447496) (lf 918841538447507508) (lf 153933104447496) (lf 153933104447496)) (node (lf 140750441922748) (lf 9298023803242437673012) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 15570526312) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 7305649325995941199894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707295297670) (lf 963882481382768716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 9150503904843137646664) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 1071984265065775208) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 9076680879959936892964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 15570108496) (lf 10000343173)) (node (lf 3691421747) (lf 9298059825442386935848) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269451923604) (lf 1071941932861472780) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896947) (lf 738667307924226060) (lf 7986896947) (lf 7986896947))) (node (node (lf 1215997189164187654) (lf 810742494416699427) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056371) (lf 7084360467899201519662) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1098968479434702884) (lf 2056415) (lf 2056415)) (node (lf 66528440393817) (lf 8560172033800502018062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1288081174635397134) (lf 918834384642424867) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 13758963909) (lf 9371909858729212428340) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 1130522266879852612) (lf 1925283) (lf 1925283)) (node (lf 141304224555201) (lf 108861718052886) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 92919873962120) (lf 1008923970718318659) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925323) (lf 9298167931624653324364) (lf 1925323) (lf 1925323)) (node (lf 16712016073) (lf 1152999579059339272) (lf 16712016073) (lf 16712016073)) (node (lf 3326259) (lf 140748628820006) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617368583) (lf 3277175) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 11363716799950764670996) (lf 6641611587432091074604) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415303) (lf 137998239399950) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 107761535320076) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1116987273641295907) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 1153058410315284712) (lf 738671705970737172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414891845003001860) (lf 918839882200670272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 8265060179407863906358) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1130522267014070342) (lf 15638241477) (lf 15638241477)) (node (lf 3457285) (lf 140747555340310) (lf 3457285) (lf 3457285))) (node (node (lf 26941055131685) (lf 1135030262339436640) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 7969732104954111623176) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 1044926379995037734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3408255) (lf 140750776565830) (lf 1122313)) (node (lf 11437260579116744491030) (lf 7527091331768779194412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 85222083919892) (lf 1777753) (lf 1777753)) (node (lf 69827109511223) (lf 1044912086343876620) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 712727) (lf 918841538044854318) (lf 712727) (lf 712727)) (node (lf 1040447) (lf 9371909855430677545006) (lf 1040447) (lf 1040447)) (node (lf 17114587351) (lf 138003205521456) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719085) (lf 17181081620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 56627600613383) (lf 1144021520621748288) (lf 56627600613383) (lf 56627600613383)) (node (lf 48933166964745) (lf 9298059838636526469184) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 130852286480464) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 972867685371478052) (lf 3424537) (lf 3424537))) (node (node (lf 846771849111306380) (lf 6641602578033813061672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978770662473870) (lf 972862740790706184) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127393965) (lf 118756383326216) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244369) (lf 2097200) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3342675) (lf 140750642249776) (lf 90119)) (node (lf 1062952877763625100) (lf 7895981175048344272936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184724396580936) (lf 1130533257969762312) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648378493627318318) (lf 882780299124572168) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11342520455) (lf 109964249595939) (lf 1153051260267364422) (lf 11342520455)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 140747421474836) (lf 5973401673) (lf 5973401673)) (node (lf 69826975162423) (lf 1153049057351761932) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145171) (lf 1116988376039227438) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 9372062977818008420398) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 138004682096688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1153030366190682132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 963880284506996808) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 9371864829330008408128) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 138005219033168) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 108862657576996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3514795) (lf 108864805060676) (lf 872488965)) (node (lf 1071961176664227982) (lf 8264961092519480180776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832836757) (lf 10403020812) (lf 14832836757) (lf 14832836757)) (node (lf 17248936169) (lf 1153052355618258952) (lf 17248936169) (lf 17248936169))) (node (node (lf 5167751181) (lf 1008898686447255592) (lf 5167751181) (lf 5167751181)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 16845668388) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 8781388847497343172622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 9150485879449511854132) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067257) (lf 91269531746326) (lf 17249067257) (lf 17249067257))) (node (node (lf 26940786663433) (lf 1008918479804039244) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9371909869724328706120) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1071986464089030764) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 8560262117887677497380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 2097232) (lf 13221601413)) (node (lf 12148170899) (lf 9371864816135868874792) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 698140415144149006) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 8560027917512914272268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1433743) (lf 878307491996762156) (lf 1433743) (lf 1433743)) (node (lf 1548349) (lf 9150395804158429397038) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395)) (node (lf 1693419988130267224) (lf 1153030365788028942) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 319523) (lf 1008906378532118582) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 9372080995515052818484) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 1071964473856475204) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 17181098006) (lf 3162371) (lf 3162371))) (node (node (lf 127554691563656) (lf 1117010368419266646) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535388872717) (lf 9150593984532266614870) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 666607517010395144) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 134151559610406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 1062957271447371844) (lf 9597689991)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1130534357884059662) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114405) (lf 882782498147827724) (lf 16712114405) (lf 16712114405))) (node (node (lf 172051) (lf 1144008874291871788) (lf 172051) (lf 172051)) (node (lf 16980091053) (lf 7896107279136445759534) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1098969578946330662) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 7231871355800711905300) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 1008911880586788928) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777927) (lf 9150548930943806783542) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 1153055655092715542) (lf 3211529) (lf 3211529))) (node (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040681671) (lf 1130494775062216712) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639725) (lf 7969741112153366380552) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 9076897053841562697766) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 140750776483888) (lf 1335429)) (node (lf 61026184060967) (lf 6715398561528040243240) (lf 61026184060967) (lf 61026184060967)) (node (lf 12470512451469747699730) (lf 140747891343368) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17114718439) (lf 1153029265873731592) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490266249) (lf 783718705078321192) (lf 140751984590928) (lf 13490266249)) (node (lf 855784546461073558) (lf 9371810775139363586092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 16845553686) (lf 8120967257) (lf 8120967257)) (node (lf 136905775538391) (lf 675618012652552206) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117659959222418) (lf 819754099167117364) (lf 117659959222418) (lf 117659959222418)) (node (lf 1441187619047702576) (lf 8264961099116549947444) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401323098192) (lf 13154607172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544365527102) (lf 8560262109091584475156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 1117002671837872200) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 9150593972437638709312) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 129753378816036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 129755526299716) (lf 1409392645)) (node (lf 35737416622121) (lf 7527136365566029725736) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482309) (lf 891797947766325260) (lf 16443482309) (lf 16443482309)) (node (lf 15973843176) (lf 81373255860236) (lf 15973843176) (lf 15973843176))) (node (node (lf 11610988677) (lf 1116999921246863400) (lf 11610988677) (lf 11610988677)) (node (lf 2056381) (lf 9150593961442522431532) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363702) (lf 9529851918) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 156136825651220) (lf 1135006073083625524) (lf 156136825651220) (lf 156136825651220)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 2097307) (lf 1876131) (lf 1876131)) (node (lf 17249067201) (lf 10066722838) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727649128485) (lf 1117004870861127756) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044945627757707400) (lf 9298276015816687157320) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 1130538762373087342) (lf 15638257865) (lf 15638257865)) (node (lf 3506477) (lf 9076843009546522525732) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 134156257230956) (lf 7231862348606289805445)) (node (lf 8929043885775664726162) (lf 9371909852132142661672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 137998239137806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 747674509326467084) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171597) (lf 918841537910636588) (lf 1171597) (lf 1171597)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 141303956299993) (lf 1071934784022380558) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1368227) (lf 1135007169977540662) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858498) (lf 9371810780636921724982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 8707745990788493377558) (lf 3227907) (lf 3227907))) (node (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 9372062999808240975958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 675614714117668872) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 882796791798988838) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 8707836088069808390212) (lf 10134610055)) (node (lf 1098977826827436180) (lf 6715425585324827770924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 738675560972320788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1153029266142167052) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925125) (lf 819750793317302307) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 9371846805035894243374) (lf 532543) (lf 532543)) (node (lf 8523604055) (lf 2056240) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 891794094777827348) (lf 2056435) (lf 2056435))) (node (node (lf 6641602578041397330052) (lf 1116998271643877440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 9298167919530025418806) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))) (node (node (lf 90673421238059478307651620) (lf 1144050655733727352) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040648847) (lf 16845438984) (lf 16040648847) (lf 16040648847)) (node (lf 15906676909) (lf 74772159791112) (lf 15906676909) (lf 15906676909)) (node (lf 3227975) (lf 655408) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 130849266335792) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 8264925063722461151272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1153030365385375752) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 864783498371137576) (lf 8707908156658962727000) (lf 11476770955)) (node (lf 1107989974220062870) (lf 9150485875051465343020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 1071941933532561430) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672183) (lf 8781325797102559870990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972877333) (lf 900827139937992756) (lf 5972877333) (lf 5972877333)) (node (lf 175926223011888) (lf 7896071253637961613364) (lf 175926223011888) (lf 175926223011888)) (node (lf 17248821469) (lf 1269840) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106302) (lf 738672805482364950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322024707362447522) (lf 1144024267454660680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125765) (lf 9372081002112122585152) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 140751984877656) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 7305793448880598712356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 127556637229126) (lf 4630814725)) (node (lf 1369129474381430824) (lf 7896107275837910876200) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 990910679371776148) (lf 1130531059214909452) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 9372062976718496792620) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 9530114062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 157236471185422) (lf 864791194952532022) (lf 157236471185422) (lf 157236471185422)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 107762542051396) (lf 1892515) (lf 1892515)) (node (lf 141304224751809) (lf 1071939182068629526) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128104447402149) (lf 1144026466477916236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9298122895628379537484) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 7969624018563054534664) (lf 15638241481) (lf 15638241481)) (node (lf 3244337) (lf 91264834207782) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 891820483728162884) (lf 2617319431)) (node (lf 11363464594523139899412) (lf 9298275998224501112872) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881991) (lf 891797947900542990) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104933028083) (lf 76971183046668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 1008900885470511148) (lf 1204243) (lf 1204243)) (node (lf 499757) (lf 9297978763947629002798) (lf 499757) (lf 499757)) (node (lf 761933) (lf 137999850012710) (lf 761933) (lf 761933)) (node (lf 136905641238745) (lf 82473304375316) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29140078370853) (lf 900825489529700416) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 9298059833138968330294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 108862053679174) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 972859988790345750) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 1117015860944044099) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 9372081019704308629600) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 8559964864919107715080) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 1153029267886997542) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 972886377069412422) (lf 13355901063)) (node (lf 65424633258023) (lf 8264952087519248678956) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 16845537300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511283) (lf 8707754992490189996044) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5838659603) (lf 900815593925050414) (lf 5838659603) (lf 5838659603)) (node (lf 8523341879) (lf 8265105211006091182126) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 138001997414448) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 108861583835156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 7896107289032050409536) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 138004279394384) (lf 7047274535) (lf 7047274535)) (node (lf 3293455) (lf 11006246948) (lf 3293455) (lf 3293455))) (node (node (lf 130303739125901) (lf 1144052852273938499) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855441318030) (lf 1130512367248523272) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127590605) (lf 107761266884616) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457357) (lf 15972810800) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 140753326932016) (lf 1335443)) (node (lf 855780147877691534) (lf 7379508369780556333096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352149) (lf 747682759690207244) (lf 14564352149) (lf 14564352149)) (node (lf 140203773452463) (lf 8560262102494514708488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 918826693899681832) (lf 1155085) (lf 1155085)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 15101272265) (lf 747687708499165220) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421719) (lf 7231862345302922264590) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 153937533648916) (lf 963869282075574307) (lf 153937533648916) (lf 153937533648916)) (node (lf 1597507) (lf 9371810779537410097204) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 16846225512) (lf 876645) (lf 876645)) (node (lf 141304359002361) (lf 8560027923010472411158) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1384489) (lf 963882476215304259) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 9298077857433082495048) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 1130534363923857512) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 7969885242734605287460) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 15838576720) (lf 11074084997)) (node (lf 3557187603) (lf 9371846801737359360040) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269854576788) (lf 1130534357749841932) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577896691) (lf 90169349013516) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 7379508373079091216430) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 66528440295513) (lf 8707745986390446866446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1843393) (lf 918834390481076278) (lf 1843393) (lf 1843393)) (node (lf 125907840344261) (lf 9150593965840568942644) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 10066984982) (lf 17249018081) (lf 17249018081))) (node (node (lf 127554691580068) (lf 1008923977362178134) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663115) (lf 9371954907919625748556) (lf 1663115) (lf 1663115)) (node (lf 16712016041) (lf 6124985639985762959368) (lf 16712016041) (lf 16712016041)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3375481) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 99517816152213) (lf 6715398563727063498796) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 972862741193359374) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 108861046964236) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 1116987276527599660) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 9150449847353957941294) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284696) (lf 90169885884436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88255274414894044026257412) (lf 918841539252813888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 9150503894947532996662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 8560262110191096102934) (lf 3514795) (lf 3514795))) (node (node (lf 24741897609229) (lf 1135030259721961539) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 698136016694919176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3547567) (lf 1062940778772955174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751537159) (lf 3441023) (lf 8560262136579375169606) (lf 2751537159)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 1071941933398343700) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440148023) (lf 1062926485121794060) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838921751) (lf 963865983540813870) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 9150593962542034059310) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 127553751547952) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88858040197222780681601030) (lf 918844280247222339) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 138004682096720) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 1044925280483147812) (lf 3490073) (lf 3490073))) (node (node (lf 1062952877763674276) (lf 6715389554328785485864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1130522262853320712) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 127552476479496) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342673) (lf 891820483057057840) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 108857020432432) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9150359772062875484200) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060552) (lf 1071941932593037320) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718443) (lf 7969876220142187741192) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490004103) (lf 136350381572163) (lf 1044953867785797712) (lf 13490004103)) (node (lf 135801968418983) (lf 7896071249239915102252) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 747682760361295894) (lf 8120901719) (lf 8120901719)) (node (lf 69826975031351) (lf 81373390077966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 138005084799024) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 972858889278717972) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1008916280780783688) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 9150548936441364922432) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 17181139024) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 11006509092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 13153992772) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 9150404808059149271080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 16845471756) (lf 16443449541) (lf 16443449541)) (node (lf 17248919785) (lf 6051171644292049518604) (lf 17248919785) (lf 17248919785))) (node (node (lf 9887797121270128132100) (lf 1008898681950724136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548467) (lf 9150548925446248644652) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 882795697320525860) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 9076536752677232869390) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 9298059832039456702516) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 16375832692) (lf 1892581) (lf 1892581)) (node (lf 141304358969569) (lf 7231871356900223533078) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 57727649128487) (lf 1117004865827602467) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 9150593976835685220424) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757367775272) (lf 1130534364192292972) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3244331) (lf 8707836070477622345764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 127557845188696) (lf 11074183301)) (node (lf 16308936883) (lf 8265105207707556298792) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1153011673955860492) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131)) (node (lf 141303956300021) (lf 972855590743834638) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 7379562420672666271798) (lf 15369543813) (lf 15369543813)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298167937122211463254) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 7969660047360073564168) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 135251071254566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1071964470836330564) (lf 10134560903)) (node (lf 846776247694688404) (lf 9150368781461153497132) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068487) (lf 1107970730014720014) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 7969876222341210996748) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 172037) (lf 1144008871808360492) (lf 172037) (lf 172037)) (node (lf 1564735) (lf 8265042160611307880494) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 1153012774004375572) (lf 1040507) (lf 1040507))) (node (node (lf 125905424130181) (lf 1008911876090257472) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 9298122883533751631926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 1153056754604359702) (lf 3293449) (lf 3293449))) (node (node (lf 59926672416781) (lf 1135043456478969976) (lf 59926672416781) (lf 59926672416781)) (node (lf 13624729743) (lf 85221278351368) (lf 13624729743) (lf 13624729743)) (node (lf 130307900154029) (lf 9002758780282980319240) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342661) (lf 1153055656166457382) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 118753162035248) (lf 1597573)) (node (lf 61026184060943) (lf 7084333443002902364200) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761491) (lf 140754333794312) (lf 1761491) (lf 1761491)) (node (lf 1958119) (lf 891787498379329544) (lf 1958119) (lf 1958119))) (node (node (lf 900812293645844612) (lf 878297596123529256) (lf 140753058463824) (lf 900812293645844612)) (node (lf 1107989974220161190) (lf 7527172396562072010796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 882790749182656534) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538359) (lf 82472901722126) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028284) (lf 9371765743541136310324) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321433) (lf 16845930564) (lf 15101321433) (lf 15101321433)) (node (lf 115457101795695841518534718) (lf 8707836061681529323540) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059360903) (lf 1135017068199903304) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9298167925027583557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1071975468972752984) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 17181474884) (lf 2483134469)) (node (lf 35737416605737) (lf 7896071247040891846696) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832672917) (lf 85221547048972) (lf 14832672917) (lf 14832672917)) (node (lf 17181819116) (lf 666609716033650700) (lf 17181819116) (lf 17181819116))) (node (node (lf 13758472325) (lf 1134999476013858856) (lf 13758472325) (lf 13758472325)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 972867689868099620) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968232630) (lf 78070694674446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 156136825651212) (lf 1135006070465912884) (lf 156136825651212) (lf 156136825651212)) (node (lf 1613893) (lf 9150503893848021368884) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 2097403) (lf 1925351) (lf 1925351)) (node (lf 141304358772929) (lf 882787994900496406) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57727112224777) (lf 1135019267223158860) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 9372062992111659581512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 630578717843881992) (lf 15638257833) (lf 15638257833)) (node (lf 3506479) (lf 9076897052742051069988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3482023) (lf 135255768875116) (lf 1105927)) (node (lf 1482805) (lf 9150593959243499175976) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 16845488142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 9395634188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171593) (lf 963864884028997667) (lf 1171593) (lf 1171593)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 891803996086911014) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 140747018469390) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 7896107283534492270646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 140750642962500) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1153029266813255702) (lf 3260675) (lf 3260675))) (node (node (lf 11611234443) (lf 1144031966183538774) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9372081014206750490710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 82472499068936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 8560172046994641551398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 1153040265016705092) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 747682760227078164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 891789697402585100) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966046916740) (lf 819750800632234030) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 9150503890549486485550) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 107762541953072) (lf 778327) (lf 778327)) (node (lf 2056427) (lf 972858889278455828) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113757855906) (lf 1116998268757762112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 9371954895824997842998) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 118757658394704) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 90673421238059478307651596) (lf 1144050653250650179) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845455) (lf 882790748243132424) (lf 16040845455) (lf 16040845455)) (node (lf 16980484301) (lf 972852292208689160) (lf 16980484301) (lf 16980484301)) (node (lf 3293511) (lf 14496235568) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 17180524592) (lf 1597575)) (node (lf 131403384971431) (lf 9150368779262130241576) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 698140415009931276) (lf 14430134419) (lf 14430134419)) (node (lf 1958063) (lf 972852292208951304) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 864783491928686632) (lf 9076897093423981297774) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 9298059827641410191404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1130538756467507222) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440087) (lf 6125057700878335901710) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5972877321) (lf 918833290969448500) (lf 5972877321) (lf 5972877321)) (node (lf 17248559295) (lf 8265006135112823734324) (lf 17248559295) (lf 17248559295)) (node (lf 17248821465) (lf 2056272) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099733975230) (lf 90170020102166) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486285992611741450374) (lf 1144024264971190339) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 7896125307828606435400) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1062977065811017832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 7969876235535350530084) (lf 3195173) (lf 3195173)))) (node (node (node (lf 78582687194285503361908741) (lf 3228009) (lf 17181491270) (lf 78582687194285503361908741)) (node (lf 1369129474381414440) (lf 8265042157312772997160) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269854691476) (lf 1062934733606715404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852679251) (lf 1153003977374351372) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 783720904101576748) (lf 3154239499) (lf 3154239499)) (node (lf 1466539) (lf 9372080991117006307372) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 7305793436785970806798) (lf 2039929) (lf 2039929))) (node (node (lf 157236471513110) (lf 900819991971561526) (lf 157236471513110) (lf 157236471513110)) (node (lf 11953940559313576148996) (lf 9150548929844295155764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 138001863278660) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 1098960780235505686) (lf 17249050849) (lf 17249050849))) (node (node (lf 128104447402121) (lf 1144026463994478659) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679563) (lf 9371909871923351961676) (lf 1679563) (lf 1679563)) (node (lf 15638241449) (lf 1152998479547695112) (lf 15638241449) (lf 15638241449)) (node (lf 3277107) (lf 972868784883105830) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3211639) (lf 7969885260326791331908) (lf 4764803079)) (node (lf 11363716799950764785700) (lf 9372062974519473537064) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804653084887) (lf 1130512367651176462) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114419) (lf 972854491231944716) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 1008900880973979692) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 972868789379727398) (lf 1024093) (lf 1024093)) (node (lf 141303956185305) (lf 675621313334919188) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29140078338053) (lf 900825483422752832) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430052551) (lf 9371846809433940754486) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 138001997496390) (lf 15906709733) (lf 15906709733)) (node (lf 3416479) (lf 1044917583902015510) (lf 3416479) (lf 3416479))) (node (node (lf 8633859947400709554314) (lf 1117015865977405536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 9372081032898448162936) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429645) (lf 1153003977105915912) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440961) (lf 8560181054193896308774) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 1044943972181082182) (lf 13356032135)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 882790749048438804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511271) (lf 1153030365653811212) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 188423) (lf 900827139535339566) (lf 188423) (lf 188423)) (node (lf 516143) (lf 9150548926545760272430) (lf 516143) (lf 516143)) (node (lf 17114603743) (lf 10402529328) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 9932767252) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 129752774836304) (lf 7986864231) (lf 7986864231)) (node (lf 3375385) (lf 882795691481890852) (lf 3375385) (lf 3375385))) (node (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 85221278613512) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178833) (lf 16375513136) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 140753461166128) (lf 1597587)) (node (lf 1071961176664260774) (lf 8264952085320225423400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400389) (lf 1130494775330652172) (lf 16443400389) (lf 16443400389)) (node (lf 17114718383) (lf 8707836055084459556872) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020005387) (lf 918841537642201128) (lf 3020005387) (lf 3020005387)) (node (lf 1007679) (lf 9150503889449974857772) (lf 1007679) (lf 1007679)) (node (lf 16711950553) (lf 90170355744804) (lf 16711950553) (lf 16711950553)) (node (lf 140204310421687) (lf 7305649321597894688782) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056275651919880) (lf 963869287243235380) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 565315) (lf 7527172400960118521908) (lf 565315) (lf 565315)) (node (lf 876647) (lf 15838961772) (lf 876647) (lf 876647)) (node (lf 17249067261) (lf 8781388851895389683734) (lf 17249067261) (lf 17249067261))) (node (node (lf 26940786663461) (lf 963882483530252364) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 9371864833728054919240) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004680) (lf 1130537662458789992) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 8560181053094384680996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 15972810832) (lf 13221568645)) (node (lf 7717953587) (lf 7896125290236420390952) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 1098963530625744908) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171595) (lf 819749701120606252) (lf 1171595) (lf 1171595)) (node (lf 2056363) (lf 7527082325669036064814) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1107975678689460260) (lf 1728715) (lf 1728715)) (node (lf 66528306077785) (lf 1153029266276384782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1835200) (lf 918834384642531382) (lf 1835200) (lf 1835200)) (node (lf 15369576645) (lf 9298167918430513791028) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 118757322850326) (lf 17249018049) (lf 17249018049))) (node (node (lf 1044928033423917192) (lf 1117010363385823267) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 666607514862911496) (lf 15638012073) (lf 15638012073)) (node (lf 3391797) (lf 11140726822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 1153030369411907652) (lf 2617434119)) (node (lf 134702322573477) (lf 7379481350381815316524) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 1044920335231418382) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 9395896332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1130533259983028262) (lf 1810637) (lf 1810637)) (node (lf 1121531563521933528) (lf 7305649324896429572116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517413531813) (lf 963875879145439267) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 9298077847537477845046) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1153040261929697302) (lf 3547567) (lf 3547567))) (node (node (lf 59926403964941) (lf 1135030264486920288) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 738675560167014408) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484331) (lf 9002749773083725561864) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 1071947978161913894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899020807) (lf 3506559) (lf 8707836089169320017990) (lf 4899020807)) (node (lf 11437512780695877238806) (lf 9297978762848117375020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 1130537656821645332) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975260759) (lf 140746884251660) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175955) (lf 1008901984982138926) (lf 3691175955) (lf 3691175955)) (node (lf 12953575599) (lf 9298167915131978907694) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 138004279394352) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 882786896194338836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 7896125303430559924288) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 134150821412944) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 1098968476816900132) (lf 3375389) (lf 3375389))) (node (node (lf 1062944631225090188) (lf 7084324435803647606824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791060552) (lf 1044920334828765192) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 107757508788272) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p33081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c40a51bf8aea46fa900c54923ff15bc2d151fd88ba04328fdc33b016547e621483ac90771da441d85a288cf20ec3b4446188ce11828d0c0752341107620e84c8a3ef0fac2644847865201d4236836690571814292884710d220aa8fac4df086d44a62749128907b21a441e43f9876e13221fac3f509720fe23b7c8670edd212642c8848a3e7079c2a783c923b147c63cf8232a2af05148ab51ef8076023a426c6050f4a1f4442647c790f21f1c15143e389be0f8a2dcc5b90a8146fe0a281a5237d47b627a8518a3d718f435551e98a360d42879c14d21e510f68d180ba887310e4257843ca3cb02448f251e785ba07ea8f2d1e12379478e1a891e18176477e3b987eca39312fc25c846e8fc31f8443480632391455e0bf82350f3f455c3cf51dd8a521aaa8e5c3a52395475e193804523ad476e1db83f6a3b3170c2ee51a18b0e0ca41cd91a0a3af0f641a443d787ae0f4c264446188c213228eac4f90991474e28784a2a3a30c7c19b51cf8af20d42144c68b0a810a1e1438289058506660a68198a39b161c1cb91cb8ab617028e4c7eb22d9471e2c09158a38b00ac19b51c38f021e328e0c1d5058545868b087e0830305142c08180a37f082c0bf51bd864215f42208352a377103c23c51b9a1ea1faa8d5c869235511663f487de88a7116422984c8a36f16948dad14d106546ce106817ea3630c7c2a9833688ef1da43e887f106a10d3e190834e88eb11d425b8476a35f103c23951ad8c7a15942a051ab8fc20cda8cdc27923351d9e40e8766a353019c04742958b2201ac1b3429385260abc14a51a78ab21b542e0519b828a466a8d2c03d00d6023a8d1c7a10ee721643b951a188ba0d9a8cfc00b001204228cec0090215466e2ba805f030109c60b180ed04db09c4153826ca3331b9c27482fb0e16465e8538136a32b13e41ab846ea1e701dc87950ff89fa184c3894111860e43fa086c11100260432891c6952245464e0a5804302d944d617684eb226946461db83f2a31f036c07747ab909e1eaa8c6c5730b49462e2b48174a313108426451878c7a19c28c2c63d0aca19c28c1c3030519460606d810aa083410481d483b8fa220ea3f4c8670fd20d420acc143005e07a40ac5041a0721afc82046b38b8a17f2357c6af0a621aca8bfc14d0337164c0cd517d85fe440a8bdc8810f9f0a8c3ee87cea2f321f43e2c8630f8945de2c587110d5945d635686ab051611c28b9c4110c89214e4348852a2e3053c0e78020a2b3015c8ac516f802a15028b6c58106a30c841a8516b8642018c1a94855909621528b4c2430585459e0a6858f0a8145963ed876290db0ddc436516389ea0fca3cbc0830f2e458643487648f6b21643da515f8b4605fc8aec7db1065455e43387b090db21b48ab8082a2b745343fb515986420d4404187e922af219c3b15155871e0dd45fa5153839a08728a8c5410dda1904264486d864205143cf87e9030219f41a9430d85d60c323abc86d0eae453e410850690c30b2c18747598eb2218219ac31f0669453643387e8a29712d426383dca293050c0ac46f38dca1bca8a3c31f0a920e0419a51458eda1e628a1c66d0e0144d689a8506a283137c19d83dca27f1bac27d86a70e2d44f617980f9026d44ee2dd8632a27319ac32d8540a26f0b5c2ed86f6a26b0c44899c823104a1f62898c3010e3144be876878e8e07138c381512d87761bbc27e86190e320ac42e7474b8dd21c04381863d0abe15023a4c0070e961d22895c6eb0d161c5c25b8644a2531424386912790ee207a3bdc8630ef544962a58158a2470c1438a442d883e10b4264512184960b0a88fc4df07bd447633486dea237090c1475043a07240ec35e90428e371bac38d5119864e052c025802098cb137c264484590ce2112631cc6518c6132288bc79d106944562b4804b06911f9640e87e48f3b21a43cb47558eaa1e7204dc1270135444e26d9105876e0f723c5d1050f1544462ff82228ec31e2c3b0910f903e1422886c5930331442e0a6819aa2130374084510781b60422882c879103d440e0e68222a203137c21a50ff8dd613f430f8718a1fb05342ca819aa1f71f8c3b6c8590ed920fe42c883ea1f3136c1ee50f78dd21c0a87ac8690fc143ce2ca8198a1e31e0441047a990de1ea2877d0ad10412036412880ca1db1d6440550eb8fca20743cd50e985ba4342873c7c110c61e0a38ac6eb0e2943963f088691069438e32782d30de943863e0886310e1437e0e6821ea1bb0c5443950db813a174486850d98b161ab286bc87710d5432e16890caa1ab104c01050d3829e054416150d1839a0802867c3b909914336154821ea1671b9485950cb8dca135c32786f4a193201c18750c78faa1e064378780a18b201c18650c382be0b840fd47bf90de1efa860c32b065a132285fc0e30c8e10da85ec2432177073417082c2a173135c0964807a15a1f52226c761100e113285bc2eb05d22b2a85ac23b04f942ce26b86f490531e543edc8670f3d1d7e3af87da8e8f1d1c4148524a163036c01050af881e10da856c86f10d942ae3e990a990f21e2a853c87f0f2320943c8487790f221da852c09d0401428e153828ea1430b840fe475d90ee21e43e943158eba1e1a189c31505320c4a84fc4d1059604b2286c4eb05da04da285c50d094a142a84ec5cf057a132284dc3bb07e1) (ReplayFast.packedGroup 6 0x20943d0851d10b121260809237109206f48a19264a40b128c3f684ff24652126080923700d648bc1b3856d037a21248a1d25f1e3d212678e8f131092069c78a4f1f81f628d2434c20b02fd212678e8f131e3e016c109817f0f421f6c4248833240a1812080ce9b1f0e0404034884b10d206dc047803f24c521a60808069109648b47c3443d8b02082c21e485ba4ba02ea427c03f0e9b156c1a441018202213c8d18f92820321a442792371f0e450c929805924860514928926901a248a4915924b0122082c19080bb0ee61fb43d08355030604043a6802d0852216a934d2511f0e48dc929805901a248a49159255812246fa928c5750b023e7a921cf6f06ea3dc2914ce4506ea3902434cf87246e21a28dfc20b10f121a603583670ada20c414a8f1700b206f4047803f007248a492191bf0122082c05d87730f4249440c1484f9f0e4954434803f00d620c4427808ea4cf150c1a451b586a246d42d352659e26016c78d8f1d1e2a069c77052639f0a0dac7c146c98b0a1b248f55261829a008292fcf8b1ed6069c7ba525d8ee61d3292dc435097e0f7222cc03122ea15cc22c52418ff61f8a434c86900d620c49208f9707023e922d4c8330b4f16a428d85a6a4b3158490a525780d620c292acf8506e63e22655ccab195a1322929cf1d06ea3c6a928c2791f21493e74b916d0fda1fec200524d8ee21dcc87a87ed23d347a419a523780ce48dc005810aa4973e7c7b781a71ef1492671c83c51ed9491e8729230a2bb457491852459f060f1471e5143a2863e7c1c08f94a48739141c08e3ea4830e2c1bf8f98a47f48c42a48033247b20d491cd0f523a148de033808f00ce48dc418819d036e3dac74d8f751f0a1604105805b02fe1e843b980bb0122034471e523780ce3e1c04780d1033a48e491b8e9b1f163e142b9805d1d460d4435b87ed0ff6101427f848d09463e2291dc3bf080148e67c3922d00ce023c91bc84b037948d602d820b0aea05fa919c7fb080948c62a485a2a45f16341b3522d9f160dd47c2522b9ef20dd47be52299ee20e047b651bf9efa0e047bb51ad8ae60d448ad8404a147428c18d51a38a2e1b5c2515175878a451a8afc6e30c7a1b828a1c37506d63e62437c86f22d93a8e2b985a7106620dc8a687fb06a2100402e83bf1c4e0f141e38e9d1d4644de2b08348a24b00b43a450e3896e12fc1f9509d86060a3a7cec3bd0041213e0de884b109d3b868b68581041621ba43cc0bb234605fa427c84f1f3a0dd47d2486f8fe21e940bf486d8b1e065a434c8691f3a0dac7cb486986fe0dcc7ca482f895a20ba21ec43d0305219e27a919090c709cc086485b9dc20dd476f485990921812427c38b06e63e7a425c59506cd20c62c38366905f12c41f9457f8afe21b2416c59322e920962ba915e90471bbc84e481d80a246fa40dc327235920660a19124902f1b9489b48138dd2450a37cc6e50df105760a1815c82b7050c0ad4331863e0cc2199c31f06650ce618f8338830705140c1417d828a05f20bfc14502fd1c3e373870e8e171b9c38547098dce1c223eec6e521c51bd637286f486ab0c841aa46f78dca1bda386c6e70e191e4e3ee87928f131f743c447cd904a1f323e8c82510451df6412877c8eb71f443ad47538fa21d4a3b4c7d10ed11d4640e87508fdf20743f74775903a1dd201bc84f006d1fd642787f48f83218c3e047cb90de1f2a3d3c86f0f4d1ffe43c87fe8f73212c3dc474f90961d3a408c84b10b5072e42c81ca8ff721643fd47bb90d21eea3b5c8690ed51d1643387448a4b20c42924805905e1492401c82d0a4912ae40d84aa9003205c25547ff902212aa3e6c81909551f2e40984aa881b201420647c9900210323ddc7ff08191ee6401840c85471f3415147b78f960a8a3d3c7c9054509063dc82408eb71eec120474f8f6e09020e5c7a7039500de3ad8036800f1d3c003474d8e9a001a3a2c745000d1d463a880068ea71d4c00351cf80ba473a0c0c06303010a561948294a317052c8c551738dda45ca0acc55102b143fe37590fea2db018c8b647038dd21c0a898c6eb2261038609280e08c8b1bb432241d7829e075a389c6eb0e251c5e37587168e331bac38c4197829a065a0cac14d032905d60a5817482e7052c0b9416f829605ba0b8c14b02e1064e0a681928b9f1bbc2e747018dd21c0237fc6e90dfd1bf637486fc86cf0ca41b3424d82a209320b6c14b02d91c163748704a1670b648594349864e0d22886c0732219211e2c88846a27f0c1489f50fd80ee43f288ac3272229489e15b82b1051d46de0108533032d0d362b98321236e0d32912c40f08dd28be52486e10e7e28ba911c76f0fbd081613082c283ff07fc1548204a44312c41fb521f8c2e18b290ec03f0732023a90dc0910175457e0d3915ea4330e74194845b0529475e2b091d6a17b0c0c85e47878f0e0a8c41287cca42f033c1fa47a58fa21e9290ac3b707bd48262c59208a2bf0514106915ea42745742d152118b8a426a886c14d05164432907d1b50b45483627c8472a4170edc1f84337863e152419b5189a18e0c2a1a9c32106a510be2179188a3570c7c2a491aaa38b0c7c2a491c488ef15cc23b52098e221aaa0cdc073029a0a2c0cd52078ae60d42902c51d0b45480e0638020a367136428c435388860d4a40ac1452365202e22484ab1016)) (q (ReplayFast.packedGroup 6 0x652942d27d02352036406887ea507159c0b752818eb21b1293fc123025a49f63c08778a4f710dc2199279809244da93bc04702d949d60788673052149ce0c2821ca4e315740b7526f8aaa4752936c55d007a05c292bc39f24ad42c603690b08f2f1e5c8ea421b80de086a935c0290f2e4972934c5750a96168a221c06f088538fe2aa8e3ea4cf065c85e8198a4cb011c2b3826502e5498e2a49252a4bb152c8ea52558106494e91c8764a4a3185c0cb524f8faa0c3a926c7b50465492e2b9837d005220ee2a5883aa493075c16152478b9a075a922c54b0ade43ec8ea5243804a0144041523b88ba0e544255237804a15bc41dc83b0105114622a8451099148ce1098e26a45b0f9c1f5842e9d3315bc74c4f97836a3e5a8f2c55b23c947de1f391f6902b15ec40a522b8aaa0cd2914c37106a1488e2bc802522b1486e1219108a41f090c1485205a2ca05fa8f4c57922b11fbe3f78350a3cb0e5c1a451e38b2a065a8f0c3750b45477e02d9254a3ab00bc0f19148a39f0e9c01e81b9235146fe2b38172a2eb12b4239516d807a023a8aec2e121a1455e034808ea24b15740b850fb8f3a20d42d14fad881e47527d4c4df24293e6e02d820b0aea455a7cbc5890aba3e560cc819702e642f40b84f778ad205ca7b7c2b104013c762b481709e3300f40b64e9d89f2476a722c4f908dd38fe01a91d09c6715d474e4e278aea06a40bf486f8b02018c106886e8f43165406281968a3b44141db84ad07e1086e10d858f2215110e10d886c884b491c424441d884a10721a9c06106a5017e74d87a10a3a06dc03480d10b12065c103805f074a0e7c1d383691f0e3c6402e8e3f1c8a110c7218091078a00c4713444380d206dc2c48197040e03447228e3d00ba024401880bb1c661dcc22187ed069d391602e8e451ede477c1a74405891a101271fcf1900ba3e1c3d0851d036e01a40688589032e081c02f83a5074e0da48868e3f1c863ea4048857d23c538fe71f8e3d00ba45d271fc05d1c7e47947cd4f198a3a017c1d2839f1f2a03447208f87078a0da41fa8f7921f618847d04e459f2e110c78c451d8a3a01747c3805f06d23c741d18f771f323e940688e4490c717244314fab85fa0c6a7d2c031078a3df27c2c5070f9620827bec4010ff21fdc87a914d23d13a2604883c51d113dde02e857306a21fb43fd840101a2491278ec51d00ba1e84034805f06d23ddc7d28f7d011a034472280911f0a3eac2c781970332081c05d87730fda0d3c8de84431f5a0a2c78e4f8580ba473c10791e09eef147402f805d0f4201a41b4857306a21fb43b98f770b1e02340688197040e02ec0488e3c9eef0d2c1fa4f718486099a750c593032d211621882688c0b092c8b9451d9f0a1e8475080690b2a065c103805f07320da47c380d11ee23e647228031078a185c7d584010ff21fdc87a8845066a147428d86049ee3017c1b48f871f0649148cd8e3c9edf3c6471f805924353db60ea85409e2b12dc25f83f69db712f426383f29c731734431c09503ad1e8674d8f6b1c72017402f836922da1fc43d285811db6082c0c180f91c72017402f836922da1fc43d285811db6082c3f687730176024443187a09db738e402f83691db63c547b683a51eee03448b687eb028a01741908e3b012200c407987489edb017c1b48e3922da1fc43d2858100ba0d2c7ba820b0306218c07c92649db745b43f5814500ba0c8403380d11c7602448c0810b1db603548924e3980be0da47c3915d1ede0e7c1cc8f7101a23db49248e39233710049208848a1f7153c048803103ce029c87d8334a2bb3e1c02f8f8506d20e7c1cc80d100b645748cd8575034e48d48df87db012220cc9188e3ea337082c02d8f991c8a45d604883c501761dbc3fb8400a2bb3df47bb8e3b228721241e28f129e3f13fc09f486390c6060a2d4c1a70b513c6e1e191469e2749042004edf89be3a9e1db83da9d4b20bc8f64ea38ffe1dfa750c08d00bd3a7e26c84349d3b457491a45a9a46a1f6c2d44e99a41e0d4274bc63d0d8e482222cc4df220904061db914080bf3a6c7c392370202017c034884b08b206dc0478023007e00e42c48197040e38cc02c82071f0e3e0c71e924501223a2605d9223066538ce78d8f191c66017404883c51c4f493405d445980be01a44258101246e3e1c78b80591c4e023c011803f007200ec7448f8b1c7a11647c14e8980b23e7c7ca8e411dbe0c7c424809101ae1f7c3a280fb1301389e7c392370202017c78b805900d2212c0ce8f85011203447138f8b0ae63a8c1a886b72409389e7c58f890ae60d4475187ed091a48ca42cc0eb01c121260189174852b0c6c153828c80bf0a5402f92571d3e04047c380d11c4e493c1df83c5109e3a7214ac05f020248dc7c3829510923c4c0688e390122017419080f301f626041a787eb0fda1d243fd803110b23db2424c29500ba3e1c19092370202017c0a2858122da1fac3f687f10ff61e9442480d101f203cc0c1820b016e38ec3a480311eee216691d884e909345b43f6877300ba3c5410580bb01221e860688e32852b017c92b8f8480bf040491b88491d123a5c7508e99034e3c7c42492371d2e04047508e991f0e069c2ba8e890112021402f8e9f22da1fb48a687fb1066100491885a3077e499c74e405f834e15d402f8295245e3a9c752919b041a) (ReplayFast.packedGroup 6 0x22e40928127186e30ec1068c1d029a0084193935ca6774cec9a18c36a677078c0f38cb49dc33b84107820b19c13b8626384bd096a130c6248c63841a318a680c2ab057a080426384b51a023b8461047e985560af410084c7096a1fa46808c210fde3b861ef8c9f03d24d7c1e38cf68fdf308468082ab057a08042638125096a049c0a5911926c600841f08cef033a0ca41e4854f006233cc3f7897f066a02343f38be70ed24d3a3f7c36f06e233f40dc8be68fd30aac15e8201098e049415984b5024e4d343f787e9043a4cec9aa814b22324d8c01083e106524da460e8c11185230b402d8ee106de0dc461981b917b14da60f3936d11714d5615982ab057a08049a687e9043a1fbc2638125096a049c9b481e726aa22e4010832707c24db69af83c926d7332c1058c50a6d330746088c190416079445c53558fde079c15582bd04021fbc3f4934d2676222429684c7097a12d41ef83f326be4d549ae533ba69a131c25a936907be4cea9b1c125024e4d8a9b4c19d26d11fa63f782ab057a08049a684c7096a0f7c3f4819d26764da660e819f034e30648928c32a677049409381e726be4d741e3911919a6067c7c347e987da0494093933b03ce4d7c9ae83c7064e44646698d5500423e1c2c080630a5a05641a4879506d21fa299dc125024e4da460c81e526be4d7419380210a7e14b429a853b11120d24046933aa6d30fb46168c2f024a049c0a59119004230a49ae836b113e25fc9b3c08d0b7e0eb29b2d16501054d8e0b8814b0a5600829b0c2ed061d4d7e092812711962334010535da6ba0f1c1e18c28a6bb30bc1e48d34a6b74d6c0cf81ab17c54d6e64e81a517bd35de6bb81ad034e32726bbccb1033e33623f7c2ab057a08049a68125024e30dc66e87ef0042052c2968cb503c6067c4448d771a824d546b08581186e052c65a81e3111200bc296935706920da48ac808d18054d5e26384b507bd4d5626384b526aa0f7c1a4535587320e5c0df4d7785560af4100814b196a30dc0f184c7096a0cbc1f0935311951fbe15582bd04024d3461b84c7096a0c9c1f08d410fde4d5465a47ef99ba0ca46b08581064e3504018852b02e206743f78d970372300c1b891588fdf067466e83291ac2018c2c083271a820dbc2a487ef0b0220e48f08d76a69b131c09284b5024e05340108327065214ac1f0934d186e35046b0803126ae32d40b8819d036606d46018d9707124d662b99158a6af0c9c6a0935583c623349a9c3c51aed4d2e1938d410aaa078c01883291ac2222c0db8c0306e24d2a9a8c3291ac20c9c6a0836f035a2064464888b0f3602343b38c03269f015c041534d896a131c19383e1268e12d4263832707c20794466934d18520f0c617534d864e4d229a5c0570f2d4d1e2958329064e4d1c0f388cd26930f241e38d34a68f30a46168c190a9e05c40ce81b3036a2f64619802b071215cc91e85a2a68b30ec61b854505560af41008c21024a0acc0938c1d043e083445c81e51832052c88c802118520ca4616806306de209245cc125024e22e445b8020a687079460c5341824e049488c8c29007a011c5ec8c15071248fa99fc0fb0269204e27082e310254cf6052812ea67716fc0df814b0042059c2a053398bc217ac2a05337865a0ca423853358ac2157c21953338dde4cc62e584c8a65f053c0a6821ca65b134494d532b8cd210e2994c4e90dce13443e55327881e124c21a532583a6088a991c32706560f6a945c4e92516449c283532189ce13a45c5528b85ea4a2a98fc4bf097211ca98ec13926371e2c283531990ee42a417d92eb027217fc05a83faa62f103c27c835709264654238867301e2466298ad0631c320dc483b4df786d60e0c6fb531387060e047115311a0d238341c79070a61f0614110530d81860d8c1fa530b88a20fca984c61f0441089634984fb0e2d088611282b104414c1e062861704454c16392869321fd4c0e0388366a60317bc1ed52ff8e564bde30a92f6a5fb061497dd227043d4be63af84aaa5ef0c1c38c52f5899e1f72979c2df21ed4bc60378192a5df43cc1fa52ed908e212c14752eb85f613c4386425b859e055412d52e98ac605c2954c0e3255145ee373867b047645ec3855111816a4442870c56302dd1ebe3c887ae84af438412b47ad830a087a098c7ad062a04c2945c4e92515205e269881683b70a840ed8256a5cf185c06283f6a5cb1ccc971c6630e014b861de80bf01354b7e0c79182a5bb1a7c35292db8bda178c2a052b789da4ada96cc2ef0e154a8e17292a2a5a302b496852d7839a031496ac61f060e088a969c15f04cd4b460548020a59f057c0dd52cd848609aa961c66125854b2e25c83dea18b431437a52c98ce603c414952c789e24a32962c437097e0f7a961c2e50e6613743805179a2f21c2a960c7c50f1d4a8e26e92a2a57f163c0ca52bd90ee1c3295dc18f0182087295cc75f10c94a8e39b92a2a56f19e438552b583f64ace2b18172a5630b6426b85d10ded4abe0af8268a55b103c23852ab86c21502954c64704d54a9e071826ca54b01bc01052a38be243da950c5f30162080294fc2fb0e164a768538138a53703a40965299856e07f294bc2b103f94a5604e8130a5271d6443e52918f9a21fa20dc41b09914a3e343870aa51b0bd4945c67b0e154a2611d87c683e309440f852878b12))) (q (q (ReplayFast.packedGroup 6 0x33ac1d08125024e101465f8bd917de301e88c8bdf035a49146038623181932fe65f8d0d19d606c409281272232349c60c854b0052169c41a879d02b6093c08b8119182e3054024918e9a4f349c09381252232328a693c1b124ba1e746cb4cbf99d60e8409281270d6e1afc35e8d0d223231046d28d26988306c46208cbf24d6491402b80511b5635a41f68c669b4b34b4218863d024e049488c856105560ae437d8d6184ce19c2202cceb17d606c48e290f5106a48c46758da5222e471487a883524021f8c3fd86bd0d6e0cbc23d84b5098615cc2ba8433080a12f42618d651ad235ac66787110c7a20b2202c4051ac1445e01592629b4b2fac0d891c521ea365e41a85a69ac330bc6bd924307da31626a0c5c522cd30de0928c369a0305a40fd4cdd90921f8c3fd83c507021002547c6610e01210e06783f68a5f14bc2fe47e98b1217023cbc56708750e866758d1f0fd20e843cb84c3096a1fbe01f803b08691e5e1d087e90fde1e5c4218c2494070244053484397f6079c15582bd0402131c25a83df17ee0f1c069884314060cbc68083b294070d045f74843951e0fb41b98bf287430aac15e82010fd21fbc3cb8c2503ce008c26384b514060f7c5fb83c701a633744218bef07422a3c1f68bf306ea2ffc680c62518190e862a883a1072a2ffc5f981ad0ae6478488b815899bb079c1e3854f19ba0da45304cdd951e0fb41b58bf297c7109c1374a03984a131c25a803f07c2280c01f803b18ee079c9ae8be2940712d4263803f07c200ec01e81e707922f8c63680891406067c6378cc78b1e49425f1c03b007a0aac15c826717c5298678983348f2f309403d87ef14c21e5c1e38cb59aaa31f61f680d28f2f298426384b507be1e5c03d87ef0fd20aac15e820101a631f40f3807b198e2a3c65a83ed0759331e1c783ed1ab932d61a08a8e94c3131c25a83df0f2e079c03d87e905560af4100834b14c232d41bb8a8f06820eb265ac057069601ec09281271ae606c4925837d1f0e2a3c88c83ac94c3015c1e3935d1ae6012c0d8924b1f0d1e5e0f387ef0fd2008c15582bd0402131c25a82b914c2054c0a18551035647543ca8cb507be331c19080570f2e0dc41bb8d351afe01241378c7b04a629c405080e50e89331e03d80d307da18946b54cb5835615448ea87990eda079c0118cb5014e00143cb807b01a60fb43128d8706ee35aa65ad35d00920f1c2138c7b023235ba63ec3ed1aa929863f781e70fd20aac15e8201098e049425a812714c231f488c804702c60f849a48a7118e703a46394c03866a45840414a6194c21fbc6018c7d8c4a3302601c2ab057a08042638125096a049c88c83e103ce331c68681a519b9298653081b5194529863f7844300f6034a3f7c2bd05661fbc47bc0c504451ece3ce87b29087210c025803f17bd210e5f7803d194d1fbe3f7884319452136275931c9087210c3f7884d033a4d6c0d581ad032e16245ff484d984a0aac15e82010fd21fbc42685c3267615440ac8799107e17741e38d1490870aac15e82010fd21fbc426933b1086306447b819d035a067c6198841183923de2a8803f0b86008c5309148908712d426387e9007e0f8415582bd04021fbc42685c32676210c47b855102b229863cc883f26ba177247bc03f194e0f240448a02908700fc0ce8843194e0f24530820d18063272421c19d007e06b40cf8843079234f44208cca9087067c2a8819d0076170c01185dd10861d54601815d01d231ba426d33b098e12d461d8cb911ee31f4603803f07c235141e48a03035a067c4264c7d91ee30ec26384b5035632d463e804907c2351466ec3c9140523de2a88c3b033a05643cd87e511ee00fc0248c0718fa32d62638125097a04640898d8f192a0fc461bc45d021523de61d80231a8a0f2419c47ef8fd20aac15e8201098e049425a8127223200f402383e10fde351461d8c0718fa0f240f388f702c62f8e0748a7091ef280c0d281b1109b33846cd88418b12065a3f7c4b5098e049c092911907c21fa401e802305560af410085c3109a21045ec87ef183a065c2b68589186606c49a047ef834a1fba420c1e711ee0f242a791f314c2210410687e5066a300c5f1838319a5300e0cb85890c5923de0f38bef11ee332c0cb85950b1234c469e805706fa15140d8923691ef08340d289f8909b008c42688f7024e049488c8d0c91ef0f242a791f310821f9419c484d833a170c01e8bd90fde30740da8c330ade4d023f7c20d0af60154426817e8fd30aac15e8201098e049415984b5024e1fa465a814b02a644649b187ef00420f841948d011806079c9a38c3b185230b460e9345043e083461981b90b7e2f641b888f698070ca425a84c707c20af41598c371b4a35046b08c03043e337410680a511f5300e2bc8031033a06cc0da8c031b2e0dc49a1c05724c3020c23392309a030aac15e8201196a049c09284b5098e44641f0935f26960aac15e8201096a131c0938125196a44641f0935f029600843f781530fd20acc9a3821f24c24d0a65ac7e905560af410081250566049c680935726764d7c65a821f029a0084193935d064e4d2e61b93531a8132d699d935f024a049c45c934324c2369465a820d005e33740a680210a664d440cb8d97033a4d2a930c8b926be131c09284bd024e0f1c6bd83f1041a0ca49308cd2a687) (ReplayFast.packedGroup 6 0x1dac63d8d5d180e30945f98025004e30846168c3b182a349c2a38431187d30962ba809f009e2fbc04187630fb6389c691820d22b233ca603c09f009e33f46198cd91b360094603476b8ed60094612476b813e31ec6c7806f1a3e188c6b58e3319fa36943b58cd89c6715cc1be8bef22b135766ae837d1b4b0ddc6b94d5d9aba0e3c6aa4d8f98f63b6a675ccd919c248046654c7b80f6027c03880d297df347c0ce8bef18f6330e0218da497df363c5f58cc317de327a661c1ab19d52f9e9ad8cc3193e06845f34cd799ae35ca6d2c56303f205c266bccd71ab9101609281270809363e6c78d9781a2027a6c7c4c7097a31a60328c6890f30494093814d00ee0082290c0b507e505f6109857b10f103fe0a287db02fe05f429080ff0e8920ee0d0838f0aea20ea6c1c4f1027135fe92083349aef011c9b14d118a8a06a42d1484997be498469a459f8b3e43944244cc789ae0b6437b4cb5a1560c3a658c07723c5328e3ea830a98f7131c25e809f18f631a40694c9586ea46b263dc0c3013d31a603583f298bf13c496390a72279306606180d297bb027c60c80c317b930be10691f11029306605a80d298231a4c23748b98b020d523f2c0350aaa306493744058a5614b4010409f9a2a101404f814d186233ac0928127184a1f940ce81b7036622e46088d3d196235741e2803103c615548a4836b183343ac19a4c11898e12f425a84c313f2304442484250fce15cc3aa8cbf195530466988ca70ae632fc2a590fa93f30dd41c08d308fcb027c6638405013e1f9426384bd07e20534092812711730ca40448020911732fc3ccd24d0f311f9604f82bd056631ec6b4477586520fc21d0c69b052100161e28004813f328c15582bd196a07ec45c840519d60e84608809f1dc218846bb8775005e078c4fc8cbf0f321e6c3b687e5111621249b5488b8ac200fc445808d06920efc501862318d127e662f820b19b11dd664e820b188d027e6758c1105660af410e82ab196a07ec1d084c7097a27e445b81e3013e3274623805b07ee02ec3ba87a30c4232746bb9235196127e645c8ceb18220acc15e821d192a0aac65a81fb080a0e842638125096a049c61883dd183230bc0108d111aee27e40f18ca7070232c24fcc08913f1344626384bd185130c60928127064e00fc0104c19917233ac15982bd043a325465a84050742131c09284bd096a049c1ee8c2f004230646bb8c298c420fda60cc08b01122842608cc95196a22e42028ceb0742131c09284bd024e30b460e8c1118320ca40cf83f71862008401f8c291a2218847198c3298630e8425e84c7080a22e415982bd043a32546168cb5183233ac60e819f1822082c1fb888d011a48bc47a8c310c4230ca6b2c71d0e0130c61c58f9b18620c24248813e9a2330a431083811865335e1b58d3c9983185c10f4cb5880a131c09284bd024e052c01e802106520fcc651c0cf080930be194840519d630b469883c5019e0ca466782bd0566087462a820b11f522e62028125024e32546aa83291172052c01e80209173334c617840519d60af415582b303f63e1c0f1819f019e087462c820b13f2022445c4c9586961014648c4c7097a31f606783f2911704940938889111600823b5c1a5238d00161b5803108023e943fc80050ed6029a62ec0571a2110162028c5d1a3531ee8f187a1044531761d086271a593106278929e982f046466b4c078106459440a4bf3804a00ac6144bef8356328a5ecd145014d10165ec840517de2fdc1ba8c7d17e52fbe2028bd9071e0df465a4bd9880a04940938bd922322f7e5ef8389071e34d25efcbf707022fba5ecc40519d6301c5ec8bdf17ee078c0d6925d07161e645fd87b5046e0c2409f85171819301e0928127072206c41c4838f06fa34d46b78c2f1af63e1c6aa832703c649743cc87b504660834669814d247600846488049022631ea202cceb180e06c42028c17004a310462e93590362166426384bd096a130c655926b248a01540288d65199e31540e28442991f34c46cb8ca698bb00940d88599098e049425a812722320f741d68c5d18f34d646984c5d804a31746aa8573268531760a58125024e0f14212897f146615cc0108163008e2c7c0748c789883301c6758405182e049425a84c3024e0ca46208c5d195e052c88c8021008e10d262ec1b124d649140288d8f07da3172620cceb080a301c60b8c9519460e846758c07080a305c6208329024a049c0a591190042011c6608c77186e044c64745378a6e17f2660c3290362330441a90f51b4a21240898c371921330690091431af5310664a8329004a06c409281270b8a188c2c68c410eca1d9c87a88391982052c2b191190a82353c4249231236215c46bf863d1b053696092812702964464010804718f6212463b4c41804a490c0418053186e310264ac1b124d649140288053186e3254620c3ed1889305e0d88c311b4a445c60c854b0052305c3b2876721ea20e48e285a3185215bc2b883951876310422d922ea38b3064014854b23a1305e0418053182d445e0d88da506520494093814b0042011c60a8113182f30dc60b4da5824a049c6168da50ae6015c88c8c291b5700ac9304da5983230b46cbc0572495301e6038bef17b2450c5fb4d69898e12f41f84d2780c6209265fc1ad24b9301e5ec8ceb074204940938c06880b)) (q (ReplayFast.packedGroup 6 0x21544014ee19f2e07fa74cc2e9219138ce3af830e9c4f42cc07186470871369617681389b3718543154d8f820613bc09b4c3385c2057c619826e9af712fc1ed4d6982ca0712101c2b7040535762e482c29ab31a3c34c85409aab182430785409a97057c0e24d4989f20fda308c2e102d607340fe460b8c1618442a04d4586d63e9221ec063087934f63739128988f0bfc623417d80b605f2688c5751a21076e16781da9a730dd474c4cd78ae64782212c381084931b61db8c6c97bb151c5ee481d903a335a693c0572451348e277933e9a3f0b4494d4d1b85c24aba3d0c0770f413436036810a99fb0154919486980b621a23e4c3250f911ee619287b88f770c943dd440d864a1032120c14904811d6e0a4875a8e9f05243a741cb828e072a65dc2d51975327e2788c9e991f0bd46474cf789ea476a679c4f518b130de1718c36983b0b6460e469189fa1a42677c4db242933ae01a922a99cf019c8c04ce580ea48ea670c1a7246921e6194887899b3012c78e4cd3837249b2427c3a5109d212e03b884a999f012c8c54ccb85f642a443b84f1193e04dc33980f108e51876183861d0312437a65dc4d5267932e626a9189267932be26a830f218e4cf2655c4d105a2123428390f12659329e88a91d703f5327e17d870a993b0b6426b8781215a04b495490b2992306148c14c8f89da4a3a643c3db07c612fc04e843b01c604a263dc68f0d324ce263cc4f7060a1c5a63bc4e90a0d31be334843698db49641ee4c678e5a44c262ec4e709a2141a62cc4db0a31315615281fc98a30fdc2588518989313bc07d8136988f433418d4c458a0e30fe893870a98770c0c9394c378cc61bfa619c2b7054e057c0fe4c2d843e088c04992a498530b8494c826898430b840af9299255d307626b812e8d23186c3488712982f03e40994c15825e1e2443a86f6980f124428c46198c3215023b0c76102710f5618386150e290a26348828887a30f441ea84c88503157c6a0427f85020a7413f4bf3a4ae13e41cf884f07f3137c20783f897d7137c1db8fac97bf161436785c080a30494093805097bb15c435c85a493f3126c3704849806a48e241dc075186d05fe909817e8ec71d8c6ac8d5506fe34c23b1c7631a720dcc69a476386da0dac6b74027804e1d8c0358d96804f009c5f547639922009c3b18bdc903b27e46aa836f1a69206603283f28ed703440dd415b806a15548a440279a3e009c3108d69004e347c26384bd02b6027c0388c288ed3005c8b74763898e12f4261c0cd07e50cde066809e82b7009c68f84c7097a188406683f6804f01ec68f876b004e0da48eb8bdf004e1dac68f836923ae34f41c18d7280a3052c0218020804f346c3b58d1f024e009c0288023005600a460e8c2080a3009c261876b00a2056c3b1832910f2011469a415b8ed6130c028832902b621e40228d0c82b7130c013833717de0494093815b22323e1c6bd8cf719a6152c0fc433797de013c03b807119ee0cdc669476399a6015467b8bef07da0cde62c9365103907e602a882482b701ec6bd856f19a60154424405197de130c2a4802724a6152491e808300a20fb49008d7a80a3014462c402789861dac5f7802703f201143b1815b07da34342a4923d2402348a0adc045008601041948bef1a3e0cdc6538c7718a2152c02880830eca1d9c3ce883902b6168c12985710ade35246a588191a890cde5f783370fce43d43b48835010648c402880530ae23114633828b233d20662e2863d0abe459a3b1c76b03f20104004802709862fbc3b1808300aa014c6378c87186e305a3b1c76b03f2010c022800d004e130c5f7876710721d8c40c8055107520663b388390eca43d41948bef1a3e332c67585c50b1a46c49188ce50ae2157c673863d0a811d8e6538c9d0b5315242ba85a283f3009c26183290ed62fbc68f8125024e21e40fc83bf07b216a440c80830eca1d8c87a87db1866451c6538ccb029620740108071182920660928127009e0154010814b193916a63b5802703f2130c194887917de16a468f83d9077e2fbc3b2876721ea20e48a39269199507e6261832910f2009c3b58bef024e02cc0ec81f910321e6c3b385a98106015402880cd189107e668f8127016607e40ec832910f22fbc64f8c9d00aa15d4617808319721d8c3b387db107220749188c3a804f130c194876b00f62fbc68f81270002008c0158029004e301c43c8c2d07b2475c059839503b207e46578c6d193a10c46178cbb17e61afc2d48c3b87da3052616cca70386330a261c76b00f6347c2618023005600a40138c2d07b23432616c127016607e46538c6d23ae10a41d844c3898630b46aa44c398762fbc26187650106015c02880cd18a9130e5f78d1f098e12f425a84c3024e43d43ce8c47187e451c1df80b303b207e440c8c2d1955311e03d8bef1a3e131c25e84b50986049c1ec91d701660ec421381d903f220646558cbb00ae15cc2a3808308ce478261fcbef18f130ee021804517de30ec3b28c5d010530ee5f791ab191d30ce1df83d919ee451c6774c07824e301a616cbef26b130960ec80b2984302cc0fc8f86983b0f6469a4bf3824e35145f98cb8982b049c6288bf3188d301e011802b005233bc64f8bf387b207e4059476b97de027c63d8d8f00de1dac6ae8bf3183a333c9118ce097e72fbc04f8d8f00de) (q (ReplayFast.packedGroup 6 0x347aa1fc14b029a06f2547c4e1151d50f639f831aa8770bbc18754398fa621dc95b543789de2f22113c5ff044d50d616f8700a867161c2a0543189c617bc90a542f854e0a42a16c6610df950a62708700a5f70c0c0c294290f2221fc64f92eb0ce617fc97d542985f613c46c18137016a03c4a148c3aa857191c9cc50a385fa1ca434a90a2a8530adc64851d1860a1a5439491d0a76b185c98753a1a76a1e0a10cc09d2741025e10c8096a8135024a0354278bfe19cc384542581d20962a0ac5632829508e0c7821ca8430a1410e541f83fa5076021941b8aba05caa0cc24b282f195c8b95415807a05caa09d0a910ee49a415b9110a823073486d887b0f1a4442942c0e92509503e7bb81fea81b15740ff540b8ba20f8aa04c78910ea432aa03c4d71a3d50163ea9340a1b70b6426b8781215a436a888c2fb2221500e01d80ee9b1f0bcc6c754018a4e19c286dcc1d21b61bda9ffc78102593dde0258f76a5831e0c3e0825484fb040c277827d258204da9fec7c10f1d4fee2ac8670a7f3071c3e353f784221f1a9fac2ff06354fce43983151a3d19963328540a6db135c16c936d183946fe10081fd008646fa9f8c1ad035637f29f7c32d064e10ca9f6c0430082099a9f5d34927d3470c65d459786c2165a9d2d3a50fa54f9e16481eca7cb13c417d8136a7c70b8c33684e10e09360e17d8d82a2030d14076910087c3137c1f084bf08751df63be8120a7c30c3c8559348a7bf185c8ed461f876e187c1fb52a78c8e4a9a9eec55d0ab209b29edc357268b13e49a253d98bfe02d411052efa5de08829ebc493081e4f5619d9100a7a749b438653c1829e053410f52df831e4b7c0368220a407480c9e053d187763eb29e7cff31eea07a472753cda58209ea94ed2eb05f613c494e41af835e37aa9e5c267276205c29e4cc5f128d4f1e343870ea3831bbc8e053c581b609aa9e1c40f0926137c19d843284ef21dc9bf86e705e642a443b8d8304ee02d43e381c704454f061109325031e008213bc2f509e2327c13b8136a22f1bb488b52478082010c1364d65844608742c781988cc70b8c3318d64812f025c92353bf901a11229dec1e91ee94eee3ae93b985920c429dbc78f276b1dec08e52ab87ee0fd41dd92aa934326844d28020a76721ac37b526989e20bec854887724d14ec6133856704d54ebe3398478a75b42a469153ab8f1e1dec08d52c7a58e1b6a9d4c1bd038a01a488553a7a56e21fc3c88c48a74b21dc64f53a38e72204a919d23303dd4e862e88fa8a73f0bbc188539d80da04229cdc0eb04d54e6624a90aea72f16ec3715395900e42ca675c3c319d54e4e2c886aca7230c5443f538f86021cb418d538d8b7a18ca0f5d23303d54db63c4936ca7130c049c45249898a02641dd9248a71713042598434a7131cb49205387a18e0c3a93ed27d02454a5e94b831aa70b37cc7dd81a11f0100e6170816900714e0e3918812a70306c40d28fc0a6ff17fc975516fa2de1e3a9bec2d921714dee43e87590d814de61ac83f4a6ef16ac37051ad882a1a3432c91aca6eb4b6c8c4d1890a81465e17d84f1232e4baa9b9c36f1c1d429e17d90a6a6e3090c1465353813a4d4a9b7d0a92691305616c84d7182948d691a8c1ca6db21d437c536b8c4a0fd29b4c66904d14d8e2d78540a6bf42b4859535d86ae4d6e27c83f0a53f13e494f53598b2601bc0cb46918bfe0fd230cc4fd0d22186438c535789de0bec6478103232d4d5617c92b6a50b0b6494290b8a6a70c5460e4039807207ea853c1cd043a437c05a85ff214e360a9a8c16b185145fe0e281bd00d245fa9a7c0e304dd429e85392ea8c2317b4308534d81f209f238dc4f9060a1a9c38d534b860a49029a1d2bf26854d26278913ca68f134c1e386f6a68b438c2385343a1fa4bc41fa534185d20c3a962c4df25894cfe12280db04cd4a3e9478b6ca67b0b3437a471b8c261c6a99dc673193d30de2f88731186d49d62ff9274a64f13e442552cb8b161ad2963c673255f17fc38752a982be07fa952c5f303fd4a7e8a28470a53743043a55299a39a0f8a920c61324811c0e2f78702a51f29440bc8afea4eb02d48ed5273808a10d2936ce33110149ae1ab83f4a4d3327c93a8136a4c716f4315526182a2460a92ec1cd060e18541ea91430b26437a888d2eb2222360a92cc3c9204d494e25692caa4a31bbc0e882c2a49b0b840b5866704d1492e2ff9245816a3a72921c5ff0c59490627e8718a2471c94891523d838e07f291dc4d70ded480e0649202a473049412290baa46f135c16c812d246b437485952338f561e12915c33b264d48a664e878ca44701cc0cb52138b6a05ac2b54f9b89be3e6a900c2ed196a31228f8c33b07c5478e8558138a3c30b8415b825d03f5475607e811ca3a313f438b51c7856e0aa415e8f6ca38b0adc1548268a36303ec5b151ad848e19128d5c26904d6011c0b8518b91aa23642a0477d8efa1f628c4c3bb0b9d460e12280209af7137c19d8d7b086545be3bd8120a2cb137c1ed5145897e0fc28a1c21f2286088a7b6d0d31eda0b0a8a1c06f033144a630984fd060a4b7438d5117848e0b0a87dc32706520ea2875c35b076115ae19f866f0ad5080e101826ea1cb0b0c86981d10a811dd61958774a19b05ac0ff4fa5996a44f2320c6410a813e6e19d83da83af025c0eb4f1d8ca6) (ReplayFast.packedGroup 6 0x174401390d32a1202741fa832909a254f4297819904424e0443184eb0586445c283824310421e047ce89fd248f0b540974f9d87ea0ca427c8f9d2556450e33792468333065c0cc914327da480aaa2d0fb115a122444d51278a0e449c9755543854a0a42aa0d2eb1452363c52648b1802e065c9c08c1d1161542e16a950aaa7f17cca444939930a24e49ab899886cb0ca48c1911706ca1da2a9ec011001202ca8dbc14d236d4e1e9c3812eaa770254161514589f2161c2c291449f7b3ef40d28df49bdb3ffc6f68371200d54e625d83f2908b21141335537a1ba205aa9ac2ed189101ce1589227241e01cc8c055338f02307404e82e104020adc64e50a5993a307415b90a490c30bb4430553190960fd212fc65d04be35742a0552fa96617027cec3291a920d8c7ce552d897613141fb552b89f211c2a94c07506cd549e2ca8540aa4b05448c45523886e10d43379521808a0d22a8fd1171aa95476246848b175d54566a48366a3130adc1239188a21b4434237537585c253dc614826b02d654520e8c54103a24dd2a7ad4f31c0e53d470e54dba9b610eaa8dc4bf096210da61fcc3f0a114af695e881eaa3313a496c5517855e0a941345515848e3552a89d133062553de0a594f6aa230ec41d68429084e0c9c1a0926104d55286a508cecaa1f12ec26283f08b9343ec2e4550d89f21dd28a1c2b70486450a9cdd2612735542e16c8a8aaa13002c12280eb2795541e0a5814f03f554169f18742aa07090c88555018b822f7c2c391baa9ff104c42c54c5848e5312a7ec38920c152f637785fc8b930ecca5e83410dde17248c14caf85aa32baa7dc5f127c552865f681b11a394e069c094a0a9e753cc835837120f953e670b8f5502263c1aa7bc14f03f953d61b78e10a9e70df41c49056a73f0b349cf54f18ac617f2408c8110d1153be0e1862d0a5e442aa76c59526714a661db83df25325242978d2f11d42483aa4fd49f202545168a284789cfb07940f18e7ca9d712345cd54e98ab21574134517981e211c2141d17905054ee685593b8a18b0bbc86254e7a1de1bd2a72c2fd05fe43f2a51c04b2945538ea468a1a99730b541178cb8a92312b4a4849fd93fa28249ab8a04988b13a46225381a702538c0d38de0a9c74e046fe45378a5214da9d6c4eb109a141c17d82f3103e4eb45b4419b833611ba5f1c0ed02c62f8ca6c54e185ee529aa6fc14b029a0702a6ec12f183a0b54a4754b3829652caa6dd11504d95366076804d82c60132a6bc349001a1502a6ad3ed0165534e5ba8489170d53466c78960a34f161c8e685c1234e14b421d80ed01d6128c9868020a99f02bc0104859848a2162a66c52d0a7617f2297c5270a5d49ce05980ed24e5532e2c391cd0b8214b4337843901da530298dc4eb263604d2a64c03f0691099688a8264a98f19bc13454c58cba45caa61c48d0902122c5d04265886a099421954c181d60082a5fd3350bf952f61d9833b067e17f2a5dc55b0865106e211841aa97319749cd50e585c2439294cd2990c5952de446822b1111496692c903c95132e0465d8a88a96b007408454b3829a06eaa58c781197552be83a908706fa385a52ac2e103e605a452a54ad854a09baa55c4ff0e5a04faa54c2cd061d1e2e3c58136a94f13ac98d8136a3c70bb48f154a5891a122c51c54a385c201140248202a9433ecc6f581a91fe1527e72a83c91ffd5276036806f26e1526e1d485610bf952661ca839b087618b433785fca92f133c99e5495a15244f28c1d0d314ab460c1614a4b94aa11fc525549389d614227f1c20f04163f8a80dc2132035524625883f0a18b0b34862548f89162a5a7bdc48b15d5395e72b81e91ef5523617b884ca9170bdc98e4f3389d60bb498e4eef9e6637bc0898eeea2233fbc6f581191dd11ac629e85330d61199643b90a9039a0c0c88846578cae1992a44c3b70162447aa43ccbb218e4ee230dc4e109fa44b437e90f722720a9430d8718a85b1384a16548585ee312210ac22903920852a41c2fd29030b7c18d546f89c244e4380544f847603a49fe93cd034251ba9fec23b05a203a49a493fd04a94f3617d80f9279948ee16c8781215a307491d809d289d51fe074848701f64edc624547d8efe1ef416880e91a3e096426586470e014f369e69348a8f7103c6655479830a3302a3bc23b28a946c607c91b0a69b0bcc9a654758ac605d2320d0c10c821322a39c151003a005408582968cbf17dc32f86fea8e308ec13ec2f304f94a4e94986c2a21301cc88453c785ea4f1aa09c30328254a0e94190e12326333c93b83e0a8df0bd427880f927574eac09b546d8d36042aa35c2df151d51a61098fbaa8cf13e46655465892a1b62a31c2c70621516e346945aa8c31054264545f8d1a1054237545d8d1a1a5c96d545b8d2e4ce28a8c59122a151669a4867b269b1e3c3e2934ca8af0bcc17d8b6ea8ab072416787a6a69b08ec9a654538a4e158c9d453a785f64e9a0f6c7a90f4e09440f6545181be13229b1c5b726c5513e2e881fea5130bc4944544d81c610ea8eac48723a91e1e11d8786a5834b0468f544b86021ca418d541185fe0b74a0853e185f64f82910c4ad24414f4e17793d2a893437491d5447a15221dc888544585ba17c439c84e121ed510e163943aa78f13b49e3542ba31e11ca85cd0b92166038ca155441a70e))))) (q (q (q (ReplayFast.packedGroup 6 0x161c17094f70162479478a92210e7e13fc04b816283eb15649a84163886619bc32e81d0812f0ca41cd91a680f30b842e885e30bda07d4013836480e701cc31193e300e6189403c81c31ad2058c04b84ff027e086c12183ef07da030c05a86090c2e18942ff94ab05b61cfc17e80cd013e0b0c88b84c122ce0c9c26883ad04e211eca61882d08dd09c612f948d1215097e17d81d682c701cc06980790c4a07140b18d690386537c27f813f0c2e38e431182db062e097c0598271065221e4a8f4271905e464499184bd2a3d097e00d81272a3d075e27492bd0a0d04d622e952880f313fc03c813e812b11ec1d894a480f30b6c039862500f2025406180bf07da544204ac079062e0b6c03986170c4a188c2ff94ab01a638e409a832919620d6c1ab938109a2075c04a83b283af13ac23d85072a12207c08590a910ee4dc4aa041358c2e38e41d68327012b011466c91fb0032049c88b856b1aa901e618b873f00e6185c31285ff2956025403c80b508864e0420b409599624e0404a94a509a202be27591270a0e28a4a4a881e80f301cc30b80d31c720c5c16d8623105e04d405580af23224c8c25d84bd09f20b0c8c18243257e043403c413580e6185c0698e39013a0c5c39f82db0c1e189427f84d12a7a065c9c094a509d6141c4108781116204d4871882f013a3e74a914135894613e41f984c7098a0ef488b918321a6450c6aa4095a236211c9b840739e3e0f6403985d1004e189c04a80bf0186031405a873f0e720b6c12f94ab062e04d42f081d7222e09c42e49381038602d420bd4a5273509c6194814d29d904d62e880270a5e134409a85c906ce09c488d846d26e104d665881351ad252f2138d0fd29de09c21f5ce07070238721ecd50f00e617440138627012a02fc06180c50e7e1ce416d825f2956033418b83d90bc214740eb8327068a460a1ecd50f076202d42688135038609c69c08245a94a4c7209ac52f0ba2009c0cb910b1ad2090c6ae85fc80e701cc04a80cd1f5101ce31680730b0e0ca404a80b50e7e1ce416d94ab026a16fc2da83570f4254948d586c905b60c5c147824504e212341ec8d830f1a1e0464e8cbb177d0f662408bcc84e312342408aa6848b13449d641358c5a01cc2c3809501860d9c1f58329017e02d439f873905b6097ca5580cd048a52cc2db918904e2058c010841710b203c41ec951d09d2134409a8ccb0f1a1dfc64e94dd291e02945ce8489177d0f66268931a84e309a4133843129b25302122c329299501ce04a949100e6033490a40738c5a0b6c12f80730b7e16b42da83ab064e3364a92884480e7025406680950186031416d825f013e0c5c03984f9253e0fc490d924880e7543c18b82db012a030c04f90d3292218b405f80c50e7e097ca5582450b5e01cc0dd816304c3099419690d480e706d48858243058609a413386c900e5091605a82db1082098468680db001609149e54261a98613440ccd3712759025616d825f07ea54b4069831704e217443138027012a0edc05580af0bc217ac1ec8d4906ca0ecc425822110c5025613885d1004e189c18b80d32a5a3c5491083f50e7e1ce416d825f295614bca9e826106ae49cc0cc809503850666268953d0a5e54b42e8802721a602741fa83292a12551c0cc810b27024dc44fe82d5025e51245254261aa5a3c5491091d704c109c606982db07ea18b42c3832904be1cfc9108f152a5a0c5c13885b72a4a4fb42df8ab306920982559c0d305b60fd431685870652097c39c873f24423c54a96831704e216dca9285bf013a52ac1db91db1a921394a6184d115653e76071812a97c73f8c80d8fb69567141c4108781025e327416a8ab715664e9c554442385ae1bd2138c62d239a3a9c130c433086a49cc13081272a75097e27f8f9d17c6468c09f8627038a058c6b481c329be174401380bf0186031416d87390e7e09c4194859521fa53949308021082603ac066885904d6117467292ed04be108c88286ef293109c6a6f950f2a22128c27c840f17d614bc13851a39e3e2f8c2e880270c4e3e7405f80c3018a02d423d94ab09fe0b6c39c873f234632c49c0939b89a24c7627594e305f64c728d1d5112346543425151a3aa1e5244a849511094613e42078beb213653342fe80210cde03b4a6d4be3a95613fc31686d72a0a18b436b8f9d017e030c27f82db234616bca5985bf0b6e128c27c840f0eea549413891a110b200849f68be284e31dd4a48909b07e215041db865d29b609c4a6051a385b618b436b8f9d017e030c27f91a306520fac1cd91a109465404a84852d27ba03b401051a39f3a03343168f9d0186027ca8782db062e434c2689491018a030c42086d7017e02d423d94ab09fe54248d1939b0a7a0cac7d68d0d0d56483c9d6539baa12134423d802101da4f74a9285c12356124c364911b2759468e2d685850946446c27c810923753e76a5584ff07ea3c54a9680d32736189c36b839b23464684a8284f91a92216416d831723b6131c1de90d329aa091c7ce539b89fe4e6ca81c73f027d4e6e31683f50652034ca9684ff2a92537c0e18d69038a01dc2ca8163027e174401382db062e097c04a939b0041025604a93252a060b0aaa4c4ff027e0fd427f862d0ba2009c19480d32a5a11eca5582db0e720c5ca8490d32a8e02ac0578beb00420d6c2515547aa5a) (ReplayFast.packedGroup 6 0x34e60708bec9a0f03845f69145036a34748a28d0710d2164c1be857300ae06746958cd72369341e1be857300ae06746d58d0e99fb1bb437585930d5531c637686eb27252f761c08bf8902b33e467088151afa355c1f68c5a9073151c6c047678ece21a402a8cf517ba20e46834bdd8a8e2f74684858b1a0a34e467c48398862109c638811919f51d9e4348055106645343b38d050b1a481c67a476799fa313441c876700aa020c01280cd1845119e2d1846721d547f66af83771ae947ee1c18d74a3f321bc6ce518990d216346ce81d900aa30bc67f517b8dde1bb4194943299af1ae466b8d7ea2d70e3c68b5145a2d6343c43491450b5e34728b5c0e1038603845f6916b1a260dc46768cc9033a45ec4378d24a2f71894697516b8dde1bb40a58329228a34742ae9432a28b03842cc81c29a9b109c68c482987920cd2223c6871a550386414914501c2111c6a6859110d215c62b88d3b070235c26a6cd4d088f48648bd40e1a312451441481b301c235348c184bb098211e421384291a560ab415d826b056a0a346648c8d1a2631d413c844701d22c2a6a6d16b1a2503868c4882906d212ec260806b01c211cc9178c2b819e54b22b8c385071634da070d189228a20a40d9819d00d60ca401e82bf098a0aec260814b01a2033c04d802101c210a48d38d4d199a33c46158c530ae2477a8d3c3811a2d4626414836903660ad415d9189108e0a3c8fe8d19105245148d1c38b1a2d1af635e8d2aa31345148bd8828a307460c1ba83811a65460e6ab836f1a6d45ee68983751a2d45ae1bc8d18a28b06e468e48298372347406781b3105233b43ed8cc919c2313a6bfc6bd1a3120a66768833036606e40ce88291a3921a637786ed02960c9c2b4854090531bbc26282c1097612cc0a58829065216a42b4915110d1335e2138d288b5333242d48d0e905320a46bf8d131a1e152466b8d169aff1bbc376814b064e15a42a0858b10d321a469586bd0b4d21a668c8d2b084e2f7469448299a2634944378cc8880f0f0c2a78d7f080d056e2c0819f10d220a40ad4e4383ca45220bfc05b034e082c0bf47b383ca390a11bc7b3046d450e2b288b0a2671cfc9fa435580c2111c1aa400186d60f0c2a7835100020cd20bfc57502fd449e15b942098ef31dc899934090b30bbc2678858a1030b8c26e92e4a0df03e49db913c98cb0edc6324fb780ce47ba0c0c27303011e7e7db907b20be0dfc840423180c6083440a879f04613ede8938fb720dd449e1a583731f8543ae02a81a5010543562c0916aa15f40c480dc36d204d3f8e1bf837320bd3f0e834836d20f53ede1b5908c9f3b07947fd4f7da15a331a71cd26d25b138ce26c84329ad305547ba4d5d8f024df26a5c4bf096210ca64ac4f3255930fe25b8518985b37fc7c681a11f8530a62748c3e832f01a40cb4ab390961a6c8794a5985ba4a5a52ac4bf22c9292e246850a93fb03e417994a69163136424890ae84070b840af82028a07135c28190ef2165223e4108781215a3074663809d281521e69be91c3026d218e68f91c3189121661668c770f4338cc41347698bde16d232fc2df0e721c0a2f0c73528d517262d7862c8b6b1cc4a16457f8bea19ac382456b85f64ada20bc4e708fe141a1f7c2d102590f6617d813a86cb54541fa435b85f231121acc05d192909c6165950a84cb0b9432f426185a24cb2122c2bd004e1744155820084374f0461640ff80b203fa0fac4f926150666278931882c70bd48bd40af86d63df204bc06d23010256031857e80f30b2c9c3407380e653ec78f807300f218946a582e10c4653dc304860f0c2e17fca5584ff0e7e025405884d1012e030c18b8163270202bc23d90eb294902be27580af0a0e446c40f88210ce621dca99870914b1058e3128d4b0c1e185c3118cb124464afc41790e3241e058c9a283b11d2e099461441638c12183c0b1876902d619bc6144163802e1974350937523f2128a04bc0a9015a352c17081972702025c23d8163294a55149689261067e52e42a040978bfe352c0cb938109d6134405480ad013a0b8418b850710421e0445892d124c202bc88d937104c2041435540959a96034c05a83ed08864e0404a939a80f313fc09f807300f2025c3138199019a4aa20ccc079019a01e4061809700e60b8431394f703ea02fc0ff820102d20adc0cc83290b0e09120ccc73f00e6025c313929909a20b8410082b7062e07fc03c80c3018a210405f80b52956086c13883270656007c1d5935d08f6042c0cc4271812e16b4039816905c2189ca7b81f500f202fc0618245804209140e84261a2364dc431e93c4848b0b84a5c421ba92213440b4884105c253dc0fa85c10b0a0a3c10d847b04c1086e0fa85c126364eb40789144812f01e426880cd012d058e23d83b32949025e039862d0ba2009c6a580bf0186031405a873f05c2541c18b809702c64e04275821b064e0ca444783ad294a522a10dc07327020c5c31685d1004e352c39f82e129564984010821b048a0d64a5c92da84374984170950f230629548e2826708624e6c1d694a482c70b846588197236e4bc4a87853314aa4cfa04bc07305c205a40fd82b701da099a03cc07305c20fd4a9680d306520c5c05680a900f218b4a7b858703ea54940e880970cba346a04bc3f5065201cca9680d3062e02b405480790c5a)) (q (ReplayFast.packedGroup 6 0x2fc466185630ace2f6c6af8be90ade10945f244438886168a2b3c3291a2e014c37786ed0296330c2b18d5f0a8215b42c68c3d1a0a338c212c1a70849148619486ef0dda052c6a18d470ac616342a0444380d600f402984428a3f2fb42e8832900a61bbc37684b30982052c316858d0a82159c219806b096613041ce91ef0875110e1ce808e8803174492141678d7e34a2057d16121d500160d28055240a43aa001c6ef0dd253c2000cd171a1e001402380530dde1bb40a58853000615742c18541001e449431082bf055a189410080af0786342c0008c6b0886059c0658c0e815f340c41f844319be06940658c048007343c029800307860f140578d99198630d2057c8531a1e000c1e288288007214c029859f0006330c61a85210fbe304a001c59f10a6343c002804700a622b46cc8cff186a0004630844319b606940658c008003153c02e8401015e1fe43fb8003107a43d48a6876f000202ec28f82290bb922b6429859f10530d2c26284bb07e61f7e002805308861f7c4148cc50362032c5f24829800a06a40d380cb17d11f7e61181a7183d14861a584c5097614822cfcced115a343c511885317ba011c02986330b3e466c35b809d057e0ab410086ed0dd63664630854f1052079c22187df1546336c8a690d5087e19e49048da08b3f167c68e48ad90a6188c456459f8ae615242cf48ad90a6014c4568ce91a1600140d38d1c944701746a248ad8696228e26284bb0f2d20fe1a584c52a711e5e22183f2800b001468743318b06543a0c0c6252a1d00ce2dd85ad115a1502002cbdd008e014c37786ed02960014019855d1816345a019c18101c612cc26087970302011c19880050a9e06040198bdd0696011c02986ed029635d41e18a33113e0cd41d687e3007a20fc0b881d923b235546ce40058302011c0028d7917f20cc46ba40058302038c9c5818101c62f7402384b3098210ec19884bb098a0d2c1f8814b09761bb426286ef00a6011c1a585671446228c1f98443000a1284514400580a60ad437582bb000a292452b86730d0e0a3c5134a2991363552511c4931136150430783f091471adc2b3834b00a61bbc26286ed09760ad437582bb000a19cc51488a3149a19ec511828f1483459c1f84a298ce61bbc37682b50dd60aec33c867d116a28a41478333a2ce543a002c567008e014c37786e90666330c2fe81d9148200146214a418dda1bac3648cfd0d5633fc66d858b23f10cce3758d990d92413a198c573247d06065ee804700a612cc37584c118ea49942198d17066200c41e28a33113e291419984a109261f7c5208a3f0fb619e45fa81810ae610925fac6ef0dda052c2ae8c0883031bac6d08cfd0d5e060466d43319a2e014c63a9265098212cc2198bdd008e1bb43758bf51806324c2e883c31466291419884a1092643d45208a3f106a19e464b8da31b4248243164c978ae648c2649c0531a42330c6134c038a92154c6cf4bf580a649941a58c93192e2fd46018cc30aa636a264bc55d008e014c25d82b50dd60aec26083a7239e28f45ef8479052228d451080fb0d0e325a601c04700a62fd46618c031809324e2ae804700a61bbc376814b18170f0c519889f181316b42a04c0380ae00ac92a4829806220a25fcc6271b112fd60238bdb187200ac31091e91879214e1a5950e907316ec87d45a38b46130425984328b47014c932938a82cf33a40d28d0a808f0da42d18047222a059c41c837706e234da41ccbf906d62fc20b3c5a306d2011c88a816717ea34cc1c18d56808f300c41c8053008e15740b880b110a5300e41c8053055a0aec429941d17ba09ac2d18167084e344c6018bf906e62ff2601c37706f635c25eec05310a6330c26284b307b5214e02984c50966214c66c83dc90a7131425985f307bd20e641c85a302ce47f4600483982ce168c8aa8bf906fa355a2d1c5a300ca12ec0b384c507e520568c18d3f06d635d22d1c36900a645b20dac1b50b46356c1b58d708b470dfc1b68d56836b34cc69b83731a75059e1b48167036a146e02991a482cf059c070851b1a7e03840a585691abe336c0298cd919fe06948c4451b82ce0e3c1c8851b102a168c0d48d37029615a46af8cd4902b343c66b84bb0652052c25986ef098a0b042b491511b09168e0a58d370ad2357c66a88690ada168402a88330fb60d2c40a451b82ce34dc6a68838836b059c070836900a630045f88cd9222a06d42a285f3180906d60a5816717e215a46af8be509760ca425986ef098a0b048a88c0b01c230045fc88690ada014c7bb824f07162ff42138c090d7218d43298853106a16840d38be882cf059c1c0838906d2014c8d28bf882cf014c07091fb18020da48d240e1829615748bd405381c245140da80531a0e165443481670a3647ec600451b87122f720b3cbf11a7e0e3c69b40539a2e34e48a281b5033a052c28d8d7d1a0e16546af88690a86059c0b28dab00a6168c41a90f51b02343a029cd3f192600ac1e18053180536ae0ce918f1a3a343c91f8c749a0f341c6894d8180563c6a6becd7d0ac634826becd07228a052c6898d5f8dde1bb419495268a3734e46839145036a1bbc376814b0ada21a428d8d7d1abe366419485630a8135f66838d390ada21a40a5851b0dde1bb42b78d210ac615041948d670c4635b228dcd0f0a36298601583c314c1) (q (ReplayFast.packedGroup 6 0x46c2b784a10886046c2b785a9092612742ee4637896a12cc31b45dd8a9e1e342ee4637a6820c3c4a382eb217a240a2eec9bd003e005c193810b2a6a4e9c07d8f4f12d21cb44f245a9893a275a2b7c11b08f6135c2b785a38a9e15d641084768adf046c26b8575104215ba2bac4d7023615bc40f90a9064e1e0460e809d215a331c2e883e302360366194849301b2267c2ba882e8b3f001c08d84d706520cac19384710ace110c2b7881f104242a43c090ad183a331c04e85d107c6124c06c899f095a0fcc2bac0b51a4515be23d84768acf127408d4443934a137c221447789d6141a08dc07d064e0ca41d485bb08ee159c42f87790b320eac03d89d70ade038c9be811b02461e24078848710ea26f485993370c8e12b49f7456f86520c9c1968439086a191c25686c10d8a19cc243846f1379159e193851a8a3f144428a90c088ef0c9c275851f064e0ca41d485bb08ee135c2838521891a12044e2447789ae141c23b85208a9f0b642a2c781215a150e9a38c1c8a430c9c19483a90b760cac9ae848d0c2627c223bc3270a3621ec204c32b065a4654a13935c800f10244c3800709ae0ca419684770a42142c28484e509ce13a44c2899908de1a4c246898c8a43001c193851f9042146e3c090ad1c4e4df223bc47705b20c9c3c090ad183a331c04e93470ba20f8c4bf44778f1a001c193832d08ee080e101843288ef0ca4a48882f0c2602d46c1899888e30f141e18c1488cf4374663440b8c260fc2204c00700fb0c9c19684d900fa080e21a817b8c8e038c91b407d864e0cb4719400780fa001c26c80d90f1a04f4a9a895881b30c9c1968781215a4df485980e30c8e10ea03ec007087e11ec233897f08e2135c37289870a0e20843c090ad26fa307465d90b3198e038c016809d0782028446485d10792175c2e987cb081610243238885063a007c00b800f064e006c2518d1f0d6e2454329820322ba214444d91b7011e1d1c03e8744800f11ec233897f08e2221426b86e5063a007c00b800f064e006c4c28491130e141c4108781215a4df460e8cbb2166331c071802d013a0f0405088c90c8e17441e485d70ba61f2c31b80d90f72200c0038d1f122a080c8ae889b236e023c03ec07d02f6378a238c4ef130a1244238446788ce110c26d847189d6261a233c4d7064e110c26d8987111e141a221c32b064e4c8c1ee85d1084b027460a440786560c9c19684df086645941ee86470ba202749b6435d89022612199cfbd1fd10cc61948327071a0dec82a423581a239e47c381e3201d07e6a598894815f1b1c2af86fb230d014e1e287e48097079c6174047a22a02c466c403386d61f8467540058b22206a000c0011a2d000e34b846e80030004029804b098a12ec0018005074631a40474005800221a400285910b16543a002c0050b32000443480531eee011c25d84c1223a00cc05781a7149228e41ae846e834f35fc35e8d92815f00040028869015e02542ca950e82ff0b648648cc6815f001400088690b1e02560128cec80670014000886902fe00cc057817f000a00042b4814b012a34146af8024806716342c78025006505fe0028d190d7a014c0008f770b3244740018569064e011c376814b147202bc1cc8d55012902be2ff8c2b000502566b38dad08823642019ccf51a12110467d4025834e3322002c003000200141d28d1c800b0004001800500a6012c26284bb1032023a002c0010732146a001cbed0006000443480050b2a344a002c003015e014c6908cc31a260004434856d008e16340bf8ced1a4a0014664400386961bbc00083270dda15a41998ced008e00044348003046a02bc2b68053004a160c6cc8cdb198606940bf9158804b3324057800110d215a40298cd9008e1bbc376814b034a21bc6d38d9d198616140fc8dad004a025401985f3222908d61a58331180107e6611886f1879000e5f68cc9000216640018057069602bc023823503f24d943b341f980ae011c0fc90ea846b014c0bf8cc31a4107e6023847682ff009461340e188e21aba057c5d1000221a405780e10b1a18b2057c00110d20cc40008569064e1bb40a58d550c59015602a81a5185d000e03d94a08003052c22180af1abe150c00180e10002345c023817f14c234fa0bfc443015e014c65882070006000468b8bdd008e1ba43758d0f19da360487a88350fc61ed41e1802b036208d45228a430b4e101c2468858815f000c22180e10002345c02380af0a8a07e46788ccd02fe0154629882507da351a0fccd170006011c000844301c202bc6c090f5106a344466281b10b5102be69f8cff19b600ac2a783c3015e0cd20d4c1a90aea119a001cd21084a110c07083290002345c5ee804700a61bb40a58cc30ac6000c96d8d5f0b1a343c1e28c35187a308c60f854903f110962218bdd00a60afc15a814b0a3e350c29085630bfe357c6788425043e33341068a128a3f110c070832900022f7402386ed029600ac28f8d990ac6000c96d8d5f19fe15b42c68cdb1b3a001610680048a3f000401584431a2e011c2a4914721ea20d42128d2123fe159a212c42508860384000814b19fe340c0d485631abe3312212c44301c20ca40008bdd0dda052c0d881a51b32336c001859525b50006000842501c2543c3128d6c884b1094221c0011a25109668b80530296147c68e8443180a) (ReplayFast.packedGroup 6 0x80e1018329064e08d41b990ae846b08d41948327204908d6101836d06fe08d23bac00713bd1d8e193832d1d3d1d1e2a88e428d83137435ec4f30a31080e193820320520dac81c45dd81a207fa2d4c1e31d050d562be83548acf53cc1bd8391070e416228fc36d06f23822250c2db271d110e27a8774800f001c02a81b588860ca4195832d036a01f428b850f0a260dac6b58d6d099106d61948327036a1d8c25041b586520c9c0da44a186520c9c28f879e88870ca41958327065a0cc43cf85150a2206d43b184c886630c9c28b850f0a26354c6a790c083eb078c0ad4055800e0ca4193805503ea08d41bf9024846b0ca481841f5800e0c9c1b9901a80ab001c02a81f5046a0ca46fb423587020dac19490350ace40da101c329206507d602a8331000e0ca40fa820320ea0dc41b78e17210e06e40db8f871fb2403c067823502b63b1a101c00706520c9c10180d1063a4c5422183711c3603349b54443813a30743c48875198e174485986470662135c194800f06560c9c00d907b0dae275c3ee892922ca3084059431d87124dca101c331000e14e4299852b065214f422182030f1221d466388170ba20f248c58e6f06e20dbc0ff8db3037239ea101c4430662135c29c85330a5614f49be8cbb01c6462c68f892902be0b8486182b704cd07d60ce800706520c9c28588210f0242b42ee937d183a42cc663802d013a154c2e883e306721f9c3aa81591f0e501c48d815f119a079c8038ded06de06e48084055864e0154834832920aa001c0fa80d1019a38141be936b20c507d619380551a6a34dc834832920aa4184198819d000e14e4299852b063a005c007853d1cca07d4702805706fa418c36b86250c4e419c7ff90650af2170c02581e71f9a3e5c7c381ff028615440ac918b11be1e542858747104219249af41f5864e0154834800706d214cc00b832b019e07d4311836483eb0c9c02a8fff019e3994834833120ca079c0fa850b10421e0485690b30c8e4df40718327094107d616c84d703ea080ca0489d689430ca4196882f087507d629c85330a5614f48c592a9125101560038329064e128482b805520b20e3c70180cf06520c9c82f8d311a6607d202ac4a1064e0ca482f85671c06189c312905d00aa03342d44055864e0ca482d8ffd1a6234cc00b800f1cc60f8c1e381e700aa23347708fca8b531284194832726d6417a250c331033a001c193837706ea1284706907101a206dc0678e6d1faa401475f858123bd128600384a106ea0ddc19483270b5220747048815019e07d6003836906520cac41781f5027e1cfc25145a9800e0ddc26b83290c4a189c2b385a90c6f03341fa45a9864e382c00f8017001e006c1f18db1078e268406980c5016a523447d45678652146e067936a89430c9c8144331800e0da400b800f011e001c19483270662128425a8e0306e6381225ac37f06da383a250c3690a6614ac19483270942385c7028e1b1c1e0dbc25a44a186d214cc29583290a360dac1c08e111c2a1284709451b86d214cc2958329064e38347038e0306ea12847044331800e0da4299852b06520c9c2b3851b10420cc4285838306ee0e3c82f905709424162198c3870661146e00383270f0242b428d8c1d198e02742e883e30102227a2b3c007010222a228dc00706d214cc2958329064e153c2ee833120d241541be9061096b4c54250c6d70b81119e233937c8813090c17092d284071c9439f89e512d20bbca20411baa6e32ea06cc2db226501f628b850f0a26361c6c490c0800f001c2b380d90236279403e80070652007c00b800f064e006c10184b3096a137c4d084a10812275c2dd83a888131af42ee887b01b2001c94689470a364d5420489bc89431af4007801f0036005c06c84df1342177443d84b50966046c4f2807d000e12842d48493251a26f44a393550a371b04481420381b2046c4f28007040612842d48493274e26f208dc4fd002e046c4398315183a027404f800701b2146c25085a9023621cc18a8c1d013a1ed424986eb0c6e43023dac32b064e1ac626f83dc82370cac1938cc70ba24594375811b0d62345486046b181b2001c28d84a10b52124c31bc6bd001e007c00d801701b226842ee87d5281224a44de811b05b214e4299852b0a7a1ac43da878910ea205c8c5810b0c6e03ec4b4872d1eb51ed635e800f003e006c00b80d9134217743ea940912520b6429c85330a5614f465d918b0c6e25a4180872d0e2d1ac625a89bd0dd61ac4360890305b2135c900896905ee218c62489290f1a1dbe16d876784863272360c4d70a7214cc295853d0ece21cc18a8cbb1a3e1b023b3c5390a6614ac29e88170fba1b068c590bd1251146e10184ad0a35080e193832d04051afe32392368a37001c194832b064e1afa203c0cf075501f603e80d9000e124c24e851a80fb036403e84070a3713bc4de440789ca0ca400f8017065a11bc99b84f113ca1a9c08440d98236146c06c86c10a1611ec20346c18a360364193888e8a371af428d88210bbb1e048568c1d0792331a28dc11b09ae524a06cc11b09ae03642ee850909ca1b0206cc007064e207c41090a901b2146a360c329065a142c284847b09ce13a44cf8c1113711afe63e83aa8d7b046c19390268d5f0ca419393668bbb292c4d6459f81c64df22b7c51720d1046e003859f0ace)))) (q (q (ReplayFast.packedGroup 6 0x1ee6003873f00361e7e2de86308dab080c31bc2dd27e9001e03e801f0c6e102c00d83290fc2001c274848d09a2141c40f90a907ea02d46c14637a88a080a29cc723226114ae17d8c488a3b133c211435da4be0d740d6819f1f81144e39f85bb0dc10d9606282208407080c00d8329064e0d9428e44078b7618c21b2c01b065218da101c07d003614e4299852b0652005c195840707e252441b284fd09f202d4289879f0bfa189c16f87010daa080c464897f13324fa46c146d58daa128a3cfc07d003e101c2688533002e0cac00d8365016a0ca41f884f909fa18bc39f879f0946080a3cfc99905f626144c6847f10991d8e0f481e32025101e194801b07ea02d419583f109fa13949ae840708f601f400f84d100ab141c40f90a91b060152289c01b0a7214ac318862d0e7217f2203c01b06520fd4193840688af1d5c37b444380023e1c0f28cf886630afc4c341b586ea0e3c701407d8036110a02acd23139d006e00d8055003e115c3dc87628037006c02a89ac803701f40da84d7003626ca0dac4d500fb184c03e897b00aa007c0da88c525461e7a0dac055003e1dfc8548d83016a0cc203ec1b500f90cc6194832b22c506d630981b48037015400f87630a1e144c00b800f00361ba495190c10166027a0dac055003e1d8c2ff81b5066212744cc897f078a0b2c9759391025d1abe36786328a433dac7ba81a51bb10d767d981a31fe10c4e177807880fb015400f807d0ec501562688055062617fc17d8d3c80ab0c4c02a85ff0a420d744bf820305f611ec4cf435d8a420c4c27485ff065213341fe82fb25d6075c43f847b0f2204e409b80b501e24d141ae4521862613a402a85ff06520cac97582fb10fe1e4409c80b507e613e429081d7099a240a290c47b10721482189c6af08160c4c456897a8d5f1abc205831312f601544dc84cd0c2e242c17b88b50c4216ec4f8848d123625d605a884c92370ca441792f3000d22d6194832b064e0ea423d884d294e02d407d83f309f2273a357c40b133201544dc83fd062625ec35788ad8e72001a357c6af064e25d4068862112351abe1948327115a189423bd06920f60dc470d4313881601544dc8329064e26f4312831313320ff481d902706de40c2189c40b00aa26e44de86250626102c30b86af121608b445a4313881611dc4cc86af062511de194832707fa40447ff836f200d0c4e2668329064e27141d4847b06261f643e88476938b005c007899907fa023c45649bd881601544dc84cd064e13ac4de83fd1332185c357890b116a08b44e28621203a0f0c80249c586520c9c1d4847b2a26141a4dec617202e0ca483d832720d2102c02a89b9099a242c11688b50d5e26647e1897506e23ccc70d820b036e3f824c9c2db1f5520560f28e468d632054130405588ae015420585ff06560c9c00384e909a234f4284829910421e04097809d0d610156195832700aa45924aec0b52539015626886210c46115c20585ff06520c9c02a89f705f6075c23d8fe321f6264a02ac4ff00a923164628cbb12b926b609e801e934b178409f499f89a2075a4c3c00103f925d6194832720d241ec1b7908e92d34c4c988495985fe5202171c2e325c5251e16a81e7025d001e00389f692530b7c391831a923720948484915891a141a481cc49133d23ee3c0826091bf42ac9b048d985b60c6a456c329064e22b498a836f119b0df470248ad86520c9c82a831d20ed22a6184813e90df120407d94a6907f1c7c9a547e1800e27aa3c3c2a9271d1dd617b886288170ca419584fd08151c1e0008f948dff03bc21d453d85ca17c437f445789c61f82229c08102450e86091877b0fae0c3a00fc01f027d0cb639c85f125e5007e1d089df288a236400f890303920e844ef82df065a24a416887390cbe4e3c18d89a513ca0b9c17e8cbb0dce1e1c4a343a18de21dd2126d0d725d5007e00f89e508ae007c08889e4803f0bfc456801f09e20bec196892910de0c6c15382df13be135c43c886301e203e44de83a1128d007e3ba89d7115a1c1c37382ff065a24a4168886f0a66007c29e86e905be3eac4a3824d0d5a114c11d82f50cf6320416193f928f9114e00f800f01dd0cb616d832d115220fc4f288cd08a6275c97d93c8919b20fc4f282db10de240c17b88ad1f56251c27880f910f2204c4ef48ad800e1ce44ef483f85b60c0418d84578e461dd2229c2ff107e0c6a196c327065a001c4ef86e90bc2138440993e30cda1c8c4eb84330ba22fbc4f2832b065a132462f93a7128e26f412182fd08a6115c148486f81c621ba403c80726c1227e163920090b30bbc42c486f81d221bc494489b859a4802437c86f0ee9223e33492cc910b0b6c966486f864e0cb433684e1087521a6309862e90b30b1ca1c943a84fb08ec33e827c90a719ec0bc8fc690a33dfc7b981a51bbd20fe39a87749053431c0964825a0d20f2473f481d8486206617e828c902b43c428547b9836a12743dc47e581e214323b1c4d90ec51f86195832726011d8e3b184f50886189428c4173837205ca3efc4dd09ee1c8428c476386520c9c1d482030ec604f44ac476386520cac27a83f3059602d427a820306520c9c19680cd22260bb44bf84d50ec61dfc8549535026645e44c24763825a038c3b147b9800e264a3dad00b1ef207a4729479f800e25d211ac2ff22a5) (ReplayFast.packedGroup 6 0x207c43b8053057e0ad41ad8709044e2842029c6eb030200a404a85990002014c0e08a3d0dd228ec002847b1a5e0afc15680cd03f6280448182d70ba2019409ac517146d019626784e908ad014e0c08029012a00142cc8d2f00020afc37682ad0dd20aec03281bd23de099c50e82530da619c42af81fd1402032c4814029830216640008029038a014a070cd290d7234aa014c0050052246a029c0050052228c002950f005300a42ca884b05760ad409a845b052243f415f88f680530aec425845b056a165409a82910c2e43f2002c1810dde00a40a6805301c2069c0b380050ae10386070819d00a600a40c0859903520a0c36f8ab3033a131425d8797033a131425d83fb018a4d62141c007029a1bbc26286ed097615946af8a408353014c00086ed055a1ba415d81a90aca10c46b041a99086000415d82ad04d22c9412980e30dd22eb43758baf01c200a40c084bb098206a41418cfd19961dfc9be4283856a210c25d86eb175e0aec260847305222e849ab8b5283273a841488192835306742cc8fb7294103860298029029a03846af8565108606040b3800105760ab4134859903521b7c59282530092130442584bb285506a60c08053005205340708d5f0aca059c68c8843108e05346af85610886169c41a879d191a045c6908bed02b206a2070c443000e06042a580290ae2210c37686ef029a014c07085650a82164c68c8d2b1a2611041a640e1800e06042a580290ae234640298843029a05dc2cc80010dde1bb415684bb0dd60aec260826901c215842a0856d0b26169423786df10662e8451c8baf164a4534276818d1a260d4c5a9844105ea0a0a070cd2100020aec15682690302152c01485711a32014c42180e11a26094c2b9918d009220cc8a68353231e3232070c00105760ab41348181005215c44218599164a1b7c33980e1066229ba070c6eb10862ca469781e50e7a1cfc5918b1109d20bbc9dd92d880a7210c014818100a6110c68785711a2603840d68cec8ae31bb425d86eb09821adc41681a681c3152c424918c80a7000465280291086060468780e119da06b468b80530353034461340e18b32000426284bb038a261a014c18101c200a468c839117d900a60c080e10ae226146768001194a2fb46648029035115c60c080950b32000407081c10ae228e43748a3b1a5e0ad415d86470d8e0a3c510873d0e7e28dc51584cf059a3a6499e45718302166400080e103821bac04a8a3d0dd228ec6bf81670c8e42cc86b8c9e888f10c4133918482cf059c68c40e1800206042cc81bd012a01ec15686e90576038407880671f6e099c047803f0ae228ec9428a1c81c3263400081810b3206f404a8d2f056a1ba437582bb051a038439e8843144228ec51e8447146e28ac3399519059a22043af93409087210c0c040e1856a0aec14680010b3206f404a84bb0dd6130407081a708e6111c52b8a2714921a1c6c9838b1b092636697873f061200040c08599037a025415682bb1332019c7db808f04ce263401f82530ae228724ccc0010b3206f404a84bb056a1bac15d84c1051a03840d38473145e295c9ab8a2681c312ec37584c118e20382223c6eb147a0ad415d828d144212ec2608473088e28d24c6c6ed09661ba426086710aca10d2421d1a31a31110e0008ca48303347469780010dde0afc26286ed055a12cc3748843133e26340c086d70c4e07f42d88ced03f22fb4221825308520f6c68b8999135a0e0c68749ad8dd228e451d8a010c9e07946d44999800232a465b8383078628ca221c001057e0ab40fe8a1d13f6110c1c183771332079465491cd195926666a191cd1ac516c600394b326c5060637486ed1a5e267c4c684b309822664a5d818083f326b45f641818dda1bbc2d88001057e0ab415a8625030205349e086270e7e07f467681f90b7226b45f041f9a96e07e24d6c001035632922d8c007296616c24ccc6e90dda34bc4cf898d09661304a5d8998933f000415682bb04d253a43688999933206068bd8180933314d4a97498d8da24fea129c001194a34a41298c74920700044818ca1184607a468148439a3a210c6974033806633d2421c4c5097618944214987a5ce32c22dcc19f199116c62d885b8930b00042a58547197925fe67f8cf906ea33d24bdc1ad033e336a49ccc5b06ea315a494ccdb19a20dd466a491b898a12ec63e490b898a12ec25984c10416318a221c4431af1240e000890b120632da485c1e503c630e2424c8491069240e0f38c1a8067331467c8d03006633c2464c001198a32840d08be8918b103c2488432916b001c18181cd048642f491c8127048a4fb4010949d284522b615b82a904cd222e0d681e3111520e600380ab299d1f8600385631a811ee60038051013d1b56005919c8a6714cc36a8e790786399a36ac3c707924182299d0891d060f14836440b85964d02195c24324d101f63e99360800f001c03e813e86531d7c9b04327859650ea141c23b050508c617e920e84071234358405589d232aa00fc3011251006e7589469203d005e17f90de801f425c7f2820d2041001e10182dd000e1cfc7d5807d003e102c00d8329002e003c195832709a213ac3dc8407011e08c41f883f509f202d449c8fe300a908c600b853304060b7439f8fab0daa442c0ec830900360ca470d907b202e424c7f081a50461)) (q (ReplayFast.packedGroup 6 0x52c0a6835d033a003400a808f074e16ec495848d1fdd28360a5814d06ba053c11488eb043a087c067862118591d5e5068a0b05b601ec3ab813d1422276c04684d1131e03a468f848b24f928463ab8a0f89ae4fcc6634757925a023409e84d71226249424584eb0eae331a506c14d029606ec505c8af09ae0b6c448813d114a347c275877f0f1242a443a913d2196224c12e88aa93a7274c492864f13b528062fd82e529ed27ee0d5819f1bcd27de00a801d021527c60a681512139184627a861093af003400e80ee84bb053400a801d02a20bf412e8818938b48eca0246cd8f0242b43664819829a054440c4999800a31923a5c68721691afe24f91ec8c231cf428c45678ace04f439e80e9121e127c4f582cb123e54d485487d30c220c9c4984611921e1d2c9a0890c8acf04f400e800d01de271435f856712e2135c9be84d90efe42a43088727246e25dc32382fb2732218c4b04611893e27ac30889610e96312417d89768acf0b4417689990e4e144428b93610b4e48043e984d70ace51ec4e3499985da0b4400a801d13ae127c4f589c7021654d407d88630f1a3b6426a8781090a26bc094898f013a26624f5c4d90d79275e176884309ae218c4eb89cb13cb13dc4efc4d9093e14624ebc4f3093246ca35fc9c5121e24b426c937d0efe42a4a9a891f0d7e4e624e7c7d526c1271624f801d001a03bc39984dd0cc230fc21b49bd8e6633ca45ac5bd287d1846a6889348b9f147c2e7801d001a03bc0a780150296042407c8ed51e2e04fc24f8f3f0232373c0688f2d03f638d40f184b08b9f007415c814f002a05442e782c3021203e418b8f448b9f005400e810901f232322d3c2d12881159e26884d713c21ccc4f942b9802a007415c81090ace03e46444567803a0ae4006851f01de31cc48642b98566053400a801d02a20ae228fc15102964da2263c535029a14fc0a8828d05260c1435544c39312244c327898e8977237445e864f11c112c607488bc85730a3412ed46d051d086e2ef821b0e3212b425c90f70552173a10dc2a5056243dc25885ce818f1a8c3894077830a446a037c125024e008419b932e80a3010405983db08623364134401785fe0b6c0e6821b002e0ae425e84c7048a099c02880770985005e00b82ff039a0b6c88b84bb21a618440e080cd22f9005e25d90bd05fe42ec0e682db218607ec0b480170b4e031c6b2401785b607340fd82ff097645742b1911721a607048be806f002d086e0e684bb05b60bfc10d91e1048a0b0a03bc07100ee087210dc2ff039a086c85082db09760974161815f29ee22d4066821d21e63b6a25ac56729ea12d428f8e028437073417f82db0976010491c821b0c460c6a0d7c9bd1fe206bc7ba49bda7e23e2c0d88dd8937306f41ae88888977131425d92e6936713e41ab9190935b4e849be499f996a04da4ccc4d9067643e424e84bf0869263617589878456521a4c2d34507ea03c42ff9196861b08ac186497f8902141a49cc78b0e2d24a6351869d0129246e2408c5c92170bbc3aed2b70eba0c9a47bc3572a5520a61658829064d228e3c090ad217121260718d5c8e2713ec389484385de20ce16384d7288120b626e91ec83ef1e04856937d217e1bd20f9c1f303ee0b0a321c5850c8602523cbd0e32329029e0f380a68127024c02080068f17162c87b85c501c11d2e34a8c788e13073462a90de8b1b17142c680948caf13c432b46d38efe21ac36646c789ae01e4363817e8d9b307466386c7813a1744677465785f642a443b8d830e1a02d42ff8cf68c3713cc912450589d61e2c2824007800e42c230cc00729ad182e00390e483a3001c0e845a7800e49822d2c00728dd1656003861a8ae3001c32b456d800e516a2a0c00728b9116e003920288af001c9554447800e3552221c0070c3111060038f6c87f7001c8e34353800e4b721a6c0072251086e003821a8513001c1444299800e31ea028c00700a10a0e0038d408503001c1404227800e4b6a0e0c0070c1506a60038d58834f001c99c4181800e4b420b9c00722e1059e0039166826b001c89c40e1800e1d2a04ac0070a810086003802080a700fc035839906ce2fac1a44029807a05ca002c00500a60604067916b17d9001609a8053005200140c085991a5e000415f86ed056a06f410e80e1012a059c6628c4b041e338c904845b1251059e2cc86ed02ce31341098d052412116c4bf41678dda082c485920908b624e204ac673030200a404a800508f634bc00082ad0dd21bac15d8a1b1432285c0b3844704d2282c32781a682cf06040b38052834f069c28b8a14834f133c2748c450a0e0a64a734167a34e343a070c2bf056a08740008599037a025423d86e90dd60aec14780e1084e3324676851702ce285450d8a19142e2834267928a82cf082c629838118b5038615a82bf043a00042cc81bd012a038450b8ced1992082c6274135830200a404a800508f616646978001057e0ab415a86e90dd60aec36686d3051e09a40de821d0e7e33246278ced0a2e082c50d8a19142a282c5068a0f099e0b4c63b4053805206042cc8001037a06040148095000a34bc09a86eb030200a404a8a3d0dd228ec002847b056a0aec26784e90a0e207c43b80530ce60a3c510928b191e28e424a8a3480a71bac0c08029012a28f4274800508f61ba451d84cf0a0e) (q (ReplayFast.packedGroup 6 0x19c4a1f813b0296189c7c78ff703ca413209dc2d7029a052c8118fe713f6083412686f2801f076c3788051004a0bfc17e83010a6a14b429f88b50d5a19c415a800f120a19ec828400f856a13c4296853f03b61bc445a867104a61b94028802505ce003c49588dd047651543c687c301f209ec105813a801f14fc18082fd0a6a22d4356814d0cf642640078625287d0ad60ed86e500a2009417f830105ce24c4472890905a608ec0e487b70f825092129c1db0de2014401282fd060222d429a852d0a7e1ab43389021029a3ee400a801d04f2042479b41a1804a0b9c0d041db83b6094a12ec14d029608a40bc81551ed1094e012830105fe2424472805104a608a4459825d0a7614fca1f80cf0b61097618082ff12120bf44a780f9003a005408482a51d1e173c12e425386020bf44a780f9003a00540848f2c83b7014401282ff04a622dc17e82ff11de23ac3738015003a042407c81db0f1a4f920edc2fd05fe23bc11d82cf05ce1efc3d381db1e59094e278802505fa094c15a8317121a252409e8cab12850c5e00e82fd002a042429f83010a6a1ab41738317125619ec07c8f42862f1b9c11d945528b2237215ac2530dce009417e82e7056a1784470947712590ad62f0894a84a713c401282e7029a21ec3c682530271097600e800d01de14b40a6853f029600641058ee31f8a12c4338865f01663dac0f18e4a84a702d4173870d062e006a028c02505fe0bf418082e704a6014447089f3125a252c0d0890680a3097401282ff05fa0c0417386e509d6014449888e5129e242416981c904761e9c3c6913c80a30ad4012805105fa0bfc4778015003a042407c8f4480a3097427582b5099e014435b802505fa0b9c0a08015003a0f6c38592eb0c6a15dc2ff86010982194408484c31106200c4378810898705342618fbb04f23ce2261c14d041a03e4795401b8bfe006c107820d1d55130615a825d099e014401282fd121a101c489848b13f90f6e12e802505fa21fc3c883db269224321edc8fb10f50ad618b802484bb01442b3802505fe0bf418082e711aa27844a188ff03422492129c5e100a1068611d86e728aa1e349a44055a6de1dfa028c051004a191c15287392851014601282ff05fa0c0425d8051299a015402885d106020bf417f84c50342193c49884f1251a3df443d41a1898a0b5c49583db13d9014618082fd05fe068417382b50566094c261805100aa13044e984c504ba24c432789ec898b2524327890c89831d046798cef1d4e13d4259c41907ad097626782d705fe097432783db920a07241ed425d84ba24aa1edc6e505ce0ad4159864f04761f3c4408c8f17d6270212ec4892515068626f84d913a606844f989e7125a252c48384e9059e00ca0d0c11b0341094e32386ff00a314fc29a86ad00aa1b9416b81a109a6176c827825312562524482823b03920142129c64f126219ec48641a1902a245a0b1c49d23d901564f989e7125a252c48382cf09e200ce0e48162804b0974019802503421ba437583db04a627cc4f380551259094e0d080250066097412943db803a0034077852d0a7e1ba4338892513a603a463f4253803a0034077852d0a7e1ba433886eb04a624ac4928931099e123417d8c5f294e2434078881884bb00940d08033000a14b429f86e90ce212cc260849d13ae10da028c7c7276500ce0d082ad287900960d082ad02a2052c012803306361b441344033804a068415686e902a2052c01994b3063609a413386270c8e038c0688903246e2382019c0250342131415684b30dd205340a8814b00320c6c13482670c4e10c412e803300a20f6c2dc89031836232c65b83c9195100ce29a852d0b8205340a58ca11192342c8e5839f0c4e00ca15cc1510296068a012d43f0342009415686e904bb05440a588af034709a40bd8266804b05340a5802519fe32840d18cc4804b05340a5802512f632ca0d0c1a1001a006400a814f02a20b7c161809f0cbe02ca0d0c1a10572097448a82db0a5a14fc3ab8671097621423abc5bd0b761d5a48ac14d029626e2428c31920a509760d0825d0571205632789a88eaf003400a808e8573053c00a81511b2e0b0a12ec31903421d5c068814b04ba205472c825d829607a40f38f8083431d5c15c89152966282c16d94b304ba21440a6814f143206840668a11043a23ac1148ffa90a314b429f8671029a052c44484bb10a10976a5982db04ba222450888bc84bb0b6ca59814d029e005400e8a0b143206840668a11043a097448688eb021203e450dc1791e4928660a6814b03d214820d0c14d029606840f28520834305340a58e491b5e068471d49fba04607947d8491586360ae60a7815106320b0c00a809f013a052c0a68be7296604f44578c1d0572229427584d70f0222ac41089148dff003400e84df06760f6c25f86fe8eaf009c3ab90d290a321444fd8fb9034237c2506cf8d1fe6078c730475785b60534006801502961d5c0ce831906ba283450c80cf01a2023c1b483a5073e007400680ef029a286c0aa84b11de63a1c7748ee302b63bd250dc14d02963e1c74d8f751dba3dac71e8f830416016c0168e8894330b6c3ab8319141a284616d814d0296284450bc521142737ac0d08fb2942305340a58521003a0034077814d02aa067c0d584b11b7928360a5814d117a04f44928a0d270a) (ReplayFast.packedGroup 6 0xa34117803318b22272341cc590d0506863ea86470f02068235bc64703c11a0e4da811b11c919fe087852d001a007429f85cf8ce203bc45844bb89ae0b2c0a5830f056a05fc03c87d503ce48ec25d459f85c20ae2087c10f0b3e1cac2e782cb02a2052c1769361056a1f54323878126fa038ca5692408b9f135c16582ed2402510448f432985960ca22cfc9c706170b2c900428d89ae43149cf81418c8e1f54424826c821f05042b38535029a005400e853f02a2043c35a851f054a042c146427585de0b2c26b830a84df05fc0f38078821f007400a81410ace09bc08782cb0296147c1708275138e25044e584d705d20c2e15a92a7105109d6165814d0296167c4f9894f11ca1b9426b82e901fa3d0c78b8f2504ea173c185822f006622ca2e7c7d30faa1f1c3c081dd248d167e17782cb02960c3c3e987d510ee1e04647894b117e05fc60e81e90e7a3e4a137c14d0d6d050616581410b3e173c177826f110e279c4e084ed10860c9c0bf82b50fa6153443b870d25b2170c341867f1e391ade4fb829284df173c177826f0eba271a137c5cf05de14fc29a86ab059605340a8814b09ae242c15a88290c8e193c071891f04de0a94a3945cf93e616e64f682cb139e135c0a58781215a4df485987dd01c6191c13689308b3f167c4e5894f08161f4c8548d8e8b3f0b2c0a8814b05de0c9c3e987d510ee1e04856859f256e271c0bf82b526fa307486585d10c8e038c04e891f04de33bc170899b014a23422cfc9c1191e25221d0c4f7074114763538472898f136424884f7098b1cac28c44c389ee4bfa260c7d3215221dc13c44b1859a4d821edc2cd100e1f721d0c72b18b10c5e275913c85a751ec3e942b5a72a0c3a13ccd8327b24baa12ec8bf18be239212bc4f3180d094e24889ea849b13ac2468209899e141a0f0c0e3116106862cf88b082fb084c1078fb48277103c24a920c823f098448b4051860e05340a78cc0806752cc007803300a202344aa4051823e22d40198051296650fc0ce814d011a03440678989027608ac47a822113e2185449b8c5f132904ee0a6814b1f66393c9e78ead012218840be8ff4823f22d40198051296650fc0a6814b011a0344067811f11ea08ac7d993cf1d5a084c3108ff4823f05340a7853f044230ec30a90d880a352cc04688c6806722d4a59807b287e1664007814d029e033c01988c111ba123c02886730596047c17382eb043a22da028c05102421ddc85493e50a1a239446a872b21fd01460a680f101f20a4c45f40338066068416480f1296600541b480cf00f605340a7801d02a2042c0848c3b00a20a3c339884708be1a9c17681e10456082409d89ec8413123c7f74051860a0b9c16480510456078648484f1133d014617382c900a227b4247877d061501461738050834300cc07894b3002a0da4067807b029a053c00e815112da123c0858109187623c40d0828f060a25dc0edd16f27c9068617b80f10ce6211c3538977027713c49f2879110fe4abc1fa4033a966034403d943f029a052c019829303b60534149859902960b2409d848f0342052c17680f9061e0e843eb80e30eb21b14323826d01d2243209dc14d0526052c0f04033a966033c068943f0b3205340a781510ce604ec61d828d098e1a9c1738209049a27b40198904849b0b24247811f823e0c3a104c6730b3225b44bb848f2526327a09dc673029604ec0edc1db126904ee0a5813b03c325240edc0f9034104ee164848f027506867968f1703c638d209dc6c30652219208fd2b90d8501469dc93e4806708ac9dd8c9e804b4e94193400f8066003c01282a50a3d00ce019800f004a0bfc17e830105ce0a9429a8015003a14fc356805111ca24244f6811f021205340d0411f839205340a8814b045222cca59808d04ce01ec09d899501c603e42478f251e2e3d0c645811f04ea07843bd87b680a314fc012830105fa14d43568033029a014409d81a19ff23cb413c8fb282770054a5a405182960094152800f02a2099c134853f06020bf429a86ad00660bfc0a68051034204ec46e8853111106860a6814b120a223433d8fc7033e3e4209dc2290cda038c3239237115d01460a58025054a003c0a8826701c609a4323803305ce50fc2cc805109e204ec91b89e6827719ec9bd870a80a3003c0a58025054a054433682688067003c01282fd054a05440a5826904ce19b40718647246e252a007c02505fe0bf4296853f029601440ed86f1001e04ec3388033117e24344778893045205547bf4033801e009417f8301006624c412988e4806714b429f81db0de204ec338802506020bf429a86ad001e014417f814b006622dc4758905111a055433d8fae806714b429f86f10ce2068444488ab112213c416b8032834305340bc8fb91fca08a433d88dc8277003c0ed86e500a2009417f830105ce159c09d81a111ca22f445b88d511120b4c11d84f1099e05e437a824d10d621dc3e382090e19068609d800f004a0bfc18081a11262094e484825d116506860ed82d70276159c0078051004a0bfc0d088eb111a23fc11d815504ae14720d0c13b034205e4114824d829a1cfc7dd41a18276003c0d088908277003c028802505fe0bf40a6814b117e24344778893045205547c08f7f0da20d72007c8b5004a0bf417f800f11de0c044a788bf03b61bc4028852d0a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14843288a12857f16ec0024223885e0d1c202400388b6185c00184f91122031420784950442088c87988872559088e24a869b060646bc11187d705520af415f85708007103c24a84f906c2000a2b8c1d5282e11042b885b30dbd224e26c86109123185c0c3c14d06c903260c380c90441116e2de921f0b7a116c24a86170d1a50fc062840f24424cd422b445b89f2116c1dd92e688b713e424a91af081e11bc1b188910c2e0074006845b0211224620784f9092a11bc1b085bd0ae21b7a443d0f32219220e31885c50c651af639e86bc910319e495b8487252521960e1803d0379216e06b80590e89214e02c809110b521460148cd30aba052c92b8587073e17048d681d090930f0c7898cea8f33149c1a447478e8e07943cc48478cd21b7236cc4e10cc21cc42da85e90bbe1c0436c82a70b5645cc04a48198822319240ac4e10ab2155c37e44c589ee13642e0849d0989204601e9156900f04940c0824484eb09d413047e59eee0f8a286c2cb0fa61f5485487810a1a045409647d99df2044c6fd47638ec6395222dc30308b507ce00081f2863b0e0418e47d7855e449a321c4d902c5086e38f821a82a30544321461b8922186a3e7c2fd22351ede26c88c4808301048c7457f89c615fa1ecc4f107b10fee15883fa805315740144331855a0cc23d0c00117c107b616781ec8f2f0b6485c477d8dd24a6a3aec4df190d116e9e0845a88af13e422b41d1888e07423abc2f328b1192e2ab94528c8b091ca5c43fb857e0fea30ccbeb1db6049c0928363107200841a2914a8b7313ec49487168a7713ec25dc2df060212ea29cc24b0c89147e207849311ed12ee39189390a71105e27c93de87f31c7454743298e3e1c0a112c3010e52089214bc7a10a0d0a36172864a828302c49524019852e16e400c82dd29ee17c40a7814b05ba07ec04e94f70ba205041468c15120d0a3616e94f70ba2053c0a581fb013a30540a7814b05ba07ec04e80b1135e13541fc828d0256038c194428d8efe1e04854882105190fe616e851e82830504483892d05a2053c0a582dd03f602740a6800d003a02c44d784d5025e1dfc3c090a910420a3445a873f115e03bc7d580e9129605e4773428d829e052c16e81fb016226bc4f3828d027a276a146c417138e0bdc27585090a0e04e409b83fd08f602d407893db131d05060a7814b023f0b740fd809d29ee174460a40198b720a5c00c94f705ca0a3447882f7029607fc04e94f705ca25c460e878910ea053c85080b10282135c3ee896d2166191c91d8821023e159c4b2853b0a6a14b40a6800d003a14fc0a580ef1236258424a84390c3216ec1ae411f8ace259429d85350a5a0534006801d0a7e052c44a83f90b7a125407781bf0872023430c40198b720a5c3ab85d1029e052c2f885f3021e006408f890711fe3054663809d10e607ec18a82e10eb9047e2f8814f05960bac116811f097622bc33f830f013a1f5486187810ebb09840a0411f85d617440bf4019829e043c0068015003a00644d788f913423054663822d013a21cc44e83152186047a3abc5d1052e1d5c04e85f1182a25c23abc5d1052e053c0a581fb05ca0b844b88a0f121d16e63ab8297029a053c0a585b905ba130626082348b7316e43ae89708b73053c0a886e905ca53dc2e8802705860c0c183893512ee04fc62f85b912d91d760a6814b247621ec3c6827900a225da3abc2970296053416582ed04ba4d843e987d50fb242a43c0923b0fa21d5c25d84d109d6143484f81150a0d1d5e0a7815102961ba41728a0129ee07ec2e8809d004e19fc161830713691bfe1819478898303340fd4297801e23040198889045a087c45b425d89824d8210fc00f1182014417688e5029a053c14b88dd04ba0c0c10f821d0bfe257214bc30b11a213c40a6815105964f844cf88bf01e21a6c14b46f39b06083c9754683805e2f648a4467f89aa01e2328c14d029606ae290819f03563782325c5f129ed173e1ab8796852f0c0c14b45b9a102159a2cfc2cb09aa04b225dc10f13b505060a0890e87f3052c91d882107f2052c91d87d529510fe648d896087c319443258524865305440a582e104cd0a3608788a884eb1e04410891a8283043c492892d02820a3413a881f104242a43c090ad213e525c071864707c254d448f427593ae09d43238329292d09d614684d1059609d41fc812e84eb0a3413a83f98efe42a41f0891b123d0f86207849527321a6c25687e508e509d6165832904ea331a194c32910e909d6268891b123e42e426f8275023d0a3648682e909a20b2c15a934102fe01e432387d50fb2174404e87810fa2427c071828d122e137c1f0833b1146244c48f82b988fa3172146c2cb0296046c4e288bc84eb0f1ca494141821e2494496892b05da134416584bb091a44d2087c10f0922043c14683f90b3e173c0a68151029609d415c8141054a0a3c35385b88283052c13a8141117e253c08d83a11279050616582e92682050415a45cf851a19fa2cfc28d021e14b4006801d0a7e173c2cf83f9821e136420782ed09e60b2c18787d30a32332c39589f2851b043c2b3851f05560ab4170828d11c20bb42798683290e0fe44d7468391c208bc01988ae851b159c28f82e1054a043c0a5873d044a0a3413a88e4851b043c2b3851f054a0b8439e811b0ace13cc0a582250d06) (ReplayFast.packedGroup 6 0x327a404c9ab13d21cdc62c44d38da6135c3ff423789a61cac12982368f170d243db423789a608dc099877d8e5613dc30990ff18a21464a4885912605134e26984d9046e1cdc8f6474189aa169a2cac4830b29134e26c823709ea184428c877d13ea27bc37284d30f161d023bec1330dce20243be8990901308dc27a880913d2123c1698880904b1b9c42448098dce1df62788808879f121424789c2846f12443be8237139a11ec39d4237904a4a8c28b849108f608dc39d88d2846f135418f8323014a32ec3c287f5079e174411b48258922127c27b851725ee11ec39d82cb077e0c8447e89c913860baca04898d0cfe05fc15a892111a602742e883c7104a191c83d94a323ca18ca440c73b139120e627887fe8efb12443be4809864a0c8c26988388efb0c244444663939a248433189c28e7713bc36b912f2a691656192832109da19e49df92b68a3b0cec2ca86471af6352c2e884252281112e2d2880908950fce3fa83ce82c7191c37b85d11af504ce28e81630266137424e87df12f21cec8f641338a3a12743ef81630a3a127427a82ed0efa312416589cd061e0d5c3ea8781255a03c409b8133094a02d468f812d07e624cc071866d2a351df616588de82c714740b187330e7622344b786e7093a1df44408962911b058c28e8733111a12743be88951356242c4ce45fb8bf6522244ac6570fa60c9a0b1c51d09ba058a446c49d0a3a13748f6851d0e7612743be8889911213c437383250646258c19384d525f1222627882fb0dce03ec26a8807864a0c8c2558793026d147632188070a3a27d437388891392220439e89e89113201c28e89f5093a1df627882fb0ec71d8c05a813918821e44339887f26fe0d5c397d1c926b90b4e16983268a3b201c397872712e627a43b5851d13911dae2779535090e1e3c87686d68a3b103c26c88070e5e25cc27b849d05964d843ea87810a3a129409680e30ed610da28ed3610fa642a4176899f227a03c428e894c8ed7103c17684a50b4e24bc8ca877d0cde1daa403c72b100e13c42778741939a0b643a0897903430bb415a81a109612206190848708921e2a403c72b100d206e2078ccb10352126192832310731ffc40dc7d309612046176899e901b01ac00a48078dca1274192832309ae0b643ff87cb0efe1f4c435878d26fa347c37a913d01c6191c403880d01f64d844588962901b4f9409b82ed12f1201e071880727ca24cc4428950900f0454089831f064240cc81483991bf501f63ff807c8f170c9419184ef090e1f2c40486d68efb4d7438891948ed70eec1a6476386ae2612384c4f70e4e1462224c449101a15aa36cc4ef0dae203c3c9852a8daf0c9419080fb08951b2e16d91688d7b05842db81c480870734153824903fa434402180148933126435e46ada15221dc3794641839a047c93191be8c33057c8bf45b985ba50f22d2c323064a1f2a224c4a7094a19e4224459589be48dc85980e310e64d4c92d458d80e220c22b6ce7d0ec5159e27084468a970c0c97e45418be643a229fc5570b8114ee27a920a836706cc40845358abe171c00c452d8a9606b42d0400d801a1b6225dc00d100d115e00684ba888f003429d4443801a16e21d2c00d0c31024e006809286a700342c6434d801a24a21a3c00d0f150a660068838800f0034003428d801a45ea0e8c00d03a10a26006864084bb00342d24237801a1652113c00d0ad9087e00685408383003422b41a9801a111a0d3c00d0885061e0068352830300343be414f801a0d320a6c00d0511052e0068298826b0034113411f801a0702084c00d035103860068c30812b00340d34051801a0602019c00d103500860068134803b00340704019801a025200ac00d0041003e93781e3046d003612e8033029a052c1ae8625030e003c0a6803302960d7412e80190dae047c0ce800d002a0d1c7f78f751f663fe404783a5073e0da47f48feb1c7e018c8dc91bc8033047c0a6803302960d742cc825d033a14d42968015003a170400c86270c4a01444f893c10e120b9c17f8109043e0d1c0a7822f073e0e9c23a8880823f0534019814b06ba097429a853f0d96189400c805127820c0c3564019829e003e00c811f03b2003a0a7c033033a0d1c0a6814b06ba14d429685c1074a0da412e86271eea3fcc7f688491fd1047e0a7811e84bb3fec019814d02963e4c0cf8fc8829f00cc1178018823f00cc47882290031043e08a81191b9900ce019813f023e05340a5876b116900ce08f8033051a04f4296853f029e159c3388889021e25c4487825d001a007407780e91de1053e08f814f0066430c0a6814b0ed5222608f803303b20062440c97712da22044b0425d92da193c487411f823e097444a828d001d09760a682cb111222cc44c8019045609744464899911222cc278811f05960bb40a683110fa642a443b8d8304f2327c38680b5111a19cc2ff801b0e6e1cc445288ab1e2a134489a92b708f6122445091951131222608f871f023e0a340288889111a08ac7fd411f823e2254087813e823f22bc0a7814b023e003a45ac14f0296479c00744bd856612f438c489d878639b2341c0910d0522469888969211e0e2470d48878926173a3ebc4d9093a14622b8c877215213c42b881368dbf03c49d74651a15221dc9f28571a592327a22dc40f092211ca1a3c14d0296)) (q (ReplayFast.packedGroup 6 0x4ccc22143f389f6103c27086e90dfa43dc33582a50556110c9988718863f0f2c270814d064213ac22283f913de12244cb831f01c648ac4db83f325e643dc4bc82e50892239a1f9c44507e50c7e222881312660b44270832109a20c7c1928323025a1dfc3c087ff0faa0a7c6a88c85061e10c4a1a897887f311140a686f10be90f2e0d383ca826704cc09f43cb888a115c351896f0e4627ba0d3c1331151053633183cb0642134c331847b064213ac22284d1064a0c8c2f081a709561e4c3c4814d12f254d44e6414d8cc2138419084d10e3a0fe4a1682a5058a04b40718439086e158425b87170e3217140a641a78642134414f886f0cc2111418f89cd0e3a0fe4a168d51054e0a942b0912b034d198e1e5832109d61114268850710421e0427086b704c2198a35bc32109a2116c14f886e8797111419084d102661a8c22d829f294e04fc1e580fb13991a8e24683208797138418f8723079635442138d948d3b11ec3634445864213a4268832506464ca441086e71f0a11ec43d891b091a122c22289c313160bec35b444585f61112349c66927851116192832306424ca443d84e90e1619cc26886e71f0a122c22287cd10e61a4c32390b30d3a17844c8469d888a1cfc192832306424ca443d84e90e1a1a5e2ff84068d270c84268832506461b9c2748f85088a11ec39f86dc888b0c94191832126521f54193832109d21344192832326521b9c7c2847b0f1a21ec97584451b064f9464f85ff12c602d407886730d8d0fce19084d1063e0c8c2e885f107e5097616f825c8bef138401086fc87e7239c0528cbb07e61e122fac9f5285a125400685e90bbe179634b868d00310c860998321027d12f62079466864304cc19089e30dce13c417d84bd137603ec36c8807090e135c4ea85e113b912f609984bd09ae13544ee89a30a871ba444444bd82660c844f182fb09e21b9c1928323097a1f34403877f10fe03c407c8d1f128a249c99d823088970c94191844a897b04cc190872f13c50f2e16f87230e010c86099871b13ba13f41e5896705960c8490089ba8893135405282ed00f10c86099871b13ba1c7c099854309f61c5c15982a50e261c6c4ee86eb063e0c8420784e10e0243dc264866b0cb60d4c22491c883031bac38c84bd054a060426485c721ed086e303821a8a8704cc35389450e36277427d83cb12ce0ba434984e1081e1a7435185e50a8645dc15582e52666235c010834d195e1bf42fa89a28bcb04cc35389450e36277427d83cb12ce0ba4270840f0d461bac44489a3195e235c17285e500420d342fb87048bcb0eec2f288228e3704cc9c4896705b2135c37582ed0ed6275439d84ef13760c3c15a817f00f21f54323864f0ba21e04493937d01c622244d1811b078e235c38d8c3325ae25144539343120208b40bc8fb48ed704cc39d84ef260a26ea39dc4d706460c9437287ff0fa604cc9c484b112cd1cd61ab83b726b51cbe19283230dce20e2049c40f13660edc9ea809322811b5e2dd86e1044e44ea363d31f1a911ade1ab870d0e1617fc339872e8a871c441a344ed891a27a2269c48113851116192832325220bec222433da8be0ea419e81a8898f17fc9228d8289072724112897288b70c9419184eb1f09115e39a871d12f11126213905e879b0c941918507079a207c14d87fe879b0c941918297053e3e121e5c4e108ad0e86035922e872705e413f423781e250ba099c393046e04f44b184ef079625e40998957090a03ec36b880f0f26312414f82f7074223cc26b89730e4204421e5c13d079608dc4b78393046e258c2768323064a1b9c1e6895b09aa1f2c3c6852a879b08dc24f83cd137a25ca1e6c393046e258c27686e7064a0c8c26943cb879a04f41e58321046e04cc4ab848308910f361c98237027a258a1e5c393046e04cc4ab896309061b9c1928321064613b433c880a872704f411b8393098e25e21c9c237027a0c9419186e7112a256c22d813d046e22544ad86e70266255c18f832506420c8c26a84f10f9620043ff87f30fea1dfc1e583cd1976347c2e8809d11862444954889701020e4c247896f09b2126222dc4d509e21ffc3bf886b1976230c951897305b2150a225d37d09ae3a8a20dc11526f90e861928321089508de1d08133046e106c176876b05960c3c4c187d30faa13cc20785951996116c4c84595a15a1e049be86b72165116e3ef899688370e8411b813309221dac4c143cf8e6e204a169c4f308b508de17683a1046e13d416986c709b214643958737136e26c42ca881b13390b4e39d83b709b613d4099800505a631641e7825311021c0c2f782ab08361bf2169c72b0a2e1cdc27a83cf11020b4c4fa473b891e0e82369c6570da51b1e23d8237092222621e7c2ed0d8d0e8611b884913561cec4f783cf07411cee39d83cf909204cc4c5851704a60f3a39dc237109204cc4c583cf104a13cc40443cf93860f3c39d4849846e212424f84d90e1226dc26d88490266265c450848509322732450c2ed05961cec4e682530e6627d4451924e91331cec4ce4849846e212444c873b104a26744d8873304a522664248133111a127c39d8825137a272244ac133111b0014444cbeb074a030c19b484988f6212427982d2909311ec11b8133109220944de89c9090a2642412c4f109ae2092424c97d090a2672222c807088a) (q (ReplayFast.packedGroup 6 0xbdc23c884d016a20ba466d53d01a5232e46389930d622b22464d08b201e083c76348c793fa2b5a462d0151fbe082c76645678ace3c7a455c48b29d5024e24980928a1b134428643018e5a0c02428c5ed24251c4e2f687128ea70b443a946cb85fa1b2a159c2f505650a16142910884cb30dc1324077860601da3a5c1b910a10ad616582b4856703f43a5406f856601ba335c65b0cd622aa461c08d00e52306078851e917f153c34ec4eb10f61e344108c9f25d64f946c185070ce617fc07880b50d390cfe24d833e917b03a443c48b7849a151616c8545104111e642694a7016a03c423c485b909a075c05a885a875312340eb433f881e13e41ab85bb232a517c1d4833f0bca06a484d447989f20d5c93590e3068e11e245ad0b30c6a175e60e8cc7014602842e985d709a522ce1708766915f32ec54648ab83520702452c0b507ea43f40be88a49103103c24a8881201e3b1c1058fd8914f2ad408d8bc0914b3b3480a83f5041643f47ef48a3951a046c5c247978f0242b43cb48a19a3e2c4244cc2e10cc10c36164830c912f014410048958ce611ec0064667aa2e46b43338018808707340214893901218ca440c4f910ab43f442a952a8cc342b4330485b8bfe49aa01cc03d007622b401c4661a562198242ad0fd0335214e37793d08c57445465381fc8603181c1804195832a4afc2c4862a90931ac45a148398c6218bc1fa855706ae0d842e0482b89161234574482582e607ea40dc5b70031110e7858f5b0226386a180c3010885206689e8ad28087063c02187b90585203e89e8b568087092c0c8804290171ba42708fac9013155ca0648078b0a4722402c9fd16c11fd63fa86a110071aa40e847f5a3760a441b087f49003019c03592ac8fff13e4a95847306c21a840e84539882a14e23fac24b03a114e635085388fe718940e147cda83e0802172c2e51e891e4e0af91c521851dae27c849b0b760d5c318863328be183c09a4761899e13345784753847650923a8c391070a3812282c48b0a091d26318862f0e8b16ac09a473b82ce489a39ac6670b661b8a397c5910b0a0ec238ec357253d1c6e07593d48e2f12345e047138b6e18b219ec49b06791c3625e910e867b13e41ab85bb067a1cd2382cd8324ea4baa37ec03f226d1bd61f28450834b37e47df81a51fd91b662758760820b041c08280148bf312bc8ba45e78bf2179c00c46c7a8363ddc1d746b7a62a0c7446690548d47045c81c4655882a11ca320d08d1eb6045c70d435f86be0eaa2f8c261166d14f6307863085cb044c77d42658e620b942f8853d04ca1954320461d81f22d62183c61d0c2a0c1c2de87251b361c5434581348cdb1cb497b44d38912134a331c4cf0a1243bc40b46618f024292120c2410f8d194e2a686198ca6215425145f58dda44822d2c6ed10311496276879480fb01f442d451380fa214a1f0c07d07c113f603e875289db01f43a244d380fa2012255c07d0a49128e03e8802891301f43a8448380fa1d22237c41918c9116e854832288af0b740c0444b800a47da224c6590cce06a2222c30508731cac920440b954e046c5d944018676128ca8d43f98e7e23620b1c1630de90fce03e82d7103e208443b90ad25d6327c21186f70c6a15dc2a685d510550fc6a09881e808704d402143cd8b7a186437043cba69a44f20d1c2e102be090c0d14065899e019420081d68433307410c8cc6872f0b6c1218353993a0a6a195c73f0a2616ec319915f0c62162c09a4325839a0c0c85e90a7222e0cc40c881348647135c3bf886b128e331a190c2a91f550c7e3398230853f0a94934429b8f1a21ec64f93e5034f19cc078823083031cfc7d5414f85fa0caa0a6c49f112504ce3bf881f10d630749a38508818f124c28e407d8642134427580c7026601f422d85070dca0a7c40f8821294e42a43c080f1034e25cc07d8d1f227a2724497894d0d4e08c203ec0c7064201f4372814d09da031c4e4930502650536240832080fb0c8c192832109a213ac255875f10c2031c19183250642134427587cd10e6053403e8647216604cc9c48972829b0c8427584d10b4a2084191832509561e2409980c701c6112c84f891b091a120c4f4407d864213442758323064a12ac3c980c700fa0b2c16882d912e624bc442913d129901f623d843906460c9419084d109d61f3443980c700fa1744663814d13620cec8fa8991081e11f44e4414d86460c9419084d109d61f3443985d1198e12ac3c4875f0266031c65d88e3029e4e244a6840b12e501f619084d109d60c8c19284ab0f1204bc04e847b0872546c2d288210a121f344398133018e447c03e8cc713620ff44c884fd0c2618b41cb83f080fb0c8426884eb06460c942558789025e16944108509078e01f44ad814d05e624fc44282611231053619084d109d60c8c19284ab0f1204b408a880680fb0c8c192832109a213ac03e4133818e0c84275844509a20c9419189f50dca0b6422584ab0f9a169422d80e30f1221cc410847b025e42cc37b8509013a4d1c32385d1258a26da063c32109d6111426880c708b6141c14d881f104242a43c0812d01c604cc68f913d126625441e6866d110a25e2099c14d09c2111c09940c7829a103c270847b07960c7c27d83f3266a0fe4380865b06a61c4c063818086a70d1c1a9846e87f313ec15282ab0e32) (ReplayFast.packedGroup 6 0x221445589fd16b90d6e62f8acd132632ac55f428599562cc2125c7390e5a2f0a039c73f049601cc566424b8e7e0c044c9877f0277347c55f407393fa03e424591970d2e2b8a00ec4cf15de1234283928b103e208456690a910ee42b49f28c9f25ea03c43398231157d003e09d81d9001e0ff400e8f1f00e60d6c9c48b0715da0a1439f824a80e73c7c09d81d9001e0ff400e835b271201cc39f824b02362ec2039c4cd023601ca1adc13b099a52c434e424b86ae126c2dd913b1106526a09dc13b001e0ff400e8f1f04964e245838a6b15da0a1439f876a850b22dc582424b9e3e04ec00783fd003a0a1439f824b14d21dac575428587fa133417d839f160610ac575413b801e0ff400e8f1f0276089439f835b050a2ec43b58ab6850b08941fe8285067e2a62142c73f044a0ff426684570ed62d5c2a789fd0f1a0a121adcf1f003a003c1fe813b099a092c1ad833f152d0d6e39f84570ed62d5407c869d232e1e042ff82610e9246b4593424b873e003a09dc3fd099a04ec1ad8073a7122f5c5d8848d09d6092ca708cab01e201cc5a244758e5a44fa215c48d10b50d6e1ad9317091a2eb21adc2f908564a2c274850710421e041ad867305f2216ca708b5501e209841188b268857216c5d6413b873e10ac246850107fa153c3c6938902762eba215c4cd0b450e7e26688be86c313a426685450a0d0c262458bb084930ef420e41b3960e205c535406586ae0662007c00f003a3c7c26684eb0a12207c4108877215a0c2403282250e7e44ec20385d10bfe4bac6638b0680cb019418481b32712123458241b380ca11ec18484cd09d6142440f887721524f9464f80f10ce611d40d984eb091a20620d9c81f10ee42a49f280f125d617fc4108781197606cc318839f0c8106ce17e8877193e19cc85493e501e20bec18c8571196216fc0d9904314cd01961b0830909d6019412e872d227e092212ec4cd0a122084583866314d60b7432d40658612133421584cd09d6142440f8877193e19cc85493e501e2360c05a82fb061220841188781112e0b6460e825d2476019404e802901a50d8624d873f21190c2626684eb0a12207c854813b85ee230409b40739326230c039400f9e3e0074007813b044a13342758509103e208485490ad06122c1c40b913d14d6115c56b4309899a13ac2848821103e42a417d8c2927ca19cc078830908f617e43cb8f7a86131cfc24a908c86030bf47d582a724d104ee78f800f044a04ec23d84cd09d60bdc284881f215204dc078870d09f246bc34d828589d6122c407413b899a0bdc36c80b5001e2204007869b099a5384078813a8493092428588210f0213341428309119613ec898830106c205ac91d42498492080c12e4249899a0924463400f801e4112218c5ed2199080e16e938e801f133478f872d11a6003c78f801d0e5a133410188c7099a080c215c2850613142c40f90a927ca360c02c84cd05f6075c6228577104242b43c089fd01e623b445a428593fa2b52124c50b103e42a49f28d8300b2133417d81d7188a15dc41090ad0f02235407988b5112d080e2858821215a1cb426681930632080c124824b93fa2dc2124c4cd0f0219844fe86de840727f44248b710fba2c3a0c9c4cd05ee1b640eb85ff1149003e78f872d099a003c23d882b2a3a103c27482f918521424339881f21520be49f28ccb01e211d49938570801f003c142850b10423c7c17e872d003a1334a7080f100e6064c424820309f21fd42f682490d622d12124c781183a48ec88a92588327142c17b881f0ae232c40cc407385fa090c9b8819300d201ca0d9c29105260adc124824b031a062c403400f9e3e0a1426694e101e2003c285882105fa1cb40d9884909f2080c3fa86bd02c217b42ee42038f0232ec1018a7883670a14468850a801f067417e830905b6090c9b88073036603447c3826704d210ac2188e79201e003c83042859e3e1cb400e880b003a3c7c142850b1042196c35882db15910a16275850b10421e0440f88771e3e0bf400e82fb193e49a42b8867304860a1465891bb04ba12dc25688970a0648ec9be8647222a513244bc6b1158d202e2858821103e0bf439683190cb60bec9348571056e0924121824b031a062c12e8807826a225a12ec50b10421e0412e465ba15a2c1c582881725ea29ac3308ac886c327f41b042e585ca38020bec8c502fa3abc1068ea88acf163c91143619976297212ec6b11976296a00ecf1f0bc23c7c39c82df0dd2007423d84e121ee1c042e885df0bd2196c12e80271f5a06a41b088070c61007678f8739003a159c266880b07fa235c39c84cd11ba2ebc4fe84eb16ae32ac4c98b2891bb1ce426682f903ae17fc31786310bbe09742c489750035235e5768ae909d24a2c565899319562af2405c80b1e3e1ce416f84cd09c21c0417b86d9016a19aa405cf1f0ace1ce426688cb0a16202c40f48d58d6223a2405c7391b0e202c1dd825d06c20662469d51d0e1b11ec274870c91a3207c3568fec8dbf32ec540447981da00520cdc19b2a55007600e83478bc23c7a00ecf1f05be1ce423c847b09c2103c87b91950bbe0d1c00e85ad0c6111e678f84cd0ace0d5c23c84e90a0e066440f44798e72133423c8b05118e13ac4c98cab159111e6266873905be11e20ccc877215213e40cc93e5193e12fc36f447986ae)))) (q (q (ReplayFast.packedGroup 6 0x142439f835b0f02153c1958cbb15510d6e43d878d25d644f42ff8407169d0cae2a7832b17450be64108781103e42a489e93e508362d9a0ebc4cd0a0e207c854913d159e133417c81d70bfe141c40f90a9227a52345b3836111490b5e26684ff05ae1424283847b027e0bf439f818108ae2364153835b10f64cec3708291051e16f42d5922286b71e042a7850085af207c41087811a3e32ec16b8b89150e22cc58a42d78e7e0c0201bc03700061334275839f05ae1234655835b091a4a2c9d38b4927462c2a16bc4eb05ae0c845b28b87227a1e343c093a30be10e7e27584cd073e123428388210f0232ec1f883f308160974570440b8de21334a2284ac87e72e2ca228aaa87e313ac1cf8cab274e0fc453993a3150d0fc627f83e1a88a04fa1cfc2d706422e1c0c9c739290500de0018037099a13ac0c982d7091a0d6e463825d13fa2da20c9c4cd06b61234945850710424e9c5678b670a9e064a1adc32116ca2f2c0d9d13d215204ca01bc003006e06ca1a9cbcf02362aaa0d9c4cd09d60d4c2ee848d0a0e207c41090a90f0242b465d81b3290a2aaa1a9c4cd06a61234283881f104221dc3c090ad274e32ec24684cd1552298c46782fb109a529c64f80b901e619dc45a435384a20c8648d881f215214aa128c40b179500de00184eb006e133412882d7091a141c410854f179e097458342d7960a2f3412ec2f710dd094600184eb006e1334284881f215209445c5948515c1094626684eb0a1220843c08d1f05ba097417b886f167619845e74037899a0bec4378353006e12341d48cab0a0e3114a538577104219cc33a80f101e603dc3c090ad0a9e0b5c1188b88806f0d4c26682fb10de1b9c57b8b87137e2f2c190847102660b6443d878d10420a6c64f92eb27ca04e42838b370be215dc30080f301ee02dc1088117022a1e143c487c7246e21d412883e1268e00dc27e4353899a0bec4378509185234f440f88210ce615dc8548781215a4f9468f80f101e603dc190867505ae08c44af88b517110c863c085f111322f2a16bcb39123a175a14bc2ed1f490a1616584d109d60bb4285829680e71c5c5b0801b89a227f2001c0031e3d003e39f82ff260e0c842b84003800601cc00d800f073e0a1200dc35305ae003c039895900350d4e007835b05af1ce4007807306a6006e26882ff040e0fc4320801b049e17e416b8bbf18be2d7a16bc20705ae317c1f9824c85af0b5c4d38b5d04ee03e44359199198e108c34286810a9a175430c45f9953e317c53d401b89a213a431c801b091a317c2fc850687e3073426884e905fe511c40f8507091a50445df43538e721344274865b05b6090c1f88507091a0d4c5df465b89a213a43208639091a0fc428346418f021a7231dc261161118e668f8b2e8bf32d7c1f9c93b07e517764538bd68ba7054c0e245a3860645a22b8c6170f3e151606292ee80870004021407380e63c7a286c4eb103e208441390a90ebe44f443081cd169a2d2ca2382a521b5142e165850d26c114163c08b951a3e436c1708b1c8a0703149da45019a3e32ec53b4073800601ca27dc0c50c2e4bba24dc81f104242a43c0913d0dbd01ce007839f00e6133427582f1093613ec40f882121521e0489e84ad0dbd13ee26685072a3a031430b926a895b32ec2158ab70e72264a24dc00f00e60bc427584cd095a42a424d913d0d3a1e0468f8cbb14da4e8c53f44ad89d613343bf881f1976141c245848d262e2a5224dd413001d04ce16c84cd026510ae68f8cbb14f10ff607c82f3117901ce03980038006003a1dac2a9260d01ce0078073073f13ec336435b818a185c987883880e7003c103843f00e60bc40e5d409023609340e5881f104229e445d90a910ee1e0485693e525d6327c07b80f30aee22d20e5d40905b2046c24686e5099a13ac12689fd103e20843c090ad183a04b48598cc701420f0407180e50c8e19242e98f850f92103444281cb0eb62a0417d87c680e7003c17f82f1114e031430b930724d6071c37284cd02360b6446d8a9505f61a74039848b188a075c3d38781215a03dc07985770c76175a178c2ff039a4c1a10ac2f102f2085219fc4fd0fcd0a8e0d4862e846f32ec052923283e30b5c2ed86e5197602943bf878526da1f1c3d581f0803b0bf434d801c80e70ff4282401da85e060200dcd1f14e1003e0078f1f2712006c579801d00e617843b0401d89d22bbc00e835b0e722bc200dcf1f2712003c00d82f7050a1cfc1518237099e17845e142a389160cfc5cf4237900a529c17e8fab0d3608da142c4d117821c5c27588050a0e2084142824b132632ac5994285a15a4bd43b78b328037134478f82850e7e0a8c007801b0916178498b8b9c850b0a8c78f800f09a20a1498b88aa850b1a7417c84e90dce10fc4fe948d188a075ca5380b50ce615dc2ff80f101e6352491083b50f9618e43dd88570d120a1416f87390cd61c02142cb5f04620a12151cf1f001e0a8c39f84cf0d3a1e04856801b08f6122c39f8cc7073e17448d6862f0e6a06a21cfccc704c2174489d8b1e80370be4274948d03ae141c05a85ff103e006c1fa830121f90a8e267869d215a1e0417c84e90dce10fc1cf848d18be0ea412692f5291a3114a5385ff04221f4405a867501e635241da87cb081a1d6c16c82a2873f133c130937d21662cbc0718647262e) (ReplayFast.packedGroup 6 0x30749be90b3198e024407b80f30b8619d433b802d0c9a134a12fc25f24962132223c4eb13fa141c569814f103d031e21185a5105614f426f8447018e2c0a2d2c4d109d60b6c4fe850727062b4c4108767160515c623d851d105514fe9c48ac88a7b12342408af68a6314c4a00450d876e3e6a25fc35d1e324e02200c1bd10ca51d21efc4df0f0242b49be8c1d2166331c071809d0c8e17441ef84bf080111fe0768f7082cb0594a63440189be100421d447da9a611fc23e8b7888e3137c7cd833b23e212fc238843a81272fac00280930a3d142e23d848109162be428e8ae48a03183c1db85a5035202541a1916489c714745d240b1816217cc31992530b56140215cc82105710b8e347941885231cc427182e2847f1a4c5654141816217cc3f28140847b1cb430a8c46816f13c437382f703920b3c65d877f215221dc3e393e51b0608e411f823d01e20a44339870f0c06180410780b68a1316f49c6814b0db5141639286150c611406a4485a50bcd0f861f084cd899a1d4415a44cd86fe0e2c1c68e0887d73864a5783791c1d0f861f58e1686cb01241a4407580ea042a194c08b010e0052087ceef021e3b4c08b8dbe846f162c00c401f87c2007a077c00901dd086e0e881a90b91007e00f93a3027d07ae43d878d0de5064e30b836482af17bc38f821b065217dc152860d0e2a161431440b9817a4c9205bc1c9059e08dc0f58d830bb2055c05c80b709a5007e09f85e1027e13340c98a7d14ea2ab400f8757156113868e193e4899b140409f865f05be1ce427087010c8e007c2668b2d27d62d02266c4cd0ea64dbc3de44cd899a439c3a94501827e064c586865f16b60b7c39c80e919761e0c3e084e125e61c042ef86470042096c51285af0a79133665d8bbc8327064c09f43619b060d84975411d89f21c12039c0e9023a01cc0884415818a13e420a44a996022dbc0bc8a5280e701cc3bb42e9891e1b0a12cc0bf01860a6412c8014859303ec243811083bb0ba416481dc882b0edc74e84c9082a047a0eec0e928c608ec0ee87d484b30d141ee41ed89e250da0eec7bf0f0204b4094825504b212a40f481dd03d912b6062861e894f1aec12d44a38092001a0e7c1cf25c1126e1dd88228293104c00a4147828e05243e3447181c64a52226c58d07ed10ae297853e8837136421b439f80a207fa192c39f1b1d0c16170832483ef0b640fb4187860a31e438c81870d3e1a94303881b0c65102e24884bc82f7057c861879302f622b21f9c6ad0efd07ae05281eb19750d8665882f1816a1a4215ad063210e0e1c70c424b8c9e0ad20d3c0f105a504ee07d81118816347a039c4a7089900de2118f1e803704440398003006e13fc4d2813b09ce120400d80e920de32ac5ae401b80362c2209dcb2b176613ac655411180e600dc00184d1022212041b088210f0227f431d4111976a2d641f98b2a80e70bc427f8111027e4e0c0394111806e000c2688111034e0d8440f882121521e0468f841a822313441788073006e000c391824b06c220843c0825d022204ea125c4eb0495108e9c480728497092c59542f185e23c7a20dd53516250bc6001803700e60bc420d824305b613441b08821193a1cb49fa825d15e1106e2688003006e01cc178836110421e0440f90a904ba348c09d8301816a0fc2178c4d1176a13ac1258b2b05b6090c64e8821049a141c5d9847b0e521a54423424b995647445d9420985e208220d3c28516fd01ce14281a7006e01cc2688361103e208485487811a3e092c1b0881f215214ac12e8b8501b22bca125c52b166501ce268824b034e00dc180841b0e72264c039424b834e00dc268841b049601ce0848072849700dc26883010496264a20dc1091709092e1218361104213fc3a182db193a0424125430186c220843c0881f215214ac68f8b32834f000c2758037176e13445bf8003006e069c5d983010bc22ed2180c73f06022cac4c982db11b22d641579229062d0c0617d826101d21dfc43c83010c39069e17d848d251632ac62294a716b2069c595440b81d24e821fcc2d90bb6072411b43f389d60ff21f8c78725a90e7e3c8887f278d0d86273897e86b7183400c43078e4a1854183912324b90d4e38f8812868f03140c29308806f00dc78f432b88f64caa01bd389006d0be600b813e85e3207c8549534858f1d3c2514037850a00da150c2c7045e05549f382a104a909961e38db483af075c57c4251a15221dc9348d8325d608e49fb41d78bc22bda0d9c0c3010e034a099c48d179500de00180370366003c09981d71236207c41090a90f0214ac45741d7a64213345c58a871976046c3bf8781171221dc4108c9f112a141a099c4cd04ca04cc48d881f10421434332850482674c845c58b89026642a433293491691072e88b811e836700dc27f813f09d606cc48d81d7039620843c08cbb099a0bc42158ab70ede126a0ebc4cd021106ce00181b303970b7c39c93f4836713ac10384cd05e20944246850710421e0465d81cb1551042617d886e806f00dc0018347036500362da800d0bd2177c08441b389d613340eb82f90366120412e88c6836713ac5b481b3179d0be626682f9123620843c08d1f10de09741738ae107f22b2217ccb8b08ae0d4a0ebc32103ad0b5e1578c9c83af0b5c0eb8b8916924dbc09941d7899a075c23d848b05f2)) (q (ReplayFast.packedGroup 6 0x13f43fe404d87c20ee402682b5070641aa026c38f29f9010e31087cc806f13d42644003809a000c01b8225008604240588f1f006e000c007814f166e20841264109800600dc78f865f0162010c1128b388087010c08480370006089401b847b0a3a05040014109806e04240218003091a09843c087d5044a02c429e8bcf1796510c0078b8882133c7c2f08f1f006e000c16f82ff00860b4413a8261091a1dfc06380370afe000c29e8bcd09d2042413b8b6482130bec3748303215221dca23870b04f20adc15e81d50ce60644220802180421812021c4d104c21e042ba401b839a0c0c2fa811f039a0c0c2fa90df0322010c09a81fc8007000c08481d705f6006c01b80c702c5075e0848003003613ac268828504ea098465587810d3a075a084c0030a7a00dc1f480c715f5000e00182910612133c08482f709d600dc0638163029e2084190850682c7133c08482d909d60984074877f0f1221e4160887501f211ec245816305e22d3a184c29105ee000c05880370a7a0c240638b3a861300dc16c84cf09d614f413080e90efe1e2416090a910ea11ec245813902c602d400283a517490a460018309050a02c401b8291082e0cf459c4417850a02c426884eb04c232ac3bf87810d5a1a745c48bcb0e7e3fea148c0b109d600dc29e865f0bde1da42fd8543150e1434148433da62e2232184c4d109d6000c01b853d0162105c5a28bcf05a203a465582c117ae0cf4184441781620bdc2758003006e150c268853d1676169c6558b8b0bc22f321f4c27500350c8623d848b0a3a2c82149c58905250c061f484c884bb033c02f4225818a105a104c2a72a85052e0a586ae83274ea4200864b02ea002488541418c2e064c06295308267025431740b184ea050426780b1006e04cc112825d003504ce24084e702660506058847d04ea03ec026848109a20a1412e931b16360c0400d40b184ea120427380b1099e141c41090ad0f02207c854804d006e10fc1908209099a2c7439f82d9183a42cc6638d230282027432385d1016a29e43ae80d303d212fa266c4cf0211082624084e704110c8624084e7016204ce26781330a0d02c613a804d099a02c41908b44899b09d4026828506422c7225fcccf00bd11f60ab803688b74e9c5c841418be64e340a04361a15221dc1b0865085e30bec85488770ca204e4975884b05e10f560ce84be877311ec266435f82824a0a14fc2ed053d0c5e056831683db13ac0f641cf80362b0a001c24f000502a605481ce868b15b47c342f985f2395c0f387b285f33e9c2d49018858313ac22d85068573157c338429f85f60bdc57042258e4a18541ea868b04490a46268847d0a0e207c41088770f02053c923809d28622e2414882998ad62e42148cb9516fa2e2c0a782b883e307240f841d783ae2b6a131cb9526ae2d2a102c29f0ecd040e5c48103169504b62e8802707a1032620c83d08157098c102404d89fe093c00182f9006e3c7c055824f00060364064804d0942090c23d82db193a147414d951c819302ac267824f0006036427f80c709d60a42055c2db271e197c127800301b2013405580c909a204b2064c481091a03245e5412d848613ac17f82db0a0e207c41094130f022adc096924701c602749668f7127621974000811f25be027c2208191103a088407880b526350136063810d29fe093c00182ff0c2e01342a240c988f60a64064833b05820ca41af4299891a122c5d640c988261c6a060c0c1066d02ae0e980bd077202ac04d404d8172032414c8015068a03b4044804c89bf1b549e544c78532027a23ac2430b460004134445ba7fe2082223c37720f9108ea7491aa87bf531400c412d85aa134409642c189264f5c16083a981d6005218fc2db27e90c5e0e682e11a010b06207910084bf14a429386b484b3137c1db82588007000c00d84d104b904ce4108037087e13fc1ef400380363c7c00182f709d602c426882db271200dc099873f11b20abc1608c9d1042141c12f81eb1ff50b0639f831708f6122c3349397174504ce17b84eb09a204cc1608317a94e03c45e789fd188a0c7c5b342c189fe04cc148c3df229d097e23d8bcf0916138a099c47b29861474099423f8b7a1b8a112c62f0c6216ac04a4003818e000a10cc6eb111108563098630829f1e048568218823b1ebc10a40c781260b0444440b18cbe108a00dc11d018e02c400d8ac10902053c56384cf021227f456491d11571006e08e80b10036031c1128ac905f6053c56384cf04be122c98b8abc829f031c2f0811d8162031c562811d15824e9c29f411d81622b14063801b0cbe2b1c126881f2152123426789fd157211d456482fb098e0ea2063c0b1050a2aea058c0c71e3e108c148853d0162047428584cf09d6141c4fe881f088e42a4567852b15ad0476583814f15f2207c48d40b188460a4439f8571023a11ec2458d2d132602c436b8ffb047e297c22d8316823b108c1488571099e13ac2838447023915c62758b07029e134440f8507091619a49e18aea823b13ac28389fd103e42a443b811d15ad14f69c48f1e888f1dbc410414fa1520c5c0a78ad4818f3c7c211865f0a7a031c58184d1160a15c4223453d891a108c32f82db2712134427589fd0a0e207c41090a910ee1e04856853d05fa090c64e9269160d14f656b8ad511da360c9f292eb193e) (q (ReplayFast.packedGroup 6 0x191c22993c30641047e09e801f002e12fc24c84d72822504c27380770efe21ac191835f248e4ef466340ed86060ed418d40c1829e4f3a01bc4db076e00da05cc303257502ae7f99049035a06c47c6803d1bfd01de25f84e70236138a00bc303002e0b6c1218993027a007c06080e301561f3c03b818f0172085c0b8864724ca189420181af01a2027c8e085f50cde059a05cc0ab0f9e064405c8230815703b4145847901da06140c780c101c604f400f899305b6005c181821702e2191c932863d0c4a100c14081af023e034401d84050156240c91b848a82e306140c7824304d235dc23a40ed818204f44c9824305b6005c181937101da0fec10e8e9719ce1b5413487110e7e189435581c30a5205c210ec30326e2090c350846d08be047c31283af019e00ec10e81d302090ebe1d7856910890fee12180c1017203b62c586a925be4602060c2db002e0c0c07680c10b16164c11080cf0b0a137a060c2db048603b4135863d2762099c181844107f619b4060942289bf090c354859326e2070c26f40ed85b63dc413387cf0462063c0c887b90d96085c05cc24325be0b6c336824325be0c0c05c918101da0412201d23708590ebe1d7840288f3090c96f82db060602e440e81910cda53fc23c466d84860c0c1338f7104d64ec43dc865d088119ae068814f1ad1198e3c586618f6e0124458447789b23eb215dc2bb08ee38341b58e148cb7375408a8dc88ca316bc40d46419f123c5c08b8dd88c77409c81883711bf10bd614c826305ea1f1c16e923c8c731b9c37282f08c53031c2bf461f8e4e277a30ecf611c46044c788461396ea13bc07d88788c0f3cf43518df88c0b0b84123865904d117e62f883751c3917c61f5844707160dcc7094447871e0e3422343eb87d652bc1c8837b20ed0c7636a91a8836b17c435b831d036917de06f810a88ff0b840b4847e8be740b481e83c51cc117c635b85f107060dac70945f19c120ddc82c402180420062254c4a9096112961778e3880e701cc25281108bcf1f4c20784911995178644c87d485ab007c245420584861f4c10287d483c3125c0f041ef8e6e20b2098c2d5026207ba28fc1050a3d17766e78f3f02323b5215dc07b08ee0ddc1c1905e84cf0aec000826684ab08ec0748254896b156c2b08632880712d40e193810805176e8fb80d2895316543ea4003800612a200fc003003d176600191b08baf000ca2b45d580064a3a1acc00306b117260018b628b6b000c4ec45a9800629922d3c00315fd0ffe00183fe8b4b000c4e845a380062f422bfc003177515d60018bb88ae3000c568456d80062c322a2c00316b5150e0018b508a7f000c5b5453d80062db229ac00316dd14ce0018aa48a3b000c5e2450d80062f1a285c0031791141e0018b8e89ff000c5bb44eb80062e32274c0031245139e0018a7489c7000c59644d180062cd2267c003162d13360018b3c897f000c59f449980062d02246c00314f9122e0018aae8903000c54e447d80062ab222dc003148d11460018a1e8873000c50a443580062892216c00314a1105e0018a528807000c51b43e98006293a1f0c00308050ee60018af4867b000c57e432180062ea2184c00317790bc60018bd485bf000c5e942c180062c0215ac00315610a660018baa8523000c5cc428580062e9a13cc003164509de0018ae684c7000c549426185f613c42ca887b0f1a327c09b81a78ce6069a0f0c4f10ec504ae39b8252803717442f680270035040e0018b8f0256040c2488b88820709dc131800304c209dc5a582f3087e040c277812b171e13dc3958c490f1e43b40f0834b0c26482a130c00304ee2d2c179843f02062e3c277812b170609845ca872b09862b7c26a877518922c6c3c6878f0f021f148768613087243fc65d81e1056219cc545834b07260fd451880cd218509de0018b8f04c211145ca42618a56000c5c7879110fe053414c41e1800611ec5c7844f0ce6127c5c886790cfa2e5463c8b4a8257000c5c7812b04c213640018b89171e1df4308845b172905ce319860f0b8104ae00181e1171e09845bd84d9081e1edc21a864701c6094c0b9809d01a201342cc86d11722123c0638b8309aa04ac940878282e7031c0018b8f04a6078426c840f086a13cc1308b7b1706135424c872b17222e542478ccb0a661dfc3138cbb1a3e01345458b1b100200ec04780eb02e6430a0f0c003171e13641308b7b04ee123c5c8840f09e61c245ca8ccb0efe07840638003171e13641308b83222a135465d8d1f15162c6c334927b03fd0786001840f171e13cc26c826116f609dc2478b910e122e54665877f013a01140638b83069213542b281e1025509de1308277013a01140638003171e094c20784f317060d2426a85651162038c095877f19961cac5ca427784f20984063911524f209da111c011077a088a13cc00304c22e3c002840f09b213cc458856504f203a458d865d018e44541a480090fde09dc069809f23ee10b4956861b0a6a1aa48cf427980062e3c458856504c2094c2078f071c62031c0018b8f09b22dec5c18349078e1fbc7878dc70c4e0e3c786427785f207fc5454275882601d2130c003171e190c0018b8f0a2e1cf43958b91172a4e9c27882fb0ec62e22126c6ed0dde00620ebc2a51edd058e0358366829f28340f281e71c7904261f384508163) (ReplayFast.packedGroup 6 0x88454b8a3b042a22a4395822f030e05c40a890fe845f178c89641518ce616dc2d781d500320d340a8863d1746363ca38878f164e1dec170815f269e47520c3c72b09ee061a110c8a90e5605fc2e8886883630754095807315da2ec4175822b045a0b3454c8a3d049606c4594421d80e622a40bac73d02ea22a439e89e484330034095807311520754951821902e220fc54c822b15d908664548737025601cc0e9822b15da0d4c1298abd04fa2b920e9c8a90e6e4a8c0398a9906a6094c537827d152106c60d1815f138a05c2095c8a9098601cc0958bb111521cdc0bac253037504ae03981bb095222a2039c2cb025613c4039800d03aa22a439b92a305de4e9c0e993d3195e17fc5cb85ef0c5d04ae039812b115101ce0398219115101ce45481b10e7a05d45d180fb00e6465c51d85ff0f3d05d626b88a90e7a13644ef849f096e07dc0ba41b18362075210cc4f30bce0c9a10bd3a716e9081610281d5027a1cdc409821709e6103c2488ccb0efe1f4c19384d51141085e40992a3150629bc42c8a90840b081400f811b06410816a58878d10f6075426a80a527ca03c427882fb0ad61c2c33982d3027a0c4c5ba41f9803e0c820eac28503aa2eb439b8253050a07545d6873703f22de45d08813113e2c920fcc13d050907560fc8a9503aa046c5cd41f9850a04f45bc82ed05b207e444c89cf16f107e65bc88331649075614281d5027a2de20eac1d5175e0864165820483ab0bb414282cb03aa2eb42fd80c70cae2a545d087d326ae0c441868171045e2ba42818a3883ab1b4c142407383f201cc0ea81b1059a08169008ba083f308140fc801f0e664204165886124021f5459087a90f7e50b496180e90ba20a84548420589e20b342588297240205c44218205164107e61858ba283ab01cc0d88bac80e7007c17d84f10e6e4a8c03981d3059600940b88cb9240220443398b9701e2082438141d395224e9c54a41c389b2127c0d38c6e83772e940dd830b16f906ee09e82988363242c5d18981005b0b34177830f0fa621dc97584f12152369440887d5215a1e049be8cc7216630742a68649005a009407b80f3012219dc2e184d2834f12bc61f400d8de200340d3801a801b003400f41a78e62137435f41a187920f1c77f41918b9a1cea0c7ca6f130e2c7a006c49f001905de39b825682eb1f54258417182ea2d1c0b88b55059a150c0bb81a1169d05de0ba8b4702e2226c5aa417182e2150c3ef8175168e150c165920109222d3a0b8c175168e150c1658b5709e205c20bac13d0a8505c690084a51022069c5a7416da2860d220b3c3e508ed053e95a81d682730b6c7b841338c6a170c3428652823f115c00d40ed8e6e1b0205ec1151021006e00d813f003e14f405e84bf047603e4179938905e24d243ab878f0b461f1413d817701da513c21640ed8b7a06f40a993fc817b007c29e80ed085a02f4099801f01f20bcc27893490f2221fc09c86730cf61a1c2d1850d0dc227e423d811f064104e638785ff0c6104ce9c482f0817b007c29e80ed085a0b6c07c82f306364fd49c782af0562169c2ea928705e253a47928fb32692467c114878f09161f1495083930cf6168c2dd80bc81db0b6c00f853d01f20bcc18f84a10b4e0bc427893490f1e1e443e2887f01da168c33d870f0bfe18bc318801f0a7a09fc109820d1d5a3cb47fc939d019e0434235846d242219142d840ed8b7a19a49638630817b13c4190834901024eac0ed80e3065502ae24c8c5f099901ce16593e0803704fc39687390e7e0bc429e8c5f0b45005e1f585f1088e17e4708400f81f203ec5ac4001827a003c039800101da19cc00b80bd099a126464f887b215a006ca0880aa8037000400b80ed0ce601cc24c8c9f10f642b466385d12166191c43e87590f02135c16c801b08a211c413c859d05d102f6039800102e203b43398c9f10f61e04a0380008157139c40b84e280e71cb417f831b058a18dc07686a70d4a1a7c34a801b0002005c11e861518ce0fc4145813309ca02d406684d700e611441f482c908b501ce26b80730a66139c164847c80e701cc26884e301f6029471a407381d2347c0aa92c10efe0a748548138803701cc1a3801a80e70bfc039831a80370bfc07680ab056e32440e981d50632061400d8017287a02f498780cf038606ec2d885b70d421b540ba40bd8b1618940de886502ea04148ee40ab830a30ec3d680cf0fe501ce15486fe8003007c000842d030a005c25f80ed0ce64bec17890a30d4e168c286848701f601ca000c01f002e12fc07680e9029e000400d80ab0915006e16e8235019a02f400d90e8800300040c787b90156122c16e81cd050d02ae0ce81d921c249c493b919302da02ac71681e71dd1053e00b801f097e03b40a7828b0322059c24581551e2e03ec28686a1036203443358e3d012a02942bf41b18c82376424980810641059e076818f05ba07340fd84bb050e03440fc8cec829f007c0a7848b05ba0734260414f802e007c25f815506ba14847ba80cf01a2053c3108220823f02040ed40ed8c2e152c076873f0e5a047c09e801f02ce06be1788171a8120b7a0b3c13d003e03b439f86170a961cb408f82d1002e504c3bf940701d2347c09484d5013a15fc2a0835f28261ddc3bf87bd280e122c21685a3197605549d380e90afe3e44286825b094e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc822433598da1052090c08102410cce70f826320fd0cb6196823d04c63832196ce1504fe417a0c3c5510aaa419203cc5f3030e01e2195c395085205b41b343239d0242541e3908684cb385c1328e1e817b0b2c05e4321a3c6218218fc4cf281213aa18cc5a7290a1432189d02704aa40c2188c22d050a1b12186c42502f50c1e0929450860708a46b442ef896a5482123c2470cb2108a174d36b1d490b2616f84990c9e0bc20b8c33d02e2073a148c05d04260a4212fc001027d084e8ad829c8407120416588610fa61f541018aa32402102c54d42038902480454d859509221f7c55041fb82f202046e541d78db6097c8d54195832a075c107820b1e51075e745820d1d2906567918f3504263a32024c04d0092070a02acdfd1bf208c413e8dfb085237d2023c0d90e7e115c17483cd11b20abc92680470bc601542dd81d680ab036439f88d905ba0ac495082e908ae0f34023813d023e0b9c15782030c56065429a84f105de0b2402a80e303f621e493285d9043e1b72177c73f11b2115c06c85e305d20f34157924d05dd065606c873f11b20b7415882e908ae0f3402385e3027a047c157924d05ce080c0ca82ef819e00e4047806b034a075e37186e1046e18c20d2c62107e9065695080f90c560f3416480e300aa07ec93286dd043e07b443c4055998618143a2804c808f04f408f82dd05624a8410184570e7e29640ca81d72276011c04e80d105de069420b8055183906960d2808106660bd61028dfa85df10d42a281a501020ccc1e182051c3d0bae8d682a285d31cfc16e88d9027a047c157820308ae0364334849504d60b5e2ec80e326fa1dfc85493e5056d0b2613581c30cb2043410f937702690b1683c824b20c90aee15a811b06110ade285948505810ab674f82ad083508de31e8236855b162c01942a5807e05b20a7c2b1054a053a154d0091fae067c7cf42a19f9e40040cf8f98853b0da41ff429986d20cd214bc36906a10a461b4834e801b0e1c006428987120032143c38500190a16247800c84ff0e0c006427d8702003203fc07f001909ee1c6800c84f31214006427786fa0032137c37b0019099e1bc800c84c70ddc006426186ea003212dc3730019095e1b8800c84ab0dbc006424b86da003211ec36b001908ee1c8800c846b0e3c006423187160032117c59b001908b62ce800c80a70934029422b879e007a110c2ad04cd08760248349084226620fbc4d703ed0866126860a842f093414441a19e12068471740bd89e2135c05e882881df156c1b24013802603ba10ac6d5231d08161bf800c83f31a3432a40ab8156079e16f9409093102ae27880ab0a7e50242b640ab87fa02aa08bcf41208e045c6fe41dd88c611a41e8410982120d9a044c089010a00520eac00b0026023a0e9c0511049070e2ee87d9022a045c6e041bba9f206ec08a81191ba506ee7838ed7022e3712026c04d076600320dad2a3003d06c6209880d21c504ee1d5813b0019063e15d800c830f0f1c92c417f912200320bbc58307e905d617b88bc82e350242d341578996135c26a832d0afd054e2f58095049a51820a8c7b502a239040f28e7482a3078c0f38fa0827718ec6fb8df506ee4092040c0810019005e1d880170019020e1e8913680f317cc72d83c31cbd01ce1d681b5001b01cc03c84ff01062dd4129807300f213fc006872b16f9020e0398079001a2df427f844500f201cc27f800d16fa13dc041861f03a9020e0b8867d090e01cc03c813b16f6135c07e89ad01ca039c0a882d9001a2df44a984ef1b1e1e343c787810ef61f148768cbb025e04842278a830142015c96b848315b21d941c9808282a301e40398b7300e601e427f813b16f61b343c6807900e613fc0068b7d09ee52142568ad8827701cc03c815116e6135427f800d16fa1c844098b1102a611ec248813b16e9054e039807909fe00343ef8b7c82a301cc03c800d02ae2df2095c41914a90036039807909fe04ac5bd800d04c22dd2006c00d274e0752095c00d03aa01e40398217001a01e403984ff018e08145b9400d80f201cc095800d16f504ae03c807305f613fc39e812b04a62dd2095c43f09ae01cc03c84ff0e7a184c43180e303862c4203cc13d00f205443c68153132605c49a4812a82a701e413c80e903f21b94a039409246e119c3bf878303aa17443e0815302360a440ba81710c8e09e40748f9d03b23bec7c9850924ed05d613c807903f21b94a03877f2812075407484670ba21e0c3e0815305a23e7412a415385a2098c22b82dd02e208ec12a815305ea07f418381c7251209da0a8c78102ea09e4074940707de0c8426a815082eb01e416d899300360b5c46c40798e7e1cb439c81d505320c84a04827900f21e04856937d2166038c323888518be05c203cc73906421cfc0ea940904f21cb414c8c5f00f1054632f829082574e2414c4079853605c2039c073115205d40ea815102ee0bb403c88a90e42204c09592a302ae20fc0b881d303ba063c55e41779152137403981770375054603c88a9059601cc0a881bb17620bb42ca8ca282a322a43958ffa80f3086410e81b10256054457584d700f2297c176826e80f322a40958aeb09ae0754395818705da092c0bf8079157a174404e862f0c6610c430684c4830f04ac4548221030e42da0a8c8a903621cac175822b045a) (ReplayFast.packedGroup 6 0x2aa06cc30302aa0dc205bc435082e0de422840658002097c27d40518b4220dc3fd83e0800322a409f800300ca000400d80510b7a128416d80d90e7e2364325863111060abc22486db04d6179416b40938892000a032c001003601442e880030b7a04fc39f82d909ae019404986db015b191c37c886b10e642a418a94070155024e03280030b7a1cfc441863100a2162c04992cb0032157c24a823e815712649a4856c8127000c3468193000617643398065003616f439f86310bfe16e417381ed117a0df42b6832509a10196001805128960d6c153868b282d000602885d1003e0194049836d000601442de801f00020bf422b873f08020dbc31887e105020a0c0e286db0dc612d403d80cf0d2a1a6c23d921900be20bc87181430876038c05582f1097e02dc2d340aba4fa4df2049c2e30005019603282db027d019600180510ba2007c0c0810308ce038c44740518006540c9c6400381ce0144032853505be04a43c68d8f0a161f0c3bc813f003604bc1608003013a30743c48875219642cc24c8647018e0aec049841701f20bcc1c980b50ce61aec443812080070144032801b027e14d416f81290f1a363c285812f0f86000c06382ba80070b0429a8d8f0a1602ac07c82f302f602d420b80032686034c05683931e4a19cc44391a8825f0bfc1128617018a440c15d41298bae04fc00d90ad2196126444c82b505b20b6c3728781215a307466381df0f4e08e464e409398421744186405180ca04fc00d80ab049e0b6c02885a50a7e4d2407c878d0f22465c856887f2166331c0998c9e80ef180c300861880a3093c27882fb0036317c9d385c9018e151408d848d00ee21ec3c692eb193e360c9f285ff0ce602d4078930d298a53fc0e08051086101de26b82d90dca1e04856937d183a42cc66380e5013a0f0432485d10f96080420681c70eb61e9a032c01f00ca039c09f807701260bc42d182d505364e9c3c0850d197618a2049c13f00ee0b6c1218c9d053604fc03b824305b6039c64e878d0002019415d80c7056d01de00f812f097e168c09f807702521744013800102e20bdca3f80930a1904be03b81290ba2009c663886b215204bc098852b01261342098c1290ba2283a097c0e703cd01de09485d1027e039c032812f003e00040b882f7027201da097c2d5003e12fc167800102e207242bf82f1014a1354074812f07e604c2094c0e7003e04fc000817105ee0bf40328135025204dc09c85b5016f0b5405b857e8273007c1bf940903e211f209bc2f7003e0bc415a81f1061104a609a801f01ce06bc09a82d1027e000400f80c701d23ea404e81290efe1e2485488750a560c64865851c826b007c07380650932133403b93a7018e1342091c01f097e10b418182d480cb0194073d389027d019609f806504860b8400f899305fa11fc073840902be068c68d816501d60bc42d1865d03a64e9ca4e8085031614343f981c081cf019417e824305c2007c07392cd01c604d409b82f10b4610b4934828501021ddc091413791321de41cb82df082e0a140408122826b019423f813511321e3412182e104d205ac0008397056e103c24985391006465209ac01f026d039e032847f003e191c0738135026f0bc42d193a70a1a02a428f41358cde197432382fd04860b84859923710e6038c18a81390442307404e824524a2086416181f30b5a18b411b819081cf0bf412180e71132217c14d82df0622105a073c01f05e2168c2169269050a08b442e86c4815b00e405680d280cb0c7c00f800102e20bdc31c813500ca079c1784065803e00040b884f12a7e055c12884bf099a13a42719237216648d49d380e701ca21ac43880a109a242a443b84bd0eb201946c1813725d6327c23d80590aee180433a86c509fa08bc2554135803e0c7c000817105ee18e432382c92a7e007c000817102ae094425f84cd09c64e9c2688539026a17fc0d492eb10f648ec0b08198826b000409a81990e26086c0e88627031a1aa42cb419985b20d843bf886b025e1bdc04e93470ba2503c92c41358c5e18c42e88135198e161c0cc886a84a30bf41688d1f04a21dfa18fc8a9003e0c7c0814385896a53220a9c3b709f2054a1c1c83100121d32182c1cd060a02e425d42378cde08da0c9c73f0b7a18c431986170c1e064a1c0d2b3283618ca1bfc57f281215d21bec499079614d2109c213052d0dee2078095026a4cd4a5f824d0b8e1182149c5c117be0a4a1a8c27b04b60814701423b86a20dec6b9823b17ed0dee13d823117fd0d461a88bfa85734fec15c863286f313c41fe42f385e6305a1bbc22908a10dd611483f886e710e42b881cf289e0b021b8c2c127fa15c21b7c095031a10021b6c4cf141e141a1adc7250b7a141431888830c960d6a1b5c4d9093a10a420c842729b50da615a841702aa1262162c369058a081412d905a86d34224836823d20fd059e0b3922e84df0f240f4c1e9040500368139039001a37e201ac0350671018e03188b884af095c8308e0504de415212bc369001a095c83a43699c1e092c70b436588aa474a154c3e50839080e1018a8485430a8411e82a886a708d478681131eb90d466b782351b150d3e19e8e01208a098c11a9037239a412a1a6c143014203942764347869a0d1c13f827d1bf90d368138df9051240ea1a3cdf5046a40aa19ece01205e)) (q (ReplayFast.packedGroup 6 0x6a024c1f30dfa01ac0f880490ba2009c0738107008e001420781db0fde0784057942a83e701243138107008e00140f941f18092189c0838047000a07c40f9c23b009a475c20f85da83e3012437d80e7020e011c2e8800500d61bf41b3922f023e14c401381e1019e3c520f0c4c90fde071c1de83a88093189c02380490a4e1584026806b02960d9a0cac3c50d0501263138107008e188c0ca81e1009a44dc36a804883c31bf40678f150865077e68681ba8037011c0eb86fd0035056602380ad03be078400b91150e9a03bc3138023008a0be40ff820304ca01fc04081f11cf23e1c783908902b20d343ca41f18666098c1e38e7083bf02b402380d103be146c0eb9115007e44dc17c81ff04060c8c1308e71078e41fa0efc0cf01a2011c80790751cf23b1c02e809103be213c31290611192422c05d8771107a47cc31382c483bf41d480781d7210e445401f85731f0e0d2465f85650f3a20d4820852c817b048c0948bcd017a2f2a0ebc1df03ad07be06c83e307ba189c25c811c83c3095c1a8825703c2381c11e8e1083db160c0ba41e184ae098c13f905683bf078411881de83c3078412d820520b107860f0906283cf01f47a441e1849641da0efc1d704ce0a1c82a412781b2049c86741db881e071a00fc01f02f21644029400d801a076c13f82f483b737d413d90288197076c0ef825b0195077e813824b2061076e8199039047a40a20ebc1d720c2415c130906a83af075c83a8255210d075e11e827d20f90006195800082cf059c00041d386d600020e7c2ad000107261528000838f3a7c00041c185d200020d7c1ef000106ae20d8000834f3a940004199834e00020cbc661000105b60b6800081db03b400041958cc600020c9d1630001064623b8000806f00dc000418b83c200020c0c56f000105ee2ca800082f30b4c00041758a7600020b8c867000105be3be800082d71f5c000414d829a00020b2c25300010586321800082bf184400041578c3600020aad1ed0001052e3db8000827f22c4000413d99ee000209cccf3000104de2798000826b12740004133892e0002098c4f5000104be26c800082531cdc00041238e560002090c4f70001047e39e8000823b146400041078a2a0002073c5110001036626d80008197081481240b78a1e0002056c13d000102ae2bc8212812b000426d91050196219a049c00109ea01ac070846e80cb20c40c740478a2e0002021c4910001007e64a8000803b127c000401b8002145c00b40038356285a000c13f2712000c39f8001008618c405680030e7e010c20380ab0c5e024c040801b00ca000400e811f08ae1d2410f837300064a1424c856d02f24f3411c9416803b006c032801f003a169c16081cf05f613c445e401d80061cfc02186310b6618bc04980ab080e02042e88027057e007c5f58537003a08a40e080cf1bd50076001873f008618c42d9800102de048c00d82b509ce13c40ba401b8006024c078801d003602ac39f80430c6216ac317806501f215c405b91ad008e025424683750a8902de0018093003a14d439f80430c6216ac317856d003617440138003003e501c3bf840f092a42a46c184f92a5602d40fc91af24420dea055c0930006000405580f101f2007421a40ab8002000c39f80430c6202ac056c04705b623641578669084502ae000841705f613c4055801f016e10b2055c0010006007c216873f01cd024e02180030e7e000400f80ab015a036417b8093085a10d407d81ed01cf264c45e84508127010c05580fb00061cfc05680d905ee007c07382f10a6a264c04940e780061cfc0218407010202ac13c81da81b3000c39f8043080e02ac13c8065000210e416080fb01b102b6001873f0086101c055827900ca000407c80ad08720b0406cc08103b502b6001873f008618c4032800104e64a1c08680f9015616cc0ca80b51436105c1ec878f0f8a0acc228804705b6236433482af235502ae001873f0c6216cc20380650002116c1dc80ab0bb2043494385c903f6033c0ca40ab80ca0ee4000845b00061cfc22b899302de14cc18184d0812712640f688bc8087000c05580ad0e7e0004021804705b6236415780930b66188412382a281270004001809303ad010e001873f00ca000405692bf003602dc06c82dd06360ac402181210c65036600080ad003602dc03292bf0bfe04741ea40ad800602ac39f806500020bf422b8181132602b406c829501e21b5410a8381020e04a42dd86cf063a039a094c0650002007c1ea842d08b610e422884d70ee9041e032801f091616a427381ed02e9039e8888001003e039c0748edd06d2055417d81ed10f210b2073c06500020ddc0e740d985fa060405686990e7e264c22b886d032e4d6414580110012004c06981c3029602ca056c2a70412159c14740ab80ca000400180ab05fa060434d82a704120a3c083886c815717fc001873f01ce1884055822701b2024c36d40ab81ce1714001873f003e02ac02388d90bfa14bc2b186668157039c00085ff015a4384055412186ba50549c040ad8006039c10f86210e7e519400d82d909ae039c2e880ac81cf17fc001873f000218cc073811d05ba1f34158831a823b000493880aa81cf000c39f86330b660baa06cc00106be54fc055c01b00ca000405b80ab056a1234a2784e6815703640e7856d023a) (q (ReplayFast.packedGroup 6 0x17b4449405b826a011c00e805b017a14a433782b8817b04d400e804700b600e40478069070a010c05f802f017a155c06580af047a09f480440cb808600e409a801d008e00bc0478069017a4ba412e805b0aae00441c280bf019e02b423d80e50196290c516889b147d03960d682a0819701ec09784d504e206c421d80e324fd02f61c280bf01a2033c18e80ad0c66449412e8075017a032c0f2889d0405032e735823d1ce902f60f180b304060f140508fd11e9a416c0208ebc80eb01d405e80b3878e07a203ace51047a394a02dc05b0d6605ca02dc631085618ba01cc135003a011c1a7402f808e00bc01c81350086007405b834700b601d42c68587234220c406985c1002202cc2ab855d066218bc0fc82a9088501d6023802f0072019609a818e80b7010c09a800900c900e60178047008604d421480e503e100be0238135070a04d40218047017e0344067831d03aa02b4017808f23de008c01e825d028600e41cf8345030e080c0d080e902ba1e5473f807500b63b040308e9280b702840f383c9014201f47ac4039803a03ac09a903b0072155c3f44039826a00bc0478043008e02fc06880cf063a03ac077881300723b2483b805d021e404201cc01d026a155c2e080390a5d00be023801d008604d403480cb017e034406780ad0c6618bc2c185c10aba202412e83450406527c08b8e651d723f34017819f00b5045e08b826f1cde38a40ad8e4c822f41e4765815b1fb9032e034804f026a010c02380bf01a2033c18e80eb022e40447988eaf1caa3ffc7da90070c420244018858102fa032a08bc0eb026a010c18e80cf01a2011c05f804f00d20694087cf571d9239ec83190771fb61604048820b0062032a077c0d1019e50547f6825d1cbe3ad4813903103ea3efa05fc06b017d03ae2cc80470c6604d402180eb0dfa03bc047806b0302042612a907a81df002405f831281d7011c2cc8633008604d41a38429226e039636a844281b7036c1a1801d026a17048e681ec81b7011c05b80278c6618c42e880270a01031e063823d04fa40d2063d02b04c2409205fd257245e18c205ed00b047a400a052c06b0dea48ba03fc0470c650116022874d02560f5a03ac14301ca029405084890f360572038c0551dbd0006035803f0001015620c803680a7014c130827d1df9014e781823d1e01012e775823d1dd900ce0488040803f420c11a8e14803703ac0e7401585964f4a006c2cb1021002e00a800b019e003409e83a102e1003600a800b001a00fc1a4852702c604c4097811d015a00cc0ac40158016003400a80c7109d0056006800b002a031c0e44015802a04dc006800b007e103c400808f000a006c88a81bc803704dc40080e1007e0d0c093801f020a441a00ac40f001a002c01f8069011e006c0c2804b220e062407080152a55012e006800b00d2006c07081c901b2034400283348037002c006803f00d2023c0708137081e21540cd818d002b014c002856102cd002e006800b01a60114025801b026200141d2816d06c60d24111801501b61d343038117046a0152025c01702e21d3200dc00d0016034c022801b0692149ca9481c30016034c00d800d008a1d3411d8131000a475c21783e50c59006e425800d0016034c0978131023a001409e801b00ea1894006800b01a60f4c1df8131000a08ec21781bb021e012c1a983e11b72379470e87f70fb63382025c23104f6196a019c279050a02f200dc12508260f5a005c00b07ce04c40668071013e0fb4097811d000a13240c884130b1a096400d862c8017012c066800d002e156c061807f013e0d240058197025e055c42985850065002e00b855b069203bc00586d503be09ec12d8dc3022a3742025c04b017e04bc0ac8154817f012c03fc01702ea189409c404b809637bc5fe8bfb019a00341f680711c4201fc425858d1bca02fc10681fb222a4464040c413006d01fe0258bfd17f6052a025c11f00e2012c11a807f010216340858d8d025e104c0844081819a01c404f800d07ce02042ad828d032102061f380cd00e2027c6c6819080ff012c066811f00e2027c006807f025e103c225407f80e216341b383530a4e04c410e404b810201fc066811f00e2027c1f6800d1ae2403c73c908b02de3f640258183245a06ea0c1d0891ae20334038809f001a060c0b281dd0035060e09780710bee04220b7cd711096052e1f38190823f047c81941458c4a057a08fc263207103f6310813c81f315540f18194819703cc0a284890f4603e40c1404180ba082c21e80bb01fa1dcc3f68062801b00340688041019502f608f80bd170d03fe0a98ede8083052c0f7804080b7082c048805b01fe3e1c0f18747185e4194310906681ff082c66981b9007a07648d482331e9203fc3d8414b83ae0134035814b01a2027c002815f0036059e0b3862c82bf04c4097811c8297013406884588083161c0af81650296076c00d86250ab200142078137025e0d8c24d80190cba18f4239804101b6027ca0185da82bf04bc2c3883124ae1634098815502be05bc00880091832189405983f71e2a352c0e3855923d6004ca6281d083f736d46ed888b1c3907e615582bd080a07f4a9e41f39e9e08f47ad41f1896a0d220f0c07b088608d430e410980e20cdc8fb40018f320002057cfff200209847fe404980e2042200dc0490c4e) (ReplayFast.packedGroup 6 0x33c0ce80d1003900168228001007e0014004803900ce03840084009800200fc03380050012038401b884e8013000401f8009208900fe22e80be8077033c767403582ca339a014c1610001002681b823d205d0006004800102ca02fa000c0010012059401d806b019e06740dc80d100be00a400ed05f20f6403476280f91ced00060b28009000a000401490368003002c04980008023002c01f8419016e020c3194009801600242cc801f0022386c13e8e0d003a44540b2800f109606fa00ece1b04fa38346068599003a007a008c59900210076002801d06ca11ba008c289046a00d4834400980823034711800b003a001402280491c2a0d940b2800f10621634425819d002200240278dbb1bd2012c1f28e250af637cc8ef8c2f184a36da025c00f0b6e04bc2268055099101260b28028808b01047118c0d1c360014022832d006f156c01b4045801600740208e23181a0014022836500a101060058041067a10a4221404581b200742c3804506ca01248ed40418082012c19e40518b0e036476f83b70c42054c226404b84c6002c002802b0852156c02580511ad600de0ba803700ab10440d4405184c610a40258113003a0d94214800519060144022c01d06ca036431080452429012e3a6800902ca044c4188f04808309fc0058059006b10a40f0402b9eb600d40158f4f1932326c020804b1ea6096c02a8f5e8097012c020802b1e9e326464d8bf31bae09ec7af80570c4201c202bc04b00563d3c0208c9b19322fcc6eb827b1ebe00741b28051819218ba025c04101b20efc0158f4f1932326c7b0823504c208c46eb8f531ebe109c90c8065014a3d947b3819d1ec6151c35c857700a1010609a8138807b0174109402b805600d406c804b065e326413f80411bae161c07f803c805700d406c83bf00960cbc64c8c9b00f2375c015807307363d4c02b8f630b0604c476f83b7006e155c9088019042e18fc7b38f650afa154c69391b90531015e02b8035077e02aa03cc03500960e9c09c404b82c2012a039cf5f02c2081201ac15f02c200d46eb823504fe098c7b08f4f1ea605941c1403582c201cc0008f4f00961d2c790803501a238da01ac555078a0f843fc90f5006901ce7a9804104c2213c7b0403381f60222014c00b011e0d2c0148073016e01e403f87a1010a09845fb80331f0d02163d08bff0066377203fc029011e002c2e9800e80f30d2c014808f001601cc00780b704c609dc6ba8d73038a00ce0059115019201fa014c00b069600a404780328053002c0078029016e10642db85af049a04b489b86270daa10a404782e48053002c0148013010900a6005800f0b6e16bc12680b706963ea425983d300f200a2047c0cf0016025405b834b2322023a04ac34b012a026c009803b8076002a04dc34b242d023e023838481132a242708b9280070674a0d8002810b011c3174075808e4112035c00f00150196035921c8053049426340218bbe16b401040138166051409a8625010a00a4418925700260b92014c0850b06051400785b7049a02dc09a8625025e188401480650e9a0bbc20c8009013e0c040694029815a213c01481b701a2033c02f81ff011e01d40579069022e405a042c0b3028a53fc042808880eb0d140f28074811305140e9800f026a1894032884b07da20c496788cc810b160c00785b7049a02dc04281b901a2033c044809f049222b4136809b0cba172c32840b38c4218940a28135001e46842db86d5069202b40c791cf01a2033c02f81ff011e02bc73f826f20d102be0598e6d047a39da047d091210a08f48394081881e391203ed0a910ee31249758b8a80f3030c0c94069824604840b54063882218f40d5405ba0f6420c13e905e80b3383411a907080a73b7c22c80cd01f900f6035922f019e04f201dc03b0079012e7ad827d1ec100f6023803c808307cc7a9403b808e00ec11e827d210500f60c08109211d00ce023818e803f00f400f803304c6388a01ed08f20f609dc70d403384c2007a007c00f01b600ca01dc1810073417c13090708067003c22c800f01b6033402380b7001e009c8ed86211dbd00be5048a05140e242c4ff402384b20494040400f808e04d401c838501a200bc007823d1cb604d4023802f0072010c18e80cf017e0e14019803d04ba003c063823d0012008c7978e9100b23c9c2c0819f23bd008e023813500720e140178043017e00cc0048023007600f412e800f019e031c020823d1d65010609a823d0286010c048805300960104772805982822102029c09100c208f406b807d0a26120c3fb82070fd60f844208355078e03ec0318fd11fa6155c5ef400f808600e4019803d04ba050c01d8023026a011c1c280bf01a2033c18e802f001e014c02d827d0aaa3b0c7398f51078a024402c80d7067e0ce202dc143015e41647a38eb71cc6016406b8cbf01221492007c043007204d40238385017e4094021802f026a00e418e80d1008e02fc0078039006600f409a8047070a010c05f80d1063a02b400e82931012155c0a880790405003e79d800f1cb900ce09a804700720e1402180bf019e00bc00e8033018e2054065400f878a003a019c039026a023c0348047070a010c05f80d1019e0c74017801d00b602f401980cb82ee1702019c0cb210608f40578fcf1e9639a40198eba819709f4130905e817b)))) (q (q (ReplayFast.packedGroup 5 0x409980ed020601a400394090012228c58e840f02f61e340078b4d05e602d493593db0b9e0d5c054860900360ca4001400f815a000409980ed020601a40038009081e502458e88a310a21ffc054847f0209002e000813306ae49ac38e80cf0005002600082fb0315001e000800701a20402003c001067604d4029804c8007000c0b88003002e036406681750c424852001c01d0022005c03680090032042c09780df086e000c36881548007002c00880cd015a01b400c810b01ba000436a8017025e004c03485ad000e02cc0aa800f051e189c3638003029e0304017400b8016000200cc15700230044083815e802300740088465026e01b400b813b0ab60004397824d066e132404c84a30ab60004397806310a60062008c06d002e04ec2ad80010e5e09340859181025e037c031843700321b2409083bb002100760e08016802704349ce80df1c890046085812f060d003e09880170276156c84d83de8013020404b40078b1200042df81c1018a488a002c0071bf2033c004936b0009002681d8fed2062003c0048001002e033c043808d0ae6000475a805d01220a5c3f687f10ee61e9405d8ce1040e083c7df886d207d003e004801701a2397a004c007008e001470d400780f6001c004813a801716fc00b40078002002c79e8d171a2a01ec09a8341002e40e408c8ef7208a189407383f5085e0264003400b81e201ec03a8606801304d4000c00b0026002c023800f0002002c023800902fd00068d08000801f002c0238005031e0026005800f002244540058009003a06fc023801f19ca000200ec00b0027011c0024011802202dc00540118012002c02380268013156c005800f0b5e09340218419016e0044313812d00121d32008c00b008e002c021862f0026156c05b8005001e16bc12684190046034c1eb9191001620ec00040098daa0002002c0050016033c01480350332069c1cc81c6800b004401d800900ba00141d38011211e15cc1d190691b0e022c043808d01a200e473f401181a200ac0048005074604cc1d38087019e042c00880d500ba0d648388e8500620f14048803d003a0a72015c0cf001200ac030800507460e9c0458087011a034404f8037211e41a47678e7f0ae600e601c83c9212200fc3f88296807f423c80b87a50eaa338465f8fe11f0e158c383858f0c6100e604880310a92405c14c87e30fce1db43aa8a03014e32fc0ec909125d23e1a01bc06100220d648388e8500620f140488291007a0a7407a801d8a4602c2008ced11c56337475f4009800a0e741d183a720f6417c8418cdd01a239da002c001007e4114002832f047a016c8e78fa3001e) (ReplayFast.packedGroup 4 0x1600182cb000a0bb4000814d00d2001c43092010fa61f544df8bcd176642a43c090ad09e200540128caf27ca15dc55380f701e606d445a8bca800b000409a800305da0534034813701da103c165830f0fa61f54665817b17ad000e0008069000e02b40018009001e2e145c584d501f613bc2438111163a08ac08188a310a200143c6913d00222d32002c001026a04bc2a781f7000a09d47aa401185c2000403480ad1892348c173829f016a073405c8317220601bc0e5400f8012000c0008069000e02b417d8c5f274e2d245bf800f020606d40948a8719761dfc43b807d193e17fc339862f0c6217a4010400f800602b40038009274e2dfc62f8b49023650245438b15001e0c1456d400f815a001c00493a700062dfc08d8a8718be2d24a048b1503460b644af82fb0dce0004034800f0efe1e24854887700fa21d49f28d83193e18043018211216603cc33a87c70c9a0b1a007c0a9000204d49be8c1d013a06cc122800f10f61e340f592eb27ca360c2ff8115016a2f8c67d937924cd003e0008135025e48ec0fb8169029100260018001029a01a400380ad170225ac5c98b8709aa0bec07d88630a5600cc8cb8b190f1a1e440da82e1215a21fc08190db2166331c64f8add0a9a18d403b40038002053403480ad000600245c94003815a)) (q (ReplayFast.packedGroup 3 0x2ed200ac6e70006001417682cd09621f4c0a3802c802700440018005000201a416593610faa004c26b83db02f62cea009c00305da00040348007168a1d045e1400f801e000c002800100d2004455488cf005a2aaa007c0030596000409a8069026e103c9b087d30faa332c0bd8ab68017000c0038001026a01a4428800f026e103c43087d30faa332c3c0817b1786167c071813f0cba06a400540118616000a007c0030596480412780090002000c0348bcf0bc212c2004c0030596001c00282ed0dce13c419393a718be00540128321001a1f4c33a80f701e6051c0168bb516ce19fc33280a301422be424482110481) (q (ReplayFast.packedGroup 2 0x2400780030596001c176800100d200449b087d5000a002c6578bc2801742b40008069000e205c0bd8bb6800b000c165800526c21f4c85482ed0dce13c425293e5028e19cc0788179005a0044004800f0006001c1768caf17690026001800705da002c008801309e20054012800d0ce603c40bc80090e82) (ReplayFast.packedGroup 0 0x8135035e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33081 : (runProg 6 (evenMask 217) (s33081,get4 s33081 0) p33081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R Z7646 u88 88),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z5317,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6008,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2802,(R (R (R Z6838 u28 28) u64 64) u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z161 12),Z3886,(R Z7781 u64 64),(R u12 Z161 12)⟩,⟨(R Z1385 u28 28),Z5453,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2249 12),Z6226,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3012,Z7016,Z3012,Z3012⟩⟩,⟨⟨Z528,Z4403,Z528,Z528⟩,⟨(R u93 Z1583 93),Z5580,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,(R Z6474 u88 88),Z2440,Z2440⟩,⟨Z3207,Z7251,Z3207,Z3207⟩⟩,⟨⟨Z960,Z4565,Z960,Z960⟩,⟨Z1830,Z5722,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R Z6620 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R (R Z7511 u64 64) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7685 u88 88),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),Z5353,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2171 106),(R Z6054 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 Z2867 120),Z6865,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4290,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1477 29),Z5479,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2282 106),(R Z6356 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3041,Z7089,Z3041,Z3041⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4447,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5611,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6516 u28 28) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3293,(R Z7319 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z992,Z4602,Z992,Z992⟩,⟨Z1858,Z5776,Z1858,Z1858⟩,⟨(R Z2650 u56 56),Z6668,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3501,Z7534,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R (R (R Z7709 u28 28) u92 92) u104 104),(R u65 Z66 65)⟩,⟨Z1278,Z5387,Z1278,Z1278⟩,⟨Z2197,Z6094,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4326,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1498 93),Z5515,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7137 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z830,Z4490,Z830,Z830⟩,⟨(R u106 Z1753 106),Z5646,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2521 113),Z6550,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u120 Z3310 120),(R (R Z7347 u28 28) u92 92),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z1039 u92 92),Z4682,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1934,Z5815,Z1934,Z1934⟩,⟨Z2678,(R (R Z6753 u28 28) u92 92),Z2678,Z2678⟩,⟨Z3566,(R (R Z7582 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R Z7741 u104 104),(R u1 Z103 1)⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u106 Z2984 106),(R (R Z6987 u28 28) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z455,Z4362,Z455,Z455⟩,⟨(R u93 Z1531 93),Z5541,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6434,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3103 u92 92),Z7209,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z922,Z4530,Z922,Z922⟩,⟨(R u103 Z1808 103),Z5679,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3341,(R Z7387 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z1106,Z4706,Z1106,Z1106⟩,⟨Z1975,Z5976,Z1975,Z1975⟩,⟨(R u120 Z2763 120),(R (R Z6807 u28 28) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3633,(R (R Z7611 u64 64) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z7654 u88 88),(R u65 Z19 65)⟩,⟨Z1152,Z5326,Z1152,Z1152⟩,⟨(R u45 Z2095 45),Z6020,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6842,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u72 Z179 72),Z4254,(R Z7798 u104 104),(R u72 Z179 72)⟩,⟨Z1404,Z5461,Z1404,Z1404⟩,⟨Z2259,(R (R Z6250 u28 28) u92 92),Z2259,Z2259⟩,⟨Z3023,Z7054,Z3023,Z3023⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4418,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1606,Z5589,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6488 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7267 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z969,Z4578,Z969,Z969⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R (R Z7515 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R (R Z7690 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z1202,Z5362,Z1202,Z1202⟩,⟨(R u106 Z2177 106),Z6062,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6893 u104 104),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4296,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6364,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3045,(R Z7099 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4452,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6524 u28 28) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3297,Z7328,Z3297,Z3297⟩⟩,⟨⟨Z999,Z4610,Z999,Z999⟩,⟨(R Z1865 u104 104),Z5781,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2654 u56 56),Z6680,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3528,Z7550,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R (R Z7718 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),Z5405,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨Z2947,(R Z6959 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u103 Z345 103),Z4332,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1502 29),Z5520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R (R Z6408 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,(R Z7146 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4502,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6558,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R Z7354 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5856,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6758,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3591,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7747 u64 64) u104 104),(R u65 Z117 65)⟩,⟨(R Z1355 u92 92),Z5429,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2233,(R Z6166 u64 64),Z2233,Z2233⟩,⟨(R u106 Z2988 106),Z6995,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4369,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1554 29),Z5548,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z6448 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7227 u28 28) u88 88) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,Z4536,Z926,Z926⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6594,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,(R Z7489 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z1114,Z4723,Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R Z5984 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2771 120),(R Z6817 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3642,(R (R (R Z7633 u28 28) u88 88) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7661 u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z1164,Z5330,Z1164,Z1164⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6030,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u120 Z2820 120),Z6849,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4262,(R (R Z7811 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R Z1409 u92 92),Z5467,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u106 Z2269 106),(R Z6262 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3030,Z7058,Z3030,Z3030⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4427,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5598,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2471 80),(R (R Z6498 u28 28) u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,(R Z7282 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z980,Z4583,Z980,Z980⟩,⟨Z1838,Z5750,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6640,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R (R Z7520 u28 28) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R (R Z7697 u28 28) u92 92) u104 104),(R u1 Z42 1)⟩,⟨(R Z1223 u56 56),Z5371,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u106 Z2182 106),Z6074,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6910,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4308,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),Z5502,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3049,(R (R Z7117 u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4466,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1733 u42 42),Z5623,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2512 113),Z6534,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u120 Z3301 120),(R (R Z7335 u88 88) u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z1008,Z4615,Z1008,Z1008⟩,⟨(R Z1869 u104 104),Z5788,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2663,Z6721,Z2663,Z2663⟩,⟨Z3545,(R Z7565 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R (R Z7730 u28 28) u92 92),(R u1 Z89 1)⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨Z2964,(R Z6972 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4346,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5527,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6416,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3089,(R Z7162 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4511,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5667,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6567 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z7364,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),Z4697,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨Z2734,Z6770,Z2734,Z2734⟩,⟨Z3613,Z7592,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7758 u64 64),(R u65 Z127 65)⟩,⟨(R Z1359 u92 92),Z5434,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2237,(R Z6188 u88 88),Z2237,Z2237⟩,⟨Z2994,Z7002,Z2994,Z2994⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨(R u29 Z1564 29),Z5557,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6456 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3158,(R Z7235 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z6604 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩,⟨⟨Z1120,Z4728,Z1120,Z1120⟩,⟨(R (R u103 Z2024 103) u104 104),Z5992,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 Z2775 120),(R Z6826 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3651,(R (R (R Z7637 u28 28) u88 88) u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7668 u88 88),(R u65 Z29 65)⟩,⟨Z1190,Z5338,Z1190,Z1190⟩,⟨(R u106 Z2164 106),Z6046,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2827 103),(R Z6857 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4274,(R Z7852 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5472,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2274,(R Z6290 u64 64),Z2274,Z2274⟩,⟨Z3034,(R Z7083 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z580 12),Z4435,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u80 Z1648 80),Z5605,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2482 u104 104),(R (R Z6508 u28 28) u92 92),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3261,Z7310,Z3261,Z3261⟩⟩,⟨⟨Z986,Z4588,Z986,Z986⟩,⟨Z1848,Z5756,Z1848,Z1848⟩,⟨Z2628,Z6656,Z2628,Z2628⟩,⟨Z3491,Z7525,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R (R Z7705 u28 28) u92 92) u104 104),(R u65 Z62 65)⟩,⟨Z1254,Z5379,Z1254,Z1254⟩,⟨(R u106 Z2186 106),Z6084,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u49 Z2907 49),Z6946,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4316,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1494 93),Z5509,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,(R Z7129 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4476,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1737 u42 42),Z5641,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2516 113),Z6542,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u120 Z3305 120),(R (R Z7342 u64 64) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z1031,Z4620,Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z5808,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,Z6741,Z2669,Z2669⟩,⟨Z3560,(R Z7575 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,Z7735,(R u1 Z99 1)⟩,⟨(R Z1330 u28 28),Z5417,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2222,(R Z6138 u104 104),Z2222,Z2222⟩,⟨Z2976,(R (R Z6981 u64 64) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5532,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6426,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3099,Z7181,Z3099,Z3099⟩⟩,⟨⟨Z906,Z4516,Z906,Z906⟩,⟨(R u103 Z1797 103),Z5674,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6574,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,(R Z7372 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1095,Z4701,Z1095,Z1095⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨Z2753,(R (R Z6795 u28 28) u92 92),Z2753,Z2753⟩,⟨Z3618,(R Z7605 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R Z7771 u104 104),Z139⟩,⟨Z1380,Z5442,Z1380,Z1380⟩,⟨Z2241,Z6198,Z2241,Z2241⟩,⟨Z3005,(R Z7009 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4386,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1568 29),Z5575,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3183,(R (R Z7241 u28 28) u92 92),Z3183,Z3183⟩⟩,⟨⟨Z941,Z4551,Z941,Z941⟩,⟨Z1826,Z5714,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z6612 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R Z7503 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z1140,Z5313,Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2779,(R (R (R Z6831 u28 28) u92 92) u104 104),Z2779,Z2779⟩,⟨Z3690,(R (R (R Z7641 u28 28) u88 88) u92 92),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7647 u88 88),(R u1 Z4 1)⟩,⟨Z1146,Z5318,Z1146,Z1146⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6010,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2805,Z6839,Z2805,Z2805⟩⟩,⟨⟨(R Z164 u8 8),Z3927,(R Z7786 u64 64),(R Z164 u8 8)⟩,⟨Z1386,Z5454,Z1386,Z1386⟩,⟨Z2250,(R Z6230 u64 64),Z2250,Z2250⟩,⟨Z3016,Z7017,Z3016,Z3016⟩⟩,⟨⟨(R u15 Z531 15),Z4404,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1590 93),Z5584,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R Z6476 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3208,Z7259,Z3208,Z3208⟩⟩,⟨⟨Z962,Z4567,Z962,Z962⟩,⟨Z1831,Z5723,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6622 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z7512 u28 28) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R Z7686 u64 64) u88 88),Z35⟩,⟨(R Z1198 u88 88),Z5357,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2174 106),(R Z6056 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u120 Z2868 120),(R Z6873 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4292,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5480,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2293 u76 76),(R (R Z6358 u28 28) u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3042,Z7090,Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4449,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z6518 u28 28) u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3294,(R Z7320 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z993,Z4603,Z993,Z993⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨(R Z2651 u56 56),(R Z6672 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3505,(R Z7538 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R (R (R Z7710 u28 28) u92 92) u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z5388,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z6096,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6952,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4327,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1499 93),Z5516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7139,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1755 106),Z5651,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3313,(R (R Z7351 u28 28) u92 92),Z3313,Z3313⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z4683,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1936,Z5816,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6755,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3574,(R (R Z7583 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7742 u104 104),(R u1 Z104 1)⟩,⟨Z1352,Z5425,Z1352,Z1352⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨Z2985,Z6992,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4363,Z459,Z459⟩,⟨(R u93 Z1533 93),Z5542,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3104 u92 92),(R (R Z7216 u28 28) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z923,Z4531,Z923,Z923⟩,⟨(R u103 Z1809 103),Z5693,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,(R Z7394 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1107,Z4707,Z1107,Z1107⟩,⟨(R Z1976 u104 104),Z5978,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2764 120),Z6808,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3635,Z7614,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7655 u88 88),(R u65 Z21 65)⟩,⟨Z1154,Z5327,Z1154,Z1154⟩,⟨(R u45 Z2096 45),Z6024,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2817 120),Z6843,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4256,(R Z7799 u104 104),(R u72 Z180 72)⟩,⟨Z1406,Z5462,Z1406,Z1406⟩,⟨(R u12 Z2260 12),(R (R Z6251 u28 28) u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3026,Z7055,Z3026,Z3026⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4420,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5592,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6492 u64 64) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z7271 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4579,Z970,Z970⟩,⟨Z1835,Z5742,Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,(R (R Z7516 u28 28) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R (R Z7691 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z1203,Z5363,Z1203,Z1203⟩,⟨(R u106 Z2178 106),Z6064,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6900 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4302,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6366,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3046,(R Z7106 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4458,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5619,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6528 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u120 Z3298 120),(R Z7331 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z1001,Z4611,Z1001,Z1001⟩,⟨(R Z1866 u104 104),Z5782,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2659 120),Z6694,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3531,Z7553,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R (R (R Z7722 u28 28) u64 64) u92 92),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),Z5406,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,Z6120,Z2211,Z2211⟩,⟨Z2953,(R (R Z6960 u28 28) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z380 72),Z4334,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5522,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3083,(R Z7147 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4506,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6562,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,Z7356,Z3320,Z3320⟩⟩,⟨⟨Z1065,Z4690,Z1065,Z1065⟩,⟨Z1945,Z5860,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6766,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3593,Z7588,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7748,(R u65 Z118 65)⟩,⟨(R Z1356 u92 92),Z5430,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2234,(R Z6168 u64 64),Z2234,Z2234⟩,⟨(R u106 Z2989 106),Z6996,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4370,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1555 29),Z5549,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7228 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4541,Z927,Z927⟩,⟨Z1819,Z5699,Z1819,Z1819⟩,⟨Z2574,(R Z6598 u64 64),Z2574,Z2574⟩,⟨Z3373,(R (R Z7490 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z1116,Z4724,Z1116,Z1116⟩,⟨(R u103 Z2021 103),(R (R Z5986 u28 28) u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2772 120),(R (R (R Z6818 u28 28) u88 88) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3644,(R (R (R Z7634 u28 28) u88 88) u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7662 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1167,Z5331,Z1167,Z1167⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6032,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6850,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4266,(R (R Z7814 u64 64) u104 104),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),Z5468,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u106 Z2270 106),Z6272,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3031,(R Z7060 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z567 12),Z4430,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5599,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2474 80),(R (R Z6500 u28 28) u92 92),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3258,Z7307,Z3258,Z3258⟩⟩,⟨⟨Z983,Z4584,Z983,Z983⟩,⟨Z1840,Z5751,Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7698 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5373,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2183 106),Z6078,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6918,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4310,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1491 93),Z5506,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3050,(R (R Z7118 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4467,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1734 u42 42),Z5624,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2513 113),Z6536,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3302,(R Z7336 u88 88),Z3302,Z3302⟩⟩,⟨⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R Z1870 u104 104),Z5804,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2665 120),(R Z6723 u104 104),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3546,(R (R (R Z7567 u28 28) u88 88) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R (R (R Z7731 u28 28) u64 64) u92 92),(R u1 Z90 1)⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R Z2970 u42 42),(R Z6973 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4347,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),Z5529,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z6418 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3090,(R Z7176 u88 88),Z3090,Z3090⟩⟩,⟨⟨Z883,Z4513,Z883,Z883⟩,⟨Z1789,Z5669,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6568 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,(R Z7369 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1082 93),Z4698,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z5867,Z1957,Z1957⟩,⟨Z2742,(R Z6771 u104 104),Z2742,Z2742⟩,⟨Z3614,Z7595,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7762 u64 64),(R u65 Z128 65)⟩,⟨Z1360,Z5437,Z1360,Z1360⟩,⟨Z2238,(R (R Z6190 u28 28) u92 92),Z2238,Z2238⟩,⟨Z2999,Z7003,Z2999,Z2999⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4379,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5558,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2409 109),(R Z6458 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3180 u64 64),(R (R Z7238 u28 28) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z933,Z4547,Z933,Z933⟩,⟨Z1823,Z5708,Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R Z6606 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,Z7498,Z3385,Z3385⟩⟩,⟨⟨Z1128,Z4730,Z1128,Z1128⟩,⟨(R (R u103 Z2025 103) u104 104),Z5994,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 Z2776 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3653,(R (R (R Z7638 u28 28) u88 88) u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7669 u88 88),(R u65 Z30 65)⟩,⟨Z1193,Z5339,Z1193,Z1193⟩,⟨(R u106 Z2165 106),Z6048,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2830 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z244,Z4276,Z244,Z244⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2276,(R Z6292 u64 64),Z2276,Z2276⟩,⟨Z3035,(R (R Z7084 u28 28) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4436,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5606,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z6510 u28 28) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,Z7311,Z3263,Z3263⟩⟩,⟨⟨Z988,Z4598,Z988,Z988⟩,⟨Z1852,Z5758,Z1852,Z1852⟩,⟨Z2642,Z6658,Z2642,Z2642⟩,⟨Z3495,Z7529,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R (R (R Z7706 u28 28) u92 92) u104 104),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5380,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2187 106),Z6086,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u49 Z2908 49),(R Z6947 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4317,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1495 93),Z5510,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6390,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3055,Z7131,Z3055,Z3055⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4477,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u106 Z1749 106),Z5642,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2517 113),Z6544,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3306,(R (R Z7344 u28 28) u92 92),Z3306,Z3306⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4675,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5809,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2671 120),(R Z6747 u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3561,(R (R Z7577 u64 64) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3855,Z7736,(R u1 Z100 1)⟩,⟨(R Z1333 u28 28),Z5418,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2223,(R Z6140 u104 104),Z2223,Z2223⟩,⟨(R u106 Z2978 106),(R (R Z6982 u28 28) u92 92),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4357,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3100 u92 92),(R Z7203 u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z907,Z4519,Z907,Z907⟩,⟨(R u103 Z1798 103),Z5675,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6576,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3334,(R (R Z7376 u64 64) u104 104),Z3334,Z3334⟩⟩,⟨⟨Z1096,Z4702,Z1096,Z1096⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,Z6799,Z2754,Z2754⟩,⟨Z3619,(R Z7606 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7775 u64 64) u104 104),Z141⟩,⟨(R Z1381 u28 28),Z5445,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2242,(R Z6202 u104 104),Z2242,Z2242⟩,⟨Z3006,(R Z7010 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4388,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5576,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2420 109),(R Z6468 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3195,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z946,Z4552,Z946,Z946⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R Z6614 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R Z7505 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z1142 u88 88),Z5314,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2029 103),Z6002,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2780,(R (R Z6832 u28 28) u92 92),Z2780,Z2780⟩,⟨Z3691,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R (R Z7651 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z1147 u88 88),Z5321,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6012,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6840 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3934,(R Z7790 u64 64),(R u72 Z173 72)⟩,⟨Z1400,Z5455,Z1400,Z1400⟩,⟨(R u12 Z2251 12),(R Z6231 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3017,(R Z7026 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z554,Z4410,Z554,Z554⟩,⟨(R u93 Z1592 93),Z5585,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),(R Z6480 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z7264 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z967,Z4568,Z967,Z967⟩,⟨Z1832,Z5724,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z6624 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R (R Z7513 u28 28) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7688 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),Z5358,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2175 106),(R (R Z6058 u28 28) u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u120 Z2871 120),(R Z6880 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4294,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R (R Z6360 u28 28) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z7091,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5614,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6520 u28 28) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u120 Z3295 120),(R (R Z7321 u28 28) u92 92),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z995,Z4604,Z995,Z995⟩,⟨Z1860,Z5778,Z1860,Z1860⟩,⟨Z2652,Z6674,Z2652,Z2652⟩,⟨Z3506,Z7546,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),Z5389,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6106,Z2199,Z2199⟩,⟨Z2942,Z6953,Z2942,Z2942⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4328,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1500,Z5518,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7144 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4495,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),Z5652,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2523 49),Z6554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z4684,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1937,Z5854,Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R Z6756 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R (R Z7585 u28 28) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R Z7743 u104 104),(R u65 Z115 65)⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨Z2231,Z6156,Z2231,Z2231⟩,⟨(R u106 Z2986 106),(R Z6993 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4366,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1535 93),Z5545,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z6438,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7217,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,Z4534,Z924,Z924⟩,⟨(R u103 Z1810 103),Z5695,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,(R Z7396 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1108,Z4708,Z1108,Z1108⟩,⟨(R u103 Z2015 103),Z5980,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2769,Z6811,Z2769,Z2769⟩,⟨Z3639,Z7630,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R (R Z7659 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z1155,Z5328,Z1155,Z1155⟩,⟨(R Z2107 u42 42),(R Z6026 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u120 Z2818 120),(R Z6847 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4258,(R (R Z7802 u64 64) u104 104),(R u72 Z186 72)⟩,⟨(R Z1407 u92 92),Z5463,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2261 12),(R (R Z6252 u28 28) u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3028,(R Z7056 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4422,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5593,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6494 u28 28) u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z7272,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,Z4580,Z971,Z971⟩,⟨Z1836,Z5744,Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,(R (R Z7517 u28 28) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R (R Z7692 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z1206,Z5364,Z1206,Z1206⟩,⟨(R u106 Z2179 106),Z6066,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6906 u28 28) u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4304,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1488 93),Z5500,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3047,(R (R (R Z7107 u28 28) u88 88) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4462,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u120 Z3299 120),(R (R (R Z7332 u28 28) u88 88) u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z1002,Z4612,Z1002,Z1002⟩,⟨(R Z1867 u104 104),Z5786,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2660 120),Z6696,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3533,Z7555,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R (R Z7724 u28 28) u92 92),Z87⟩,⟨Z1304,Z5407,Z1304,Z1304⟩,⟨Z2212,(R Z6124 u88 88),Z2212,Z2212⟩,⟨Z2957,(R Z6963 u104 104),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4336,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3084,(R Z7148 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4507,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u39 39),Z5662,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,Z7357,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z5861,Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z6767 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3595,(R Z7589 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7749,(R u65 Z125 65)⟩,⟨(R Z1357 u92 92),Z5431,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨(R u106 Z2991 106),(R Z7000 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4373,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5550,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7229 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z930,Z4542,Z930,Z930⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨Z2575,(R Z6600 u64 64),Z2575,Z2575⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩,⟨⟨Z1117,Z4726,Z1117,Z1117⟩,⟨(R u103 Z2022 103),(R (R Z5988 u28 28) u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2773 120),(R (R Z6821 u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3645,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7663 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z1170,Z5335,Z1170,Z1170⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2822 120),(R Z6855 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4270,Z7818,(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),Z5470,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u106 Z2271 106),Z6278,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3032,Z7064,Z3032,Z3032⟩⟩,⟨⟨(R u12 Z569 12),Z4432,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5602,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2477 80),(R (R (R Z6502 u28 28) u92 92) u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3259,(R Z7308 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z984,Z4586,Z984,Z984⟩,⟨Z1846,Z5752,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z6651 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z7522,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7699 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5376,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2184 106),Z6080,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u49 Z2895 49),(R (R Z6921 u28 28) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,Z4312,Z300,Z300⟩,⟨(R u93 Z1492 93),Z5507,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R (R (R Z7120 u28 28) u92 92) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4470,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z6538 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3303,(R Z7339 u88 88),Z3303,Z3303⟩⟩,⟨⟨Z1019,Z4618,Z1019,Z1019⟩,⟨Z1871,Z5805,Z1871,Z1871⟩,⟨(R u120 Z2666 120),Z6724,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3547,(R (R Z7570 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R Z7733 u104 104),(R u1 Z91 1)⟩,⟨(R Z1328 u28 28),Z5415,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2220,Z6134,Z2220,Z2220⟩,⟨Z2973,(R (R Z6974 u88 88) u104 104),Z2973,Z2973⟩⟩,⟨⟨Z406,Z4350,Z406,Z406⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5530,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6420 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3092,(R (R Z7177 u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z894,Z4514,Z894,Z894⟩,⟨(R Z1791 u39 39),Z5670,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6570 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7370 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),Z4699,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨Z2743,Z6773,Z2743,Z2743⟩,⟨Z3615,(R Z7596 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7769 u104 104),(R u65 Z129 65)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2239,(R (R Z6192 u28 28) u92 92),Z2239,Z2239⟩,⟨Z3000,Z7004,Z3000,Z3000⟩⟩,⟨⟨(R u12 Z516 12),Z4382,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1566 29),Z5572,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6460 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3181 u64 64),(R (R Z7239 u28 28) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,Z4548,Z934,Z934⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z6608 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3388,(R (R (R Z7501 u28 28) u88 88) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z1131,Z4731,Z1131,Z1131⟩,⟨(R (R u103 Z2026 103) u104 104),Z5996,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2777,(R (R Z6829 u28 28) u92 92),Z2777,Z2777⟩,⟨Z3675,(R (R (R Z7639 u28 28) u88 88) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7681 u64 64) u88 88),(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),Z5342,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2166 106),Z6050,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2831,Z6863,Z2831,Z2831⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2279 106),Z6350,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3037,Z7085,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4445,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R (R Z6512 u28 28) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3291,Z7314,Z3291,Z3291⟩⟩,⟨⟨Z989,Z4599,Z989,Z989⟩,⟨Z1853,Z5759,Z1853,Z1853⟩,⟨Z2648,Z6660,Z2648,Z2648⟩,⟨Z3496,Z7532,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R (R (R Z7707 u28 28) u92 92) u104 104),(R u65 Z64 65)⟩,⟨(R u29 Z1260 29),Z5381,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2188 106),Z6088,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2921 113),(R (R Z6948 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4318,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1496 93),Z5511,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3060,Z7132,Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4478,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1750,Z5644,Z1750,Z1750⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u120 Z3307 120),(R (R (R Z7345 u28 28) u92 92) u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4676,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5810,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2672 120),Z6751,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3563,(R (R Z7578 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,Z7737,(R u1 Z101 1)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R u106 Z2982 106),(R (R Z6983 u28 28) u92 92),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1528 93),Z5539,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3101 u92 92),(R (R Z7204 u28 28) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z908,Z4520,Z908,Z908⟩,⟨Z1799,Z5677,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,Z7377,Z3337,Z3337⟩⟩,⟨⟨Z1101,Z4703,Z1101,Z1101⟩,⟨(R Z1972 u104 104),Z5958,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2757 u56 56),Z6800,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3620,(R Z7607 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3883,Z7776,(R u12 Z149 12)⟩,⟨(R Z1383 u28 28),Z5449,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2247,Z6218,Z2247,Z2247⟩,⟨Z3009,(R Z7011 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z522 12),Z4399,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1580 93),Z5578,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3205,Z7248,Z3205,Z3205⟩⟩,⟨⟨Z957,Z4555,Z957,Z957⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R Z6616 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R Z7506 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z1143 u88 88),Z5315,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6004,Z2041,Z2041⟩,⟨Z2785,(R (R Z6833 u28 28) u92 92),Z2785,Z2785⟩,⟨Z3696,(R Z7643 u88 88),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R Z7652 u88 88) u104 104),(R u1 Z18 1)⟩,⟨Z1148,Z5324,Z1148,Z1148⟩,⟨(R (R Z2056 u8 8) u56 56),Z6014,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2815 120),Z6841,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z174 72),Z3963,(R Z7797 u104 104),(R u72 Z174 72)⟩,⟨Z1401,Z5458,Z1401,Z1401⟩,⟨(R u12 Z2252 12),Z6242,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3018,(R (R Z7042 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z558,Z4414,Z558,Z558⟩,⟨(R u93 Z1594 93),Z5586,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6484 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z7265 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z968,Z4572,Z968,Z968⟩,⟨Z1833,Z5740,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R (R (R Z7514 u28 28) u92 92) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R (R Z7689 u28 28) u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z1200,Z5360,Z1200,Z1200⟩,⟨(R u106 Z2176 106),(R (R Z6060 u28 28) u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2877 120),Z6887,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4295,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1485 93),Z5496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6362,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z7093,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6522 u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3296,Z7322,Z3296,Z3296⟩⟩,⟨⟨Z996,Z4609,Z996,Z996⟩,⟨Z1864,Z5780,Z1864,Z1864⟩,⟨(R Z2653 u56 56),Z6676,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R (R Z7712 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),Z5403,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨Z2946,(R Z6958 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z342 103),Z4330,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R Z6406 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3079,(R Z7145 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1758 106),Z5653,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7353,Z3318,Z3318⟩⟩,⟨⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1940,Z5855,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6757,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3589,(R (R Z7586 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7744 u104 104),(R u65 Z116 65)⟩,⟨(R Z1354 u92 92),Z5428,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2232,Z6162,Z2232,Z2232⟩,⟨Z2987,Z6994,Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4367,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7226 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z925,Z4535,Z925,Z925⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,(R Z7397 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1111,Z4722,Z1111,Z1111⟩,⟨(R u103 Z2016 103),(R Z5982 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2770,Z6815,Z2770,Z2770⟩,⟨Z3641,(R Z7631 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7660 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z1158,Z5329,Z1158,Z1158⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6028 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6848 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4260,(R (R Z7807 u64 64) u104 104),(R Z191 u76 76)⟩,⟨(R Z1408 u92 92),Z5464,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2262 12),Z6254,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3029,(R (R Z7057 u28 28) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5597,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2468 80),(R (R Z6496 u28 28) u92 92),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3237,Z7273,Z3237,Z3237⟩⟩,⟨⟨Z979,Z4582,Z979,Z979⟩,⟨Z1837,Z5745,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6638,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R (R Z7519 u28 28) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R (R Z7696 u28 28) u64 64) u92 92),(R u1 Z41 1)⟩,⟨Z1212,Z5367,Z1212,Z1212⟩,⟨(R u106 Z2180 106),(R Z6070 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6909 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4306,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6374,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3048,(R (R Z7110 u88 88) u104 104),Z3048,Z3048⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4463,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1712,Z5622,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3300,(R Z7333 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z1005,Z4614,Z1005,Z1005⟩,⟨Z1868,Z5787,Z1868,Z1868⟩,⟨(R u120 Z2661 120),(R Z6719 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3542,Z7564,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7725 u28 28) u92 92),Z88⟩,⟨Z1307,Z5409,Z1307,Z1307⟩,⟨Z2214,(R (R Z6128 u28 28) u92 92),Z2214,Z2214⟩,⟨Z2959,(R (R (R Z6971 u28 28) u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4345,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6414,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,(R (R Z7151 u64 64) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5666,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6566 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,(R Z7361 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5862,Z1949,Z1949⟩,⟨Z2731,(R (R Z6768 u28 28) u92 92),Z2731,Z2731⟩,⟨Z3596,Z7591,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7753 u64 64),(R u65 Z126 65)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2236,Z6182,Z2236,Z2236⟩,⟨(R u106 Z2992 106),(R Z7001 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4374,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1557 29),Z5556,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6454 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7231 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z931,Z4543,Z931,Z931⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6602 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨Z1119,Z4727,Z1119,Z1119⟩,⟨(R u103 Z2023 103),Z5990,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2774 120),(R Z6822 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3649,(R (R (R Z7636 u28 28) u88 88) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z1187,Z5337,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z6038,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6856 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4271,Z7849,(R u65 Z232 65)⟩,⟨Z1412,Z5471,Z1412,Z1412⟩,⟨Z2273,Z6288,Z2273,Z2273⟩,⟨Z3033,Z7082,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z574 12),Z4434,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u80 Z1642 80),Z5603,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2480 80),(R (R (R Z6504 u28 28) u92 92) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3260,(R (R Z7309 u28 28) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z985,Z4587,Z985,Z985⟩,⟨Z1847,Z5755,Z1847,Z1847⟩,⟨Z2626,Z6654,Z2626,Z2626⟩,⟨Z3489,Z7524,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z61,Z3795,(R (R (R Z7704 u28 28) u64 64) u92 92),Z61⟩,⟨(R (R Z1227 u8 8) u56 56),Z5377,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2185 106),Z6082,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u49 Z2901 49),(R Z6931 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4314,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1493 93),Z5508,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,Z7128,Z3052,Z3052⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4474,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1736 u42 42),Z5640,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2515 113),(R Z6540 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u120 Z3304 120),(R Z7340 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z1025,Z4619,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5806,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2667 120),(R Z6730 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3559,(R Z7571 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3852,Z7734,(R u1 Z92 1)⟩,⟨(R Z1329 u28 28),Z5416,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2221,Z6136,Z2221,Z2221⟩,⟨(R u106 Z2975 106),(R Z6975 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4351,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z5531,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6422,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3095,(R Z7180 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z900,Z4515,Z900,Z900⟩,⟨(R u103 Z1796 103),Z5671,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R Z6572 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3331,(R Z7371 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z1091,Z4700,Z1091,Z1091⟩,⟨Z1968,Z5872,Z1968,Z1968⟩,⟨Z2751,(R Z6778 u64 64),Z2751,Z2751⟩,⟨Z3616,Z7599,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7770 u104 104),(R u65 Z130 65)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2240,Z6194,Z2240,Z2240⟩,⟨Z3004,(R Z7008 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4384,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5574,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2411 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7240 u28 28) u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R Z6610 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3432,(R Z7502 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z1139,Z4732,Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5998 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2778,(R (R Z6830 u28 28) u92 92),Z2778,Z2778⟩,⟨Z3689,(R (R (R Z7640 u28 28) u88 88) u92 92),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7684 u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),Z5347,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2170 106),Z6052,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2833 103),Z6864,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u14 Z255 14),Z4280,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1476 29),Z5478,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2280 106),(R Z6354 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3038,Z7086,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4446,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5608,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6514 u28 28) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u120 Z3292 120),Z7316,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z990,Z4600,Z990,Z990⟩,⟨Z1854,Z5760,Z1854,Z1854⟩,⟨(R Z2649 u56 56),Z6664,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3498,Z7533,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R (R (R Z7708 u28 28) u92 92) u104 104),(R u65 Z65 65)⟩,⟨(R u29 Z1261 29),Z5384,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6949,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4322,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1497 93),Z5512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6394,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3066,(R Z7136 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4479,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u106 Z1752 106),Z5645,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3308 120),(R (R Z7346 u28 28) u92 92),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z1038 u88 88),Z4681,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,Z5814,Z1924,Z1924⟩,⟨(R u120 Z2673 120),(R Z6752 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3564,(R (R (R Z7580 u28 28) u92 92) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R Z7740 u64 64),(R u1 Z102 1)⟩,⟨Z1342,Z5421,Z1342,Z1342⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨Z2983,(R (R (R Z6984 u28 28) u92 92) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1530 93),Z5540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6432,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3102 u92 92),Z7206,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z920,Z4529,Z920,Z920⟩,⟨Z1800,Z5678,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R Z7382 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1105,Z4704,Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5974,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2762 120),Z6803,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3632,(R Z7608 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3885,Z7777,(R u12 Z150 12)⟩,⟨(R Z1384 u28 28),Z5452,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨Z3011,(R (R Z7015 u64 64) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u15 Z524 15),Z4402,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1581 93),Z5579,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6472 u88 88),Z2435,Z2435⟩,⟨Z3206,(R Z7249 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z959,Z4556,Z959,Z959⟩,⟨Z1829,Z5719,Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R Z6618 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,(R Z7509 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z1144 u88 88),Z5316,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6006,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2787,(R (R Z6834 u28 28) u92 92),Z2787,Z2787⟩,⟨Z3699,(R (R Z7644 u88 88) u104 104),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33081 ok33081)
