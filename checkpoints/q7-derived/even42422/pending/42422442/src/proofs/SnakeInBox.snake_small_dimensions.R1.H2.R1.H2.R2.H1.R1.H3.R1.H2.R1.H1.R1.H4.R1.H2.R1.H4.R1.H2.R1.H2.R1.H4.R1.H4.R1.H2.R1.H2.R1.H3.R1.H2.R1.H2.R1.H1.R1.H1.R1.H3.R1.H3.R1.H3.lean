import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333050617872) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 9371729708147047514152) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 1130534359494672422) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014928) (lf 129753513033766) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13355901063) (lf 963877534855512118) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 116559775957036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 91268592222216) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 134156257230956) (lf 2056435) (lf 2056435))) (node (node (lf 783705509597364358) (lf 6641602564839673528336) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655849) (lf 131953475846196) (lf 3825655849) (lf 3825655849)) (node (lf 1925349) (lf 90169483231246) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1099005860212703320) (lf 3490077) (lf 3490077))) (node (node (lf 19059081228) (lf 918828887084204062) (lf 19059081228) (lf 19059081228)) (node (lf 1728707) (lf 8265105231896812109908) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 10066788374) (lf 16175145129) (lf 16175145129)) (lf 3424597))) (node (node (node (lf 1335431) (lf 131952334995486) (lf 1335431) (lf 1335431)) (node (lf 92919873962120) (lf 8265006128515753967656) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513262256791060496) (lf 15973179502) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7852679221) (lf 1044926379995103270) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731907717) (lf 1008918477656555596) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864357) (lf 7822239238048180518958) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 882780298319167496) (lf 778323) (lf 778323)) (node (lf 9445881521099197104318) (lf 1098987168514752568) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14026940559) (lf 7084360451406527102992) (lf 14026940559) (lf 14026940559)) (node (lf 1564843) (lf 117659958689846) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 936826793724870670) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 417827) (lf 954862082686615582) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1044920334828765192) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 936831191771381782) (lf 62129722466349) (lf 62129722466349)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 9371954888128416448552) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 1130512371275055172) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 108864805060676) (lf 8523800631) (lf 8523800631))) (node (node (lf 13624500363) (lf 963886881576763476) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 9395699724) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 1099005860212703288) (lf 3293443) (lf 3293443))) (node (node (lf 5704425477) (lf 8855301925681393827856) (lf 5704425477) (lf 5704425477)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 8560036929110215540756) (lf 16443547845) (lf 16443547845)) (lf 3309881)) (node (node (lf 99517413499013) (lf 1080969471201902622) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027366537) (lf 747682760227078164) (lf 14027366537) (lf 14027366537)) (node (lf 1957999) (lf 11006312484) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 1130537662727225452) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 130855843250256) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 112711552868493) (lf 963849490866094096) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968418983) (lf 8264961099116549947444) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 882782498684698636) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1071965570348023878) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 9371909838938003128336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1062930883168370708) (lf 16577847527) (lf 16577847527)) (lf 3260741)) (node (node (lf 100617059377319) (lf 1008923970718318622) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 1130538756467507222) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 1098968476816965668) (lf 1974385) (lf 1974385)) (lf 3506559)))) (node (node (node (node (lf 286727) (lf 94568939094046) (lf 286727) (lf 286727)) (node (lf 31338833158153) (lf 7822230227550390878248) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 13154607172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153054011597586640) (lf 882796790993584166) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 22541129293831) (lf 918839882200645667) (lf 22541129293831) (lf 22541129293831)) (node (lf 3691405331) (lf 139649520484396) (lf 3691405331) (lf 3691405331)) (node (lf 135804116066455) (lf 9002758780282980319240) (lf 135804116066455) (lf 135804116066455)) (node (lf 3113068) (lf 135255903092846) (lf 3113068) (lf 3113068))) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 9371909858729212428340) (lf 4362543145) (lf 4362543145)) (node (lf 1925351) (lf 108861181181966) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 1099008059235991640) (lf 3440927) (lf 3440927))) (node (node (lf 1288081172555022350) (lf 1008900880973791262) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11953940561512599404548) (lf 9372026969911710318676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726091) (lf 127553416003606) (lf 15906726091) (lf 15906726091)) (lf 3178841))) (node (node (node (lf 1597579) (lf 810740302842593320) (lf 1597579) (lf 1597579)) (node (lf 127554691580040) (lf 116559507521576) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948557) (lf 16510050422) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 8781695105466144456742) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187977) (lf 14228676692) (lf 1187977) (lf 1187977)) (node (lf 11363716797751741530132) (lf 7527136368864564609070) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810643) (lf 1098953083654176776) (lf 1810643) (lf 1810643)) (node (lf 141304358772929) (lf 1071971067906097208) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1543675923) (lf 8855247882485865283600) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 8855392018564662329398) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 1062927584633487374) (lf 7315693637) (lf 7315693637)) (lf 3309867)) (node (node (lf 1466531) (lf 1144013269854748702) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 10403020812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 1098960780235833366) (lf 132507057873069) (lf 132507057873069)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 1144008871808172067) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859291660) (lf 7822203208151649861676) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8929188018558074372242) (lf 1130538759554515012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975162455) (lf 134153572876356) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3020005387) (lf 1144031964036055126) (lf 3020005387) (lf 3020005387)) (node (lf 31339772698647) (lf 7896161322331974303790) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 129751768203276) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1099008059235991608) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 8265060158517142978576) (lf 14295408787) (lf 14295408787)) (node (lf 4228309023) (lf 139650862661696) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 8412526040113757855906) (lf 963882476215304222) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362498449544) (lf 137998642118676) (lf 114362498449544) (lf 114362498449544)) (node (lf 140203907735787) (lf 11006574628) (lf 140203907735787) (lf 140203907735787)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 12080930868) (lf 4764852231) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 7527136367765052981292) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1098995421161226388) (lf 630578718380752904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913369) (lf 15570108504) (lf 7986913369) (lf 7986913369))) (node (node (lf 918828891648401546) (lf 6346436645261274316816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 1153035863212032012) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522833) (lf 1044949469739286608) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 810740295393411102) (lf 12282159239) (lf 12282159239)) (node (lf 21475369022) (lf 9371909871923351961676) (lf 21475369022) (lf 21475369022)) (node (lf 16577781927) (lf 9003056024455457079316) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 127005875314855) (lf 1144037459110920222) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 1130512369127571492) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 1044925280483475492) (lf 62129722695761) (lf 62129722695761)) (lf 810737552788455440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286593566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 7527091329569755938856) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854107422429315212) (lf 13959913552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1044926379994841126) (lf 16443662547) (lf 16443662547))) (node (node (lf 1188972292462395396) (lf 12885450816) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308936883) (lf 9371909854331165917228) (lf 16308936883) (lf 16308936883)) (node (lf 1108003719927611542) (lf 114358336749576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884026638398) (lf 17181884534) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 44531361882121) (lf 6715398548333900709904) (lf 44531361882121) (lf 44531361882121)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 134149948997646) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 140753863868504) (lf 3178789) (lf 3178789))) (node (node (lf 1581201) (lf 918829986595848222) (lf 1581201) (lf 1581201)) (node (lf 15369609413) (lf 698136016694919176) (lf 15369609413) (lf 15369609413)) (node (lf 15772246187) (lf 17181098006) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 872488965) (lf 1008898686447255592) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 139649252048936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 107762541953080) (lf 16175079633) (lf 16175079633)) (node (lf 134706416615636) (lf 13288128568) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1006739467) (lf 14362894422) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 8265006131814288850990) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027)) (node (lf 1157564758318907584) (lf 127550328864824) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 14161191059) (lf 100065222246416) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 8855446061760190873654) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 9003056021156922195982) (lf 6778560549) (lf 6778560549)) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 963870381587218462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 936833944040112140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057627309) (lf 9076897045045469675542) (lf 132507057627309) (lf 132507057627309)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 918829986596020270) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 7527082324569524437036) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610133) (lf 1130538759688732742) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 127556637229126) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3020005381) (lf 774698303697960976) (lf 3020005381) (lf 3020005381)) (node (lf 65424633258007) (lf 8265105211006091182126) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523620447) (lf 882782497342423052) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707))) (node (node (lf 14295670933) (lf 117657408552976) (lf 14295670933) (lf 14295670933)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1098959680723943444) (lf 7449927719) (lf 7449927719)) (lf 3440961)) (node (node (lf 1368103) (lf 14227767326) (lf 1368103) (lf 1368103)) (node (lf 127557309071496) (lf 10403102742) (lf 127557309071496) (lf 127557309071496)) (node (lf 140203773485231) (lf 134151425392676) (lf 140203773485231) (lf 140203773485231)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1008905283517022260) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 8265006130714777223212) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 1152999579059339272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 16509747288) (lf 7986683961) (lf 7986683961))) (node (node (lf 25840603766799) (lf 7527028265980833103888) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986125593821334) (lf 9371810779537410097204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305041) (lf 140746884317196) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 1107999865461997648) (lf 3293461) (lf 3293461))) (node (node (lf 118209782145159) (lf 11274616862) (lf 118209782145159) (lf 118209782145159)) (node (lf 140750441922748) (lf 131955623329876) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161833) (lf 90170020102166) (lf 7584161833) (lf 7584161833)) (lf 3244363)) (node (node (lf 6715398561535624495238) (lf 7527046293573482151976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 16845684774) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 1153049058962374692) (lf 132507192107217) (lf 132507192107217)) (lf 918813493921341456)))) (node (node (node (node (lf 1335429) (lf 1597470) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8855256902879259574312) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395921) (lf 15570526312) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 7674728331454972461094) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520455) (lf 13690830915) (lf 11342520455) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 130851011411976) (lf 5973401685) (lf 5973401685)) (node (lf 141304358887615) (lf 1098986069003108408) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1225023080250834952) (lf 7822203192758487072784) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548459) (lf 8855301946572114755638) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 78071231610894) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 15033958544) (lf 1144009971319816222) (lf 15033958544) (lf 15033958544)) (node (lf 15369543813) (lf 85221278416904) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 7674728322658879438870) (lf 7315742765) (lf 7315742765)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 8265105207707556298792) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 10402594872) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 15972810808) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11476770955) (lf 16107044931) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 7896125293534955274286) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 9002749775282748817420) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 135247849783352) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 9371765723749927010320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 7896125303430559924288) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 6125057704176870785044) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 95119098552453) (lf 918839882200645662) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077639) (lf 747682759824424974) (lf 15638077639) (lf 15638077639)) (node (lf 8855504637150434525356) (lf 7305658340891777351716) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 1008901984982138926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 8855247897879028072492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319301) (lf 138005219033176) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 17181491270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 112709673787531) (lf 864770297587548176) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 9371954891426951331886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523603999) (lf 1062926485121597452) (lf 8523603999) (lf 8523603999)) (node (lf 3260681) (lf 1153049061109858372) (lf 3260681) (lf 3260681))) (node (node (lf 30238650327059) (lf 8855391997673941401616) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 116561923440716) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 8560181044298291658772) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 56628003266567) (lf 17046683678) (lf 56628003266567) (lf 56628003266567)) (node (lf 15772246155) (lf 1130512368188047382) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 891802890870915108) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3359103))) (node (node (node (lf 10134610055) (lf 864791188308672547) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 7822338316140471222316) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151174) (lf 7231862342004387381256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 134155988795496) (lf 7047159865) (lf 7047159865))) (node (node (lf 96216999387275) (lf 8264898028930557345808) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772813353) (lf 9371864822732938641460) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 1153055654421626892) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 9076870055333542608976) (lf 3375389) (lf 3375389))) (node (node (lf 1220745) (lf 1080956277062172702) (lf 1220745) (lf 1220745)) (node (lf 680003) (lf 139652339056726) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 747680005273993238) (lf 15638257833) (lf 15638257833)) (lf 3178833)) (node (node (lf 8486322024707295297670) (lf 7084333443002902364200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 108862791794726) (lf 141303419347177) (lf 141303419347177)) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 963877532305375248) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 6715425583125804515368) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 1130538757541249062) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011731837160) (lf 134151559610406) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13356032135) (lf 1080963977066709046) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164759) (lf 7231871349203642138632) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 135255768875116) (lf 2056427) (lf 2056427))) (node (node (lf 95667176464522) (lf 6715389541134645952528) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1108013059601662040) (lf 3522845) (lf 3522845))) (node (node (lf 2326548) (lf 11543085086) (lf 2326548) (lf 2326548)) (node (lf 1613893) (lf 8855401042256591503444) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 108861718052886) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539285))) (node (node (node (lf 1597575) (lf 139648916504606) (lf 1597575) (lf 1597575)) (node (lf 127554691580068) (lf 112161460944936) (lf 127554691580068) (lf 127554691580068)) (node (lf 1513271052884082704) (lf 16846274670) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 958549) (lf 1062940778773020710) (lf 958549) (lf 958549))) (node (node (lf 11342520453) (lf 1008918479804039244) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864341) (lf 7896026214343152943150) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 936823494652919816) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 114355115524152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9731940489) (lf 7527082309176361648144) (lf 9731940489) (lf 9731940489)) (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 9076734911060837531662) (lf 7047258181) (lf 7047258181)) (lf 3408169)) (node (node (lf 1351843) (lf 963869282075574302) (lf 1351843) (lf 1351843)) (node (lf 1468220762288046086) (lf 1130538755527983112) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7315497005) (lf 1044917583902081046) (lf 7315497005) (lf 7315497005)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 6715398563727063498796) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 936856485035114564) (lf 16309215443) (lf 16309215443)) (node (lf 7986798647) (lf 114362363281476) (lf 7986798647) (lf 7986798647))) (node (node (lf 7453250302387237781643) (lf 1008922877850550356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319459988) (lf 123156980039726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 114358605185036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1108013059601662008) (lf 3318163) (lf 3318163))) (node (node (lf 5704687637) (lf 9371810759746200797200) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 117660629778496) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 9002758786880050085908) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 125906229502117) (lf 1144019866924613662) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637979273) (lf 10403086356) (lf 15637979273) (lf 15637979273)) (node (lf 69826572574827) (lf 107763145932836) (lf 69826572574827) (lf 69826572574827)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 7896026213243641315372) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 1130538762775740532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050110474928310) (lf 134154378182736) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 112711552835717) (lf 1008885487810887696) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 8855256909476329340980) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457315920) (lf 9002893890470824935436) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 1098987168514900038) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238822162438) (lf 9371954874934276915216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028280) (lf 8265096220299510841420) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911047) (lf 1071938082557329428) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 96218610196615) (lf 1080981565829988382) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 140748494667812) (lf 62129856946281) (lf 62129856946281)) (lf 3539327)))) (node (node (node (node (lf 548871) (lf 95668450738206) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 8264952085320225423400) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 16845930564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7718199347) (lf 891803990382542886) (lf 7718199347) (lf 7718199347))) (node (node (lf 9740061023700435124228) (lf 918839882200670272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 7896161321232462676012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 9127264264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25502318700) (lf 17181818990) (lf 25502318700) (lf 25502318700))) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511056563710617616424) (lf 8855446060660679245876) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1990887) (lf 114358739402766) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 140753326932056) (lf 3473695) (lf 3473695))) (node (node (lf 1288081174635470870) (lf 1080958476085461022) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11953940565910645915652) (lf 8855446079352376918102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 129752439291926) (lf 15906726059) (lf 15906726059)) (lf 3211609))) (node (node (node (lf 1597587) (lf 819747502097350696) (lf 1597587) (lf 1597587)) (node (lf 127554691563656) (lf 117659019165736) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027432081) (lf 16846340214) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 9003056034351061729318) (lf 7852433461) (lf 7852433461))) (node (node (lf 11342585993) (lf 14362001443) (lf 11342585993) (lf 11342585993)) (node (lf 11363716797751741415444) (lf 105564793733166) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1810635) (lf 140746615619592) (lf 1810635) (lf 1810635)) (node (lf 141304291786976) (lf 1098992666072973368) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 3422724115) (lf 9371756716550672252944) (lf 3422724115) (lf 3422724115)) (node (lf 2056371) (lf 8265105215404137693238) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 1071934784022446094) (lf 7315693605) (lf 7315693605)) (lf 3457325)) (node (node (lf 1351717) (lf 864791188308672542) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 16845471756) (lf 15503909063) (lf 15503909063)) (node (lf 130307900154029) (lf 140747555405846) (lf 130307900154029) (lf 130307900154029)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 7895990184446622285868) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 140750642962500) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 17181474884) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140957189) (lf 1144037461594194016) (lf 1140957189) (lf 1140957189)) (node (lf 65424767508519) (lf 8265096203806836424750) (lf 65424767508519) (lf 65424767508519)) (node (lf 123160135106764) (lf 134149814779916) (lf 123160135106764) (lf 123160135106764)) (node (lf 3482023) (lf 1108019656671526968) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283283) (lf 8855355968876922372112) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341879) (lf 7896161332227578953792) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 134150351650836) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 1008918473160097822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476048404616) (lf 1130531059751780372) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507192090799) (lf 127554355527716) (lf 132507192090799) (lf 132507192090799)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 105564659515436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9003002017000365523092) (lf 6051171642093026263048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 15838576728) (lf 7986913337) (lf 7986913337))) (node (node (lf 918828891447050372) (lf 6641584550441164013584) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 855784546461073558) (lf 7822284277342989189172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556769360) (lf 1044912086343942156) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178773) (lf 1062963868517204048) (lf 3178773) (lf 3178773))) (node (node (lf 14429642887) (lf 819747494782369822) (lf 14429642887) (lf 14429642887)) (node (lf 21475369016) (lf 8855446073854818779212) (lf 21475369016) (lf 21475369016)) (node (lf 15503777959) (lf 1153049057888632852) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 127004935774343) (lf 1144046255204073502) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124497688531386436) (lf 1130537657895387172) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792527921232) (lf 1062939679261392932) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 819734300642795536)))) (node (node (node (node (lf 1106053) (lf 112163272884254) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440740) (lf 100066832859176) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854109071898083468) (lf 16846028880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1062940778772758566) (lf 16443662515) (lf 16443662515))) (node (node (lf 1188972292932182022) (lf 963875879145439267) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12282388627) (lf 8855446056262632734764) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 9127526408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358953199) (lf 891820483057057848) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1224988445433233416) (lf 7084333429808762830864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 172627486720042) (lf 7822284278442500816950) (lf 172627486720042) (lf 172627486720042)) (node (lf 1925315) (lf 135249460641806) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9076897090125446414440) (lf 3195173) (lf 3195173))) (node (node (lf 1843345) (lf 11677319198) (lf 1843345) (lf 1843345)) (node (lf 13758931077) (lf 747682759421771784) (lf 13758931077) (lf 13758931077)) (node (lf 9224444023324234301610) (lf 82469278122006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 1080956280485314600) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 7896161319033439420456) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 138001863180344) (lf 15101206673) (lf 15101206673)) (node (lf 134706416615604) (lf 13959299128) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460773) (lf 8855301942174068244526) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 639588116658765836) (lf 1827019) (lf 1827019)) (node (lf 141303352131776) (lf 129749620555832) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12013723795) (lf 7822239221555506102288) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 9371954895824997842998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1153049057485979662) (lf 15906709733) (lf 15906709733)) (lf 3309875)) (node (node (lf 88255274414891845003001860) (lf 1008906378532012062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027382981) (lf 1130517865075179532) (lf 14027382981) (lf 14027382981)) (node (lf 130307497500845) (lf 1153055655092715542) (lf 130307497500845) (lf 130307497500845)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 138004279394392) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323415) (lf 129755660517446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5167751181) (lf 783705503086919696) (lf 5167751181) (lf 5167751181)) (node (lf 65424633159703) (lf 8855401021365870575662) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 936825693676175372) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 9002947964452679057476) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 140747420925972) (lf 7986798663) (lf 7986798663)) (lf 3473729)) (node (node (lf 30239724216359) (lf 14362001438) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328511995280900106) (lf 16845553686) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203773452463) (lf 135250937036836) (lf 140203773452463) (lf 140203773452463)) (lf 3473789))) (node (node (node (lf 10134560903) (lf 1008913530995081268) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 8855301941074556616748) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 2097240) (lf 7852597337) (lf 7852597337))) (node (node (lf 25840603750411) (lf 92368640737296) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220062870) (lf 112162266251316) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821469) (lf 9003056020057410568204) (lf 17248821469) (lf 17248821469)) (node (lf 3162391) (lf 140751447720016) (lf 3162391) (lf 3162391))) (node (node (lf 963870385950048390) (lf 954855485616750622) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 738672806019235862) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293515)) (node (node (lf 8486322024707362447522) (lf 8264916056523206393896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886871749) (lf 137999849816102) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419363561) (lf 1153055656032239652) (lf 141303419363561) (lf 141303419363561)) (lf 918813493921603600)))) (node (node (node (node (lf 1597573) (lf 116559171977246) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 9371765736944066543656) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843418129) (lf 16846225512) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056519836713138) (lf 8560181054193896308774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1122439) (lf 13691805772) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 134149546344456) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106334) (lf 140750642249784) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 79724190736521) (lf 7895990169053459496976) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548443) (lf 9371810780636921724982) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 1044913185855307790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 303139) (lf 864790088797028382) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 137997836550152) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194661) (lf 891795195497594902) (lf 7584194661) (lf 7584194661)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 864785697394393132) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 8855401018067335692328) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 16845045816) (lf 5839167571) (lf 5839167571)) (node (lf 134705476960436) (lf 16375513144) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 8265060175009817395246) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 1153011673955860492) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 17180590136) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 7527136352371890192400) (lf 1220629) (lf 1220629)) (node (lf 105565801316524) (lf 8265060184905422045248) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443613413) (lf 90169885884436) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 125905692598437) (lf 12885426206) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027382921) (lf 10403037198) (lf 14027382921) (lf 14027382921)) (node (lf 1080994218401956012) (lf 747687704002871332) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1008913530592428078) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 7084369473998944649260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 17181925464) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050111280365782) (lf 13959364688) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 112711552835723) (lf 918813493921300496) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 7527091336166825705524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101321431) (lf 1098955282677432332) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 1153055658179723332) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371475) (lf 9371900831738748370960) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325175) (lf 117661435084876) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 936830092259754004) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 963886874261880862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 137998776336406) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788374702) (lf 90165859516452) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 864791188510081078) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 8265060173910305767468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 738665111585325064) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 135255500439656) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 96216999387271) (lf 8855193839290336739344) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 116560312827956) (lf 3825655861) (lf 3825655861)) (node (lf 843811) (lf 666610816082149390) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 1153052360450097232) (lf 3391773) (lf 3391773))) (node (node (lf 10067542152) (lf 1144006672784883742) (lf 10067542152) (lf 10067542152)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 7305658333195195957270) (lf 16175145189) (lf 16175145189)) (lf 3244369)) (node (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 91269867700262) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721)) (lf 9664225296))))) (node (node (node (node (node (lf 155653) (lf 1008913528579162128) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 7084360464600666636328) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 1269816) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587536) (lf 135251071254566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7305658333200028598407) (lf 1144014371850010678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (node (lf 25502318700) (lf 17181802604) (lf 25502318700) (lf 25502318700))) (node (node (lf 95667176464518) (lf 7084324422609508073488) (lf 95667176464518) (lf 95667176464518)) (node (lf 4362543157) (lf 8265096207105371308084) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 747675609374965774) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 140753058463832) (lf 3359007) (lf 3359007))) (node (node (lf 2326540) (lf 954857684640038942) (lf 2326540) (lf 2326540)) (node (lf 11953940565911115702338) (lf 9371909876321398472788) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449976939) (lf 114359276273686) (lf 7449976939) (lf 7449976939)) (lf 3408215))) (node (node (node (lf 1204363) (lf 774711505823563816) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 7822338313941447966760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755344) (lf 16375832692) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 958517) (lf 1071947978161979430) (lf 958517) (lf 958517))) (node (node (lf 1122437) (lf 14227767331) (lf 1122437) (lf 1122437)) (node (lf 64324987297813) (lf 8264961095818015064110) (lf 64324987297813) (lf 64324987297813)) (node (lf 190221820510282) (lf 74772696727560) (lf 190221820510282) (lf 190221820510282)) (node (lf 141304358904033) (lf 1044949469739221048) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14026940557) (lf 98965710602256) (lf 14026940557) (lf 14026940557)) (node (lf 2056383) (lf 131953610063926) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1153035863346249742) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 1368227) (lf 1008905279020367902) (lf 1368227) (lf 1368227)) (node (lf 1468229558381068294) (lf 698136016963354636) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 110016382146554406048989228) (lf 1062931982679998486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 963864884028997667) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 7084333445201925619756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 13154058308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 1080980471888609364) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 9395961868) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 140753058463800) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645083369476) (lf 112159850332176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 9932570644) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 125906229436549) (lf 13690830878) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638077577) (lf 85222083723284) (lf 15638077577) (lf 15638077577)) (node (lf 62129856897071) (lf 108862657576996) (lf 62129856897071) (lf 62129856897071)) (lf 3506553))) (node (node (node (lf 1543626759) (lf 864790088998453300) (lf 1543626759) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 8264961094718503436332) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990909030104334484) (lf 140754334679156) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372058511608756486326) (lf 135253889826896) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 774698310208405636) (lf 1080943082922557456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315920) (lf 1153029266142167052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408145) (lf 9003056051943247773766) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 774711497837576222) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 8265105227498765598796) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911015) (lf 1098959680724205588) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 127005338443943) (lf 1144031961552699422) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 11007123492) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 891802892078989348) (lf 62129856946257) (lf 62129856946257)) (lf 756694357259911184)))) (node (node (node (node (lf 155659) (lf 98966985670686) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 8855247895680004816936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 13288824902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103080490516530) (lf 936839987327336486) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1188959098322862084) (lf 12885426211) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282405043) (lf 9371900847131911159852) (lf 12282405043) (lf 12282405043)) (node (lf 999917328870719638) (lf 107761266884616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 135256305746036) (lf 2089087) (lf 2089087))) (node (node (lf 44531361898509) (lf 8855211853688846254096) (lf 44531361898509) (lf 44531361898509)) (node (lf 516147) (lf 9371954894725486215220) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 9530179598) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 140753461166168) (lf 3490079) (lf 3490079))) (node (node (lf 1288081174635470862) (lf 1144008871808172062) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681115943859833552900) (lf 9371954913417183887446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 130851950936086) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 864783491727163427) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 2097307) (lf 132506252353741) (lf 132506252353741)) (node (lf 134706483601589) (lf 1153049059096592422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1384585) (lf 14362632278) (lf 1384585) (lf 1384585)) (node (lf 99517816152213) (lf 7822284274044454305838) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 8707908112678497615880) (lf 2056413) (lf 2056413)) (node (lf 141304291786944) (lf 1107999865461932088) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 3422740499) (lf 7084369458605781860368) (lf 3422740499) (lf 3422740499)) (node (lf 1400987) (lf 8855401025763917086774) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 1098956382189322254) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 29140078370853) (lf 918834384642424862) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 882790748511567884) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823949) (lf 8707908120375079010326) (lf 132507057823949) (lf 132507057823949)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 8264925065921484406828) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610181) (lf 140754334285892) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421719) (lf 114362497499206) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3020038157) (lf 1144037463741677664) (lf 3020038157) (lf 3020038157)) (node (lf 65424767508503) (lf 8855392014166615818286) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 135249326424076) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 140753863868472) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 9371864802941729341456) (lf 12147925125) (lf 12147925125)) (node (lf 4228243487) (lf 8265096213702441074752) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 81369766494228) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 1080976068271767582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556637982856) (lf 1130493676490096662) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507192058031) (lf 129753378816036) (lf 132507192058031) (lf 132507192058031)) (lf 3391869))) (node (node (node (lf 4764917767) (lf 954862087988478004) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 7822284272944942678060) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 78074452492296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986815065) (lf 15972810840) (lf 7986815065) (lf 7986815065))) (node (node (lf 918828891648401540) (lf 6715371526736136437776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974220161190) (lf 8265006135112823734324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321425) (lf 1062926485121859596) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1071971067906162768) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 864783491727163422) (lf 14429905047) (lf 14429905047)) (node (lf 17248559295) (lf 117661971955796) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266164902) (lf 1153055654958497812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)) (node (node (lf 100617059360903) (lf 6715389554328785485864) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124497688531337228) (lf 1130538757407031332) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192107241) (lf 8707908128071660404772) (lf 132507192107241) (lf 132507192107241)) (lf 819744752043212816)))) (node (node (node (node (lf 1138821) (lf 1335326) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440712) (lf 7822239234749645635624) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1712209) (lf 1269848) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1098969576328593446) (lf 16577880275) (lf 16577880275))) (node (node (lf 1188972292932182020) (lf 1144019866924638272) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16308953267) (lf 9371954890327439704108) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953183) (lf 936856480001851448) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1225023080250851340) (lf 7527055287578597376016) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 1843393) (lf 963865983540641822) (lf 1843393) (lf 1843393)) (node (lf 15369674949) (lf 10402988040) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 1044917583901818902) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 783720896249823267) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 8265096200508301541416) (lf 11611234443) (lf 11611234443)) (node (lf 16174948497) (lf 108862053597240) (lf 16174948497) (lf 16174948497)) (node (lf 134706416484532) (lf 720952) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 5033287691) (lf 15033172035) (lf 5033287691) (lf 5033287691)) (node (lf 134702859460757) (lf 9371810776238875213870) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 666609716570521612) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 130849266401336) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 8264961079325340647440) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 1153055654555844622) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 1080963973643681822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 1130537656284774412) (lf 15637995717) (lf 15637995717)) (node (lf 1080994218402152652) (lf 91270471270436) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 954858784151683107) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 7896017206044386557996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308436063486623812) (lf 138004547862616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310323383) (lf 130855172161606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 81000834017446539126980612) (lf 810727101253795856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93694038668630720082395158) (lf 9371909855430677545006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604055) (lf 76971719983116) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 131951059927056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 7674728321559367811092) (lf 7986798631) (lf 7986798631)) (lf 3506497)) (node (node (lf 30239724199943) (lf 15033171998) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772262603) (lf 85222217941014) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374758) (lf 17181212708) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1080962877555081268) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 9371810775139363586092) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 7305586267904576503816) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 129757942218856) (lf 7852597305) (lf 7852597305))) (node (node (lf 25840603750407) (lf 7822176171160722800656) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 9076842996352382992396) (lf 17248821457) (lf 17248821457)) (node (lf 3211543) (lf 9003056057440805912656) (lf 3211543) (lf 3211543))) (node (node (lf 1237141) (lf 963862685005709342) (lf 1237141) (lf 1237141)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 8560027923010472411158) (lf 16175145191) (lf 16175145191)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 8855211866882985787432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 882796796832153638) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 11140530214) (lf 132507192074449) (lf 132507192074449)) (lf 918841536031588368)))) (node (node (node (node (lf 1138823) (lf 123156241842206) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 105564391079976) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 15838961772) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 936839987864404006) (lf 2007157) (lf 2007157))) (node (node (lf 9731907717) (lf 954875284275494988) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412501) (lf 7084369475098456277038) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 135249057988616) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099734106302) (lf 108857557303352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9731956877) (lf 8855220860888101011472) (lf 9731956877) (lf 9731956877)) (node (lf 2056381) (lf 8265060179407863906358) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 140747018272782) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 319523) (lf 918833285130780702) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 936833943771676680) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194637) (lf 8560181045397803286550) (lf 7584194637) (lf 7584194637)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 9371909852132142661672) (lf 15771984011) (lf 15771984011)) (node (lf 14430150867) (lf 138004279394360) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 16509747256) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 17046683715) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 8855355985369596788782) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 91268860657676) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 1062977062656868408) (lf 3227907) (lf 3227907))) (node (node (lf 3556941843) (lf 105562780467216) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 738671708655091732) (lf 15906676933) (lf 15906676933)) (lf 3178809)) (node (node (lf 99517145063557) (lf 954868679756480542) (lf 99517145063557) (lf 99517145063557)) (node (lf 15637995657) (lf 16845488142) (lf 15637995657) (lf 15637995657)) (node (lf 1067481769849749676) (lf 9002758795676143108132) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375481))) (node (node (node (lf 1006706695) (lf 1080959575597105187) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 7527091331768779194412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206597) (lf 1130534363923857512) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280365750) (lf 127557308317776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 95117487743109) (lf 9663922192) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114603743) (lf 1107962482066391052) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 9076734941847163109446) (lf 3326217) (lf 3326217))) (node (node (lf 30238650327047) (lf 8265105194513416765456) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325167) (lf 123158993305676) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 9002947938064399990804) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 1080980466318344222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1130531059885998102) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341934) (lf 1044925280483213348) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 8855355984270085161004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 8707601867903835865096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 17181769832) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 783705509597364358) (lf 9371702673355143708688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 9002677718788222386190) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1153055658985029712) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 819749693805658142) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 139653010145376) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 747680007421476886) (lf 132506789388457) (lf 132506789388457)) (lf 3342673)) (node (node (lf 31338833174565) (lf 7822203205952626606120) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960662733) (lf 137999850078246) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419347153) (lf 11140792358) (lf 141303419347153) (lf 141303419347153)) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 92369915805726) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 98967321215016) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 2056248) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731804368) (lf 17181229094) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1122313) (lf 1144021519950659638) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 747672310840082440) (lf 122609976533143) (lf 122609976533143)) (node (lf 3113076) (lf 134156391448686) (lf 3113076) (lf 3113076))) (node (node (lf 95667109314694) (lf 7527046280379342618640) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825639465) (lf 8265105214304626065460) (lf 3825639465) (lf 3825639465)) (node (lf 1876131) (lf 9529917454) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1071986461069115480) (lf 3408159) (lf 3408159))) (node (node (lf 1288063580368977934) (lf 963864884028997662) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953868503918561476612) (lf 8855446078252865290324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040960235) (lf 10067050518) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 1335435) (lf 783718705078321192) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 8265060171711282511912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206733) (lf 16846323828) (lf 15101206733) (lf 15101206733)) (node (lf 7852433461) (lf 140748629147686) (lf 7852433461) (lf 7852433461))) (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (node (lf 11363716797751741530148) (lf 9371765740242601426990) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827037) (lf 1062924286098341896) (lf 1827037) (lf 1827037)) (node (lf 141304358904001) (lf 1062963868517138488) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 936828446616682632) (lf 7822230214356251344912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466539) (lf 8265096208204882935862) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 1044913185855569934) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1400995) (lf 1080962874132037662) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1130494775330652172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873101) (lf 1071939182068957206) (lf 132507057873101) (lf 132507057873101)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 963864889196724268) (lf 10000343173) (lf 10000343173)) (node (lf 1351139264859291684) (lf 7527055302971760164908) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 16309182611) (lf 1130531062973005892) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260759) (lf 127556503011396) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1140957195) (lf 1080981569252753494) (lf 1140957195) (lf 1140957195)) (node (lf 31339772796967) (lf 139649654702126) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 127552744914956) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 1071986461069115448) (lf 3416479) (lf 3416479))) (node (node (lf 12147925139) (lf 7822338300747308433424) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 131954281152576) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 108861583835156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491)) (node (node (lf 6641602578041397330052) (lf 954875276826345502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557309087940) (lf 137998641856532) (lf 127557309087940) (lf 127557309087940)) (node (lf 69826572574767) (lf 114360215797796) (lf 69826572574767) (lf 69826572574767)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 918833290969448500) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 9371765739143089799212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1098999269653364884) (lf 76974940848136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913385) (lf 17181573200) (lf 7986913385) (lf 7986913385))) (node (node (lf 918813498284261508) (lf 1143993478645268496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322663) (lf 7527136372163099492404) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818520) (lf 936825694213242892) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457297) (lf 9076897071433748742214) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 783718697226534942) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028280) (lf 8855401037858544992332) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781959) (lf 140747421188116) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 100616656707719) (lf 1080987063388209182) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 16845668388) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489)) (lf 774708755769425936)))) (node (node (node (node (lf 286739) (lf 100066497314846) (lf 286739) (lf 286739)) (node (lf 57728185999369) (lf 9371756729744811786280) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 16845946950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 91265371144230) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740061023700435124228) (lf 12886237248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 108860778528776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563509310) (lf 17181868148) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 44531361898505) (lf 9371720687753653223440) (lf 44531361898505) (lf 44531361898505)) (node (lf 516139) (lf 7527136373262611120182) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 1108019656671527000) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777367054) (lf 864786790262095902) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14295867589) (lf 698134917183275016) (lf 14295867589) (lf 14295867589)) (node (lf 16040943787) (lf 135249997512726) (lf 16040943787) (lf 16040943787)) (lf 3342681))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 131952670539816) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579089) (lf 2097403) (lf 132505178579089) (lf 132505178579089)) (node (lf 134705544077493) (lf 13153894456) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 7896071250339426730030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 140751447654456) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 9371909859828724056118) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 140747018534926) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 88253503491431971867082756) (lf 12214255646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044231) (lf 1130511268005314572) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 9003056025554968707094) (lf 132507057823917) (lf 132507057823917)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 864786790262095907) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 8855220876281263800364) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 138001997561926) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 13288276038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5167521805) (lf 756683904920043536) (lf 5167521805) (lf 5167521805)) (node (lf 30239992635415) (lf 9371900848231422787630) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 17181016076) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 936856480538820676) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 116557896908816) (lf 14295408773) (lf 14295408773)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 1044916484390191124) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 1144026463994478622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309087880) (lf 1130494776001740822) (lf 127557309087880) (lf 127557309087880)) (node (lf 140203907735727) (lf 130852890460196) (lf 140203907735727) (lf 140203907735727)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 963869287243235380) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7896071249239915102252) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 639585917635510280) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 16375513176) (lf 7986815033) (lf 7986815033))) (node (node (lf 1171471) (lf 7084306408210998558736) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 8855301945472603127860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821471) (lf 1098955282677694476) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 1098992666073038928) (lf 3277077) (lf 3277077))) (node (node (lf 118209782145171) (lf 918826688060915742) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559293) (lf 123159530176596) (lf 17248559293) (lf 17248559293)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 127005875364007) (lf 7084324435803647606824) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323595) (lf 11141341222) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303419363565) (lf 9003056033251550101540) (lf 141303419363565) (lf 141303419363565)) (lf 864780748316999696)))) (node (node (node (node (lf 1204357) (lf 548894) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378424328) (lf 8264961092519480180776) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 62128917192781) (lf 2056280) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880243) (lf 140748628885542) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731907719) (lf 13690830883) (lf 9731907719) (lf 9731907719)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 129751499767816) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358953151) (lf 1062957271447273528) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1225023080250851336) (lf 95667175669776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 936826793187803150) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 15101075601) (lf 1008901980485435422) (lf 15101075601) (lf 15101075601)) (node (lf 14295801989) (lf 16845438984) (lf 14295801989) (lf 14295801989)) (node (lf 7584194667) (lf 1098960780235571222) (lf 7584194667) (lf 7584194667)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 8855392010868080934952) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069898653840) (lf 138001997414456) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1103514964915290292) (lf 15570108472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 134148203937848) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 8855256889685120040976) (lf 14161436819) (lf 14161436819)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 675621313871790100) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 99517413531813) (lf 1144014369366392862) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277897) (lf 140754333827084) (lf 13356277897) (lf 13356277897)) (node (lf 1080994218402152620) (lf 7231871364596804927524) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 963865983540641827) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 8264952087519248678956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308436063486623764) (lf 138005084799064) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204310192311) (lf 135253218738246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95117487743115) (lf 819734300642754576) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855654) (lf 8855446057362144362542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 1044912086343680012) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1062957271447437380) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 9372026958916594040896) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 891794095985967124) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 56628540203047) (lf 16107044894) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 137998776074262) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017710) (lf 882795691481956388) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1144013272338382900) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 112161729380396) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 90169080578056) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 130857453863016) (lf 7852466233) (lf 7852466233))) (node (node (lf 9961448974183116652550) (lf 7895963147455695224848) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558581) (lf 8855355988668131672116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564942032) (lf 1153049057351761932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277079) (lf 9076843033735778336848) (lf 3277079) (lf 3277079))) (node (node (lf 1237129) (lf 1008898681950502942) (lf 1237129) (lf 1237129)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 91269531746326) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 6641611585233067819048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871693) (lf 891803996086911014) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303419363537) (lf 107763280150566) (lf 141303419363537) (lf 141303419363537)) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 123158389325854) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 7822284270745919422504) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271053890756684) (lf 16846258284) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 958579) (lf 9076734924254977064998) (lf 958579) (lf 958579))) (node (node (lf 92918464454789) (lf 963882483530252364) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977364) (lf 17180983304) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445881521099733975230) (lf 1044943972181000248) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9731956873) (lf 6715425569931664982032) (lf 9731956873) (lf 9731956873)) (node (lf 1564851) (lf 116560447045686) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 9002893891570336563214) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 352291) (lf 12080021534) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 137997836812296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584194605) (lf 9002902903167637831702) (lf 7584194605) (lf 7584194605)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 918828887084392492) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8855446054063609479208) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 138005219033144) (lf 16309199059) (lf 16309199059)) (node (lf 8523800663) (lf 2097208) (lf 8523800663) (lf 8523800663))) (node (node (lf 13624270987) (lf 963886879429279828) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 116559910174766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 747674509863337996) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 1071984262045827128) (lf 3260675) (lf 3260675))) (node (node (lf 3556941829) (lf 7822284257551779889168) (lf 3556941829) (lf 3556941829)) (node (lf 4362592311) (lf 9371864829330008408128) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 747678907909849108) (lf 15906676901) (lf 15906676901)) (lf 3211577)) (node (node (lf 125906229469349) (lf 1008911876090232862) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077637) (lf 936833944174329870) (lf 15638077637) (lf 15638077637)) (node (lf 1080994217999302828) (lf 1153012775078117412) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3408249))) (node (node (node (lf 1543577607) (lf 819754091852234787) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330671253) (lf 1130537662458789992) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280234678) (lf 129756331606096) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 112709673787525) (lf 954842291477135376) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 7822239241346715402292) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587351) (lf 140746884055052) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 1044943972181147718) (lf 3178765) (lf 3178765))) (node (node (lf 47830836371463) (lf 8855401004873196158992) (lf 47830836371463) (lf 47830836371463)) (node (lf 1144019871287656622) (lf 131955086458956) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638257831) (lf 1044916484390453268) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 1144030862041055262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 1107970730551590934) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 1062939679261130788) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 963870386754863158) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 9371864818334892130348) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 9002749773083725561864) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 130857722298476) (lf 2089211) (lf 2089211))) (node (node (lf 79174434898054) (lf 6420241635954756255760) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362543159) (lf 123157382692916) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 82472901722126) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1062977062656868440) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 864785690750451742) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 139654083887216) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 8560036930209727168534) (lf 15638241449) (lf 15638241449)) (lf 3375445)) (node (node (lf 22542605918217) (lf 8264925063722461151272) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 1130533259983028262) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419314385) (lf 127554489745446) (lf 141303419314385) (lf 141303419314385)) (lf 954842291477176336))))))
set_option maxRecDepth 524288 in
private def p31038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c74161c7b30ded0afe1618317057d40d6268835120671a3c818cf2b03153e0e0418f82a05f068c02781c68c770d0c31ac4d31fb116fe31d85030c6916ee2df85010b7540b621384c7082540ae3e9872b8f6e1caa814c545039d409e22d84c2a04b02dc0724ee98c1e18ca755c5df0c093aa61ac82ea9d4b14640164cdb9d563a947548ee899ab33ac66a8cd70ce6336a752ceab1d493bd629e84070b7d3aa633b8ef48bc73a9475485e31d4d408e20e841b16b940867768ee90bc63baa679c53d1ee133ae6798cef0cea33aa679c6790cee33ca0d8c19b0076090c0d84eab9d563bbc33a8ea29d5719e43398eaa9cc3183c80b4663816e03f232fc65f0a16198a72fce5f1cc2178c72e501f834a07e62b481f8a03b0d547cd501b86f61314263839e8fc71f8c3a4c3130eb21d2280cc7df0e771f0c39d50178ac21a4c32e501584ae097c11a80e6a02702dc073501182fe039a807c43f0c35403605b80fea017069c11a802c9ff3018c7fc4ecb859607721d2c37507493ae676586750ce63ae2765cecb0cf23c3a804c37500de0e9a803c28d0665401633586691d61400e0d285650a3540062ed86d29fff189431189268e27023c3898ffd8f921b527fdcfef0ef13fe61ba83a51fef023c3b3c7670f8e1b4a7fac23304f53fce20e88f29fe311543e887818f861e023e0c51b0d02185426146c98ab2160a33dc7d10cf61b243e0438986e60e227f7c7c70ecd3fb625784c108153fae0cd81b09fd30abc31946118d0218427f3c3730a460e227f2c5d904660cca308c611098503b611980bd01f903a6074801501d93f667ec84e69fc713241c7840a9fc319fc26f86570d3d3f7e1a083689fbb168c3444fdb89d23f661b487a10f461d5223ec3570d41002e23e800b0e113eee273845103051aee012801f01fd1ae600886bb0d713eb62c683da876302041d84ef189d21a44720c7d90f350ec61be84890ace0ec2044c4890111351e1ae86a28de314940d8400980be018c0048d830012044402f8d471b091b0e36186f09bf30bbc247828d087a05526a3c00900be3eb2004c11100c63bc47268ef100c2018c0048df888b3116422e84c29a1313840cc40099de2018c02e80091a1102261748fba8013018c7788009181e303402d81091fb2040c07f8273004a05cc16f8333021202240cc84f51cb102261b78e588013069477880890212018c02d817502da351c7188e4f0cf2394472c855f09ea17fc0fb821b077e3714720829f00120f7421b4fd9817a09b407e4fd78a6a160a7eac02501fd3f4e14a83329fa313242074fb98da2062277bc28d05d93bc67dc811100c237ec6fa8dfd077219e46ff4ead9de23a8c752866d1d593bc67788ee90ce23bda778c6790cde3bc27e7ce5b1c663f2633c8e5c9f733f247dc4fcd86fa05b41d84d1b9a36349c3378d189a3719c43368d1a8d4719fc3514fcb86c206627e4c05b0ad60df41d88489077239ee73d8fc91c6a19bc7384fc98cda19e471e4fc786f6068c02b802c9f8b10f42614fc3855e0acc1994fc18a7a100c1cf46ed8f921bb27dfc33503311d8e3cc87629f7b1f243894fbb8c1e198238bc12f06651b163628716818705fc0614fb98222017c030806300b639346c28dfb06fa15ac7198e5b076212243388e648f1b1ecc3c64fb7817e03fa3c3cfb1182d1c163c387049cf738dc73486711cf53ed62b1856b04f93ece08481989f6319b46154faf837200b27d6cd810772361c33c8d889f57134c5424fa9804a05ca7cfcf9f0e093e9e2e082808da31b443824fa58cfe07e42b285690d453e8e2b481f69f4306940fc4f9f8fb61e6a7cec149029e00b27cdc23305013e6626484649f2f0df41d84f959efa13a27c9c37d0ad60ec27c8c1a50ad607e27c7c4c7084e102a7c6c43d08d51bbe3d986ee8f631eec3d84f8b8c1e18c27c4c4c708153e1e7bb849e9f0b1f243ae4f838ad607da7c0cf4b0f391b463688f7f8f3613a27bec7cd0f391e1e3ed87ca80171b243c34009801600240008531071206cc7bdc7630f321c527bcc3371ea93dde3ae87c90f153dd639b87c30df91bee3ce86c78d8e1bec0c1469d8cfe1a723d6c75d0f921eb27b9c17f01fd3dc62c385b69edf1cdc3e187d09edb08cc13e4f6b846616cc0dd82569ed313fc32e4f678a1614442ea4f6589fe14042ea4f6384aa0ccc0d58285054d3d8636687d49ebf03142ca8f549ebb158432e4f5b8fb21f2a7acc7cd1e9d3d5e0d381a906653d56119825a8e331c643e3875a9ea70f5c2614f5180f203fa7a7c6250d0d1b2e36586e702293d363a78f4b8f9e1bea393c5dd06c91ade35b872704613d260db833904a91cd63a787cf0e693d1e1bf838109851ed607181c104b917ae3da85ea9e8b04ec30e84669e87167c1244f418b3e1a2279fc28d1e7b08cc19c83328bbb1f343a745db8f8e1c62082c5db0a121772081c103003a04123abc7e306ca1b3e36787568f4f1adc3d384fc8e5f1edc3974f3b86ba0d54356472d8fb61cb279cc43d08cd1ed63da87cd8f9e1f3279bc07101fd3cd61a183691e670634798c74d1e5f1f6c3824f2d831a3cae3f0870d8f461c323ecc7db0fb13ca619c82569e4f0da4792c7d90fb61d32791c3691e43033478fc7551e3b0614366c6cd0e013c6e0668f19830a0454372c6fb0f9e1b9278bc4d30686062a78ac3d50811) (ReplayFast.packedGroup 6 0x14c2a182b7039944762438f96a237151402b839e9f5b02ec7d6509b8062017484d40098012000288cc11d201943a610d90e8a22f047481241b3854206ca800c531071114be2a88031021640020d9c52f03651f1e29887c6a22b153c01881111ff1444e0a882bca2230f542c9510f851a0bba886c55100c2043c800c263011e40040ed510b80fe43a2884c56b03e901a6018810b00d1441e2a78063006204441d2d105074901a602e8069220b1d9c04651038d6a440636f80d48f5b0e243d68572a1ff010414f81b2a1fb150c0e650fb851a0d6417750f9894e123a87bc3391ea943d60b38138a1e7087c024807521d143c629c81caa1df010c29890eb053e43b63b286c5036543ae227838aa1d3157c29c90e783ee07d40e68f3f039543962a281cca1c70c8412d50e18a8a072a209c061040e425a206c40d0956104a85dc0412175437e2d88604a1bb09dc3cc50db888e185c09c50d99fde0e921d3c06d074d435e3cd84e69ae711cc6b950d586a60dc2869cdcb21a343146e450cf88e605dc6b850cd851a0ae2865c56903e943260788ac0a18f08ec28d50c58cf237023d5c5610f55430e7b286c8a183156429985ed0b0542fe29985829adf11cc6b750bd883a2dda85dc44f070d42e629a907aa16f0d6c19950b58a7a0e7a859c5631f2d41c60359070a1631d1c37c50af898a119284ec60f21391ece26384088dc700f43d940f78dc603da856c76b058641b2833c0bb01cd415649283051279414e0d2856503ee00b4820c29302711e863d08dc08dc71b8c35e500588ca3e9625c840a9f071dc43af47db81621ae23e7c3d701851f1e1f283888f87043465b47bb81760fd47d647b98a960e923bec7210ef91ede3e490288f670f947f347ab9ece196a3d1c7cd1e811e866e582051b691e662b281f48f2f1bbc008479580de41523c9c54f20a51e460378f828ef706947d2477786f641023acc66720091bc60cd86f0836b066c0da41af833606ba0d9c19b03650e161b98384870f0dcc1c3438d86e60e320efc19d03bd076e0ce81da87530dd41d4470f8eb21c3a381c7590e051ba63ac86e88e8b1e8c3a247758f461e823a5c7a30eed1b763a586dc8e631e6439846c18f321b023b6c7990ed91dce3db87748e4b1edc39246e78f6e1b9a39bc7c30e6d1cce3e787328e531f3c394460d8fb618323a3c7db0e8d1ce63ed87388d7f1ecc35f43d38f760f4a3b8c7bb0ef51ad63e386b48c1b1ee430644fd8f5613f2252c79709491d1e3c884a48e8b1e5425247338f2612921e9c77107a51cc63b983d286271d1c18947298e8a0c4a145c73305151afe398828a84631ca411840118d7e004235ec6bd00211ad635a80108d831b0400850458a76411282bc5110b6d01a60349066a05301bc82b500f834640a2295c681201d06c629581b09f5b0dfc7d6447d8cfe11f27e0c37b1f8104e60be81388c371a0430d469b8cfe1a6a34fc67f0d3d1a8633f86a083eb06940fa41f3834a07ca1edc37f07b5073e0d181ce839b068c0e641c9834607220e5c1a3039507c60d281f0873f0dec1cf45938d06164a14cc1a9053111261c08448838f068c0e34fa380fe3e8a7f0c35b1fc13e460418f90a1570c9c19082eca15323b432088fc84bf10f4245425984b20c6412f50a7808240fa827d04f07493cfe1ac8f3e8e031c0418987a30e8d1c863a58720a0e3081483850a587ae103a84ec56121393e8e0d282e91f4540fe1b98523207d428e01b8090a1433d341b143a786ea0e9a84fc1310985409e22f902687170dcc1c541dd833a0772838c19d0a9a41c2829c19d20ce098c829509d8d26196a84dc10b011d07e603f81a505d207e284cc53b1f15425e0198090874f11cc1d350958176130a849c07d1f2d42462c386930ba9423e2c484c2a11b020c7c950698b0e16d2242c48520d11c76035871ca1171324233400d801a03da778c4d11de11b863e386e0a113009408347438fb61d0c18950878252421622780410289420e19c82c09f0711cc7c150818b0e17b42dc507f8546114c0a243a386ea0e8a83ec5110bb13e0e1ba82030aae41f4164905688db06947c1446988d212a4236506f80de41ba83ec7c9074d41ee2ad8582a0f312e4259848aa0ef0c9c13d5075863209ea839c1630eb61bce3e386f2a0e30b240ee506f8aa61f24049c19d012516962c285a4a0db04a40b1504d8a1a143c01647c9a09a1db23aec75d0f921b54048506b880a0fd4261506988fe130a833c54f0749419602680e6a0c7018c2a94ecb85c20b9c19947a98bda417a2aac7c90f5213f20fbc1a503ed02560ce80610127155476540018126000404a506186e600dc1c5505f8b0e1762296c52d0b6941767a58706a0b708ec1994ffd9ffa1d7282cc0370925415e0ce855703b941561ba819d0aae07741d382c508de1982829c76d209a076a2a9c3750aa611c41d3505180aa05ea827cf850ed141363cc871ea09712cc20450498ac21a4c80b85110bad411e28885dea08b16dc296c5110c61124e1b9852d089a0e2a248c4910962124a821c43d091d410630785410a3540fe227838a8db71b6c0b1503d80be058c0028090a0770134809503785a640da36dc2c30ed50bce3cc86da85e30bc418f82f2a07318c414885bea06f067481b46e38f761b8a81bc54d00d6077238ec19d02520b240ee81630def)) (q (ReplayFast.packedGroup 6 0x160a04fc0470fea01a62ae83c8808f1fd460a8c090092011c5e1831b065a09545d484af097a113c23283c518223fb41f2920f019a02844a340098fea302401781b10a660cb418d8c1500d217b42c38009172a0124023825517ca2f0c2dc8531089e0f741c687650d8a43fc602400980d215640d885330032006c2c3851b0bda30543fa8c09005e2ea404f83b9181a0024090c0630daa1b4c7c28fef20b2154c612860f1851027e0438c1518122ea425784bd18223fb41f2883d0b722f0c02c84650372113c5124069982a1fd4604802f1752027c5ca806918220f9441e8bc3024242ea41ec02f00a62f943e381218eca1b7400440698fea302404f8b95005e06c45d4832d063617ec034805304aa2f9429880090daa3e141c483dd0b7501a63fa8c09182a027c5ca8c21005e2ea41968323095e12f45e1805908ca113c00486d51f0a42ec034821b17de09f441e83b9181901a606783b911ea303409080691775027e1e287f5181230540238bc3089e12f4257846500922ea46088fed07ca027c512483d80de05fc297883c813f2f945e1832d06360c8c194817f013e087413e8c05057203f414f8bbb021a248a3fac1b117520cb418d805704aa1fd2840c17f0212042c07e8bba8feb012c5ca853307260efc1da8c11181a441c8408c208ec717e461641b18fea30745d487631812012c5ca805717ca00bc7c9909703613e4e1048c048ec72ea460e87f5005e14a43b1824317ca01240298b951786305487587650dba0334004808d03f6018c030805f181a2fbc5e88f93075605b40fb4763895e13041c18411175230741f487f506360cb412d876300a62f0c1c184af097a483460a4763895e13041c18411175230741f487f5005e0c6c196825b241e2e545f283e90a52301410481b10e2a1d8c1c4520f97ca011c5e1920f053e3012907c31b06520ae4528520d88ca113c53c520b81fe0a02904c4d323a521062af81f4907b041c5dd47f586360cb412d84c102fa12bc0bf8c1d17521fd45f28243107a10441bd8843005920f65f2824302fa05fc41e83e707d23044604837b005a06945f783c1077e2e5411281ff10491fd65d48c1d06360cb412d84c102fa12bc0bf81a31f8e481c0168411181207ec1be83e90a5200f46068841019a1fd41c480ab0eca2e5436e9202a40f05f40bf81cb03461414016520586860d9a41ec17d02fe20f4420802ca407018c047520183ce08a28ffc56b0106448a8fec0d3030947ee0f08228a3f305440bd51f7893a25628fac5a70b5a146a8f9c38106fa12328f8c53d0a76118a16ac33f05aa0d9c3a8c73b0ea147be341858d098547b60d381a504f547ae214839307a147a621e8464a38f0adc8e351e784720a028f2c37b06fe10228f1c4d1227a390427351e187a20f242ae8f96a3bf07847548229064e17cc13e513d869644f28eed1cf1f02139a8edd1cf23b33e0427446e98dd21e928ebc57523ab0eac1e344b3897212cc24751d3831a47467cf84e6a39f03340c251cd83ce0bc28e5c58907b5472681c82b8a38f150c0e751c583c60882141c1e7044109fe141832104fd470e0f082f0a3831a948dfc5cf236d46ae32b91aaa37b16fc74751bb83c246e6855827ca36f0d7435051b58f9a451a792cf250d1d46ce2b481f2a363111409c51af8952123a8d6c07b03e146ae0b682eea3530d4426c8690a34f15c473e447d89be11f2155c1ad060e0aaa8d2c53f0395456609d91588fc7190414387e30d1d468e30a8448a343185c895467b8cf61a1a7d3c0ef1f4d467e18c8315062e078413e869305d944f6268913c9edf18ac7b7519d89ba1a8a8cdc1ed1d51466636084fca32f16bc2d4851aa2cb13548b251958c3a1a1a8c9c3450d1d46463eb9146a31f18ac343518d836e0a3c15c513989ae0d4431f9139228d461e06e9186a31706dc15c51898b8e1a428c3c0d7005946160db8220a3070a3415e51818966103a8bfc5dd0d0d45f63a287d4a2f71c9c34351798c7a055c178517789b244fa1b2c36522eb1774344517388ce1d2e25c840e87d71d2c1f5517183a20b5a7b7cf6f0d0d063e1a484d702c219140c782d90e131cec384516f8aca07ca8b6c5cf06ba09f403d8280a2d7040c6885169888204e28b3c1ff1bfd1e0e3818782a2cb18fc347516384aa458629f81cca2bf1654344515d836e0aea8adc43d09194066320828703a61a3c80c82d6a2b3187415e515783a60b5a8aac3011c6d40ae03d802c848f40ac1234f2d86a23cb43475153818a06ac12a4f6f9ede0aa28a8cf590fb9453e2508454a29b0c9c12b514b887a118a8a4c32104ad451e3118686a28b3d6c343514386aa0a028a0c64b0d1d44fe1a5913d8c821a3a89dc2870e8544e67ad868ea26f157c0f9474b8e961f520e4c543039144d612a9133846e16d2898c53b0c6635ee28885b4990b055c31e82ee98eb078413d4c739af631d4037806d18e531d66bd8c8500d631d26bdc05f00c2018c6bd476780c2155c0488767075144be02481caa25b14d43ae512b825e0a62844c079211205ca84bc71505e600260048090820302dc08e81008ebb15642f98582892700dc3ae8492a07f00cc84b8ffd207d3f0e00a80bd1f86073286ec07b21b941f6285907ca1d700cc8755129809e072a893c74d06d144963098298a247151402b90e6a24307d479f81f6a23f) (ReplayFast.packedGroup 6 0xe3c1e8405d80ba2e5404b9217183a026c00490110be2101c09046c582ee123a2f8c17f04a60392090cbe51812010c09045d780de1e4a297c5b101cd0e3603d80fc83b7078c13d4121874a30740bf80e701ca0f7411f825317ca14c41c48f7b1fd501760908c11183a076c606805d010e0e9460a83c9071a42ec5d48031222a1d8c6108c290bda15648488c2c871b307436281db181a018c1d2817f0bae101c0759011047e094c0848be5011e1b547de8feb09f23fe2090cc1d0d8a076c606806300ba14cc1d2817f0bf60efc604838d182a00dc6068063096e12f400490bb011e1d8c36981211852176c7f7855b0f2a160c5f781e700fe123433041db8be201f45dd832306fa1b14906832d04f62fbc030805d0aba0e9460e81db175214bc37141db8be20c8c1be86c5241a0cb403e827b17de018402e855d183a0e942eb80910da6176c0ed86e38f5230822f8c37d0d8a48345f7806100ba0e9460e817d02fe002401685d7076a068c6048be50a62024436a8f851f7a40047f583dd0be11b160098009009a2f0c0278be500a230241d28c0521de305202ec05d183114860d1804f00590e36200921501d6042411f8253240e2f9202ec521071a004c028804d074a30245e191191776017481f8c14871b1b141c6837d0a420e9460e920d0de21b8c38887151772023a38ac17d02fe016c030802d03462f8a388c5210d8a1bc4371838d06fa483404383a5035608945e0808f00ba1c52371cc1d02fe042407286e31ef61c4238ac715011d2f0660e8bb98daa3e14388471582fa05fc02d8061005a2ee408e87e48de30e341be920d0d8a14841d2817f01d6404411f810917821bc438a82f3011e018402e811d17712f0660e817f01d6094c5f246c58a42175c60e438d8a420e9460e817f181a018c2a586c50bae023c36a82f31f0a3ef43d786e30e2203ac1c685730bc216ea388c3dd080e3f9c60446e3874a307411f82530de22f922ebc17f0bad1b160318c1d02fe0424362802f006e039c2038c088d8b04241d28c1d02fe1b8c07380e507ba101c11f825318123f9c5f287650d8a1bc2371c1090a960e940278be50dc60144604838d0a960f7482783888dc703a411f86f121b21c422f8c23f01d5175e0178037006a30245f2840704a603aa290c521181a30642eb80311751175e2a590bb074a3fe20edc55103b6098c5dd45218646002403e832d010609ec02d83a5183a14842eb8c2117de2eec2978ba88baf161c2b185f10bb11486191800900fa0cb4041827b010200841d28c1d17de2eec60c8ba917a230442a68031221a426c61086d50da60bcc2c385631f0a176c3d786e3206e30246148777184a14842b985e10bae1a4c61644af9f2a1a221d2cc1d074a12bc5ca43a5874a2e8660c820f18090e960fd90c1184212bc0fd8ba1117e2e540048bc1010630342a784af03f62e8445f8b95175200c4004805b21760e925e2cb9517832fbc1018c04917f013c45f4ba1895e2e547c98be4973305b4247400d801a058a5c9d0ff17422e4c1028b98917f14fc12981ca895f05dc0bc904d242e12dc25e8bc507860ef424684af181a2f4460a817f02fa01d40d2802d08e622c2257c4b7097a1234191832905d62f4425782c9182a3034239809b02fa05fc43f8881005912be25e84af08ca05f40bf8bc117f62fdc45f8bf4812f048c04b8008978b30e45e28bd502fa12dc25784bd02fe0f0c1de84651862123461a88bf889e11cc46088bf013600b2826d04d242f004c0228008a09b30648268bef040a3012826c17d02fe069403a904d005a00241be8123078e48562009010a12f05f40bf90968a2705f40bf85130a2a00b2909c90101a6248a908c05107f64042907c32d063605fc07380e9009e095a906c17d02fe0694041802ca40f14c402187131fd5471e26084af02fe03a4072805108113a960be817f1d49442626c818ca20b04240814bdf80a6481a5dfc07b020d2e960388f72973b05843258bde9723020c8844b8f97222e3c085810d17392e3e5c7810f17612e465c88ba502222efa87fcbef040e3062875c7030fae1a223cbc79702891d9e2398766a177002419684b7064612f45d490bb1776042c5ca807300ea01dc5e8827b181a3054246847317de2f441918329180a0bac16489b101e22a8a85dc07100fa01ec03c8b95181a2fbc5e88c150f22301284bc5050a0e00b2840c0a90ff941360be817f06f6012c0164ff791e2034c4744ea583460124016483d8436160a3fac053238d1d8e0318ff720c516e62f785612121154e03183a88a4b161c80140098012306460a867918090e3629185251812015c5f241b18382095204fc17d02fe145c7524009836213040be84af02fe002404f802d06f60e3420585130a6630b42fc85b4871b2ea40bf817d0012027c016837b181200f41be8c0d0a26011c0d88533065a0c6c2fd838d04aa2f942dc853107ba0e243b286dd078a2e546028063041202421c6c37d181a0dec6048c15007a145c1e28b9500c6160c0fd821b180a2fbc050906f0da630a42ed8fef0f2902861018090813f06c40d1831b065a095428a85330ec616da023c17d02fe4132004c1b117520cb4191802f001207ec0238b95182a027c05085590abe15742ad8bef04fa303461480612102441483140a18bf642fa04fc00903f606c404f85330ec6))) (q (q (ReplayFast.packedGroup 6 0x60c8c8c70323214c969928aa48dcb11242614113830a1b94089534989ae0d44606816120614c9659889b316660d349924a3f93fe28fc50b897714820d1c9925347869e45929a2c5030b054d0e1568332a68307d42b4817705dd4cfe09d817a8d1f1a3c60c87dca67b4c9c5a24bbb82123cfc95c817f00ba42ec016859501c6483a1c6c17f071a2eea99ccc052672341a99dc33906664b440a6900aa6730ccc03c80eca64708cc13d8f6d01de17049919108a66f493c99ac55f04f94cce70391ad1a294cc603a90caa65f0a0413d8565265701d40fb530ba002172c2e6932b1fcd32ae9858caaa65b05e415c532b8d024962994ccc51926042c686532786c23eca992c5c724724c8e79591a8a60f0d7498350018b5e4002108c1ab04214c861f38688a63f46cc7c881f100fe12428b9c4c922e54c762648f38a6371d3c7ef53198cae1a8a98bc9892472293291ec7a924794c5631e8c1c8d8f1b1c3a75313999e042c68a5111a0ba48e22d3c5a722214c460a882bea61f1584332530d867240ec15c530ba44e385a984c5d31a8d4c1e2e985d124b14c162d88258a60703c4167530186824bfe94c87a8a5fb135c79a52bfa57e27fa97dc1bd057d4be60a682b8a5ef3d2c81b52f5a09a279a979c17723f54b6696c8a64a5e311b424852ef82d60eb42484c85983a32140c552ed895212e420852eb8352496a7d3d1a91f4e4422974c3e91d294b9e06292e58d124b8e7b08184a5c31f347a581850d1203142ca90f6a303129c8c052df863e0ae293fd27f15ad4a063e68f4b06724a0296ec683046e0cca167cf2f0e5a0b3c3a152dba45a442296cd177131148e626c9238a5af03c44f452d585fe38fa969d29903054b4619c83330572070480552cf98321d3a365c6cb0e154b368e78988a597473c52652c9a39e2992963c15720854a3630e928ca58b0d8c961cf3103154b060db8222a57f25dc9038a38a57b0a143a152bb869a063295cc17d051e3cf295bd2af03054ad60e0814d057d4ace68391ad1be94ac6078834d09ae43640c6520781e20d3490352af9ec21a1a956c72b0dfd4a76184929c963b1ea458e52ab8f522aea954c42921bd4a9e0e09012a54b02b41e752a398321c1a950c07f03e94a7e31882bca53b0bfc50b529b864e09f294ccf4d06d14a5e2c0921ca52b3cbc8935293871e1032948c6cd0f514a3e15f8c3508d14a362ca8684a51702b40ab817aa5130d041a18996a50f161c12b528586720c9c1568254a5071f347a59281a2be49ea93fd04d149949ee93d927d864e306293dd20d04b549e61468c18a4ef08b41995275a2fe3f7a939c32706320cb48635271864e0c6415d526f837e02b4115526d8a0e1414193831904720af415d805324d7051c016526987f20f3286cd0d90e0d499e148861aa4cb0a44931c2bb057a014c0e552618b3e29ea92fc68924bb45743eb525b851e00b292cc3391e7a3d5c148851aa4af13241c7910b08c50b3e13282cf030d495687591cea4a73cbc0c652518b461a243ea86cd23f9487e32a921ea49f09f49208280a49b0d7433f86550c9e431a925c05107a1431e7ab90c7066549261a1833f1365491e3939146a48b30d41e6524380fa0f32920c07b03ed48fe8f9851aa47b473c53d523b85220cca91cc0f1031948de28184ff0cc148d681d82c0a46701fc3bd522da45a2b0a918c7a9144d48be0e18258a45b03c44ea4f1f9e3e0d9a915cf4b030948a6028839e8c2b185428d4e0187a20f1c03b8f96992f325c700922780ea07c2133c31104cd48961c78408a447070412c52218ba6146a90fc64f0a3548760f080ad0451486e11b9110a2eb45d41b552198d0e04ec30e8468a42f173c90ac5810c0948360628184a40f135c0c651ab868606328c4c5d1222145763678368a2b306dc5e182b8a28308dc2c9502b8b0240aa891c161221b135c0c5510b8972102287fc38f030604ec23450ef8b3a1a22870c38f02a211a286ccf4b239d426e0df822aa123473c54a504f871e11a2826cf411ec2473a81fc7cd0d1140ee193825ca06f04ec0c1502b815a403e0db822aa0030ce40e18ff98466095a7f3c5cb0b9a146a7e1c17f1f8517c610c85f0814301840504f958436442a7c9c34f23113dee1ad91aa850702641414f2d89b23cb23e3c33922b900ee01d87c68517068414546bf83421afa118c19f04611ade0cf86b687a70ddc1e9473186ee1cc260ec4d9183930361a58c0c9d73010c8004e418ac6447263aceb90cce19bc3368eb68f2b14fc3ca4c3986fa483261ac05721c130c602b900e985b105c2744c2586ce3d348fe4c218fae1b3c7ef4c1d86a21a3a60ccf4b0f9a060c8ac8686982b07847544c0d89aa4502604c4dd06b61a7a216c4c7085a13da5fdc4d91e5e1f640c582cd0d1d2fde26884e697eb133c273400b8016062a3cbc0b100721e5a5f1c4e717ab39043474bd186b231d25e1c327062e06dc12b4bc184fa0a0405b902a97730ce48a682ba975316c412d47a9819e0612163c2c704c91e560278253039d1e4e1f9840309851d8e29d85248aa700dc291854b01221b543698f851fde0e2c24c855285bb047481d42db85ba0c3416d471586ba040a388c53f04a2072a378c2c505920b346818d130ad207da371c0430a620e2a2f8c0750ad2448a290c17d02fe1482296c5630ba9048629d852c812f) (ReplayFast.packedGroup 6 0x4aae26484089f57011c5424f438ad21972598c6cd0fc11cbe30e80470e5e4b2c7d5872b8c3a4442167c34d01e208bc06691cf0df21bfc167872b1e862cc27d5c04713120d34078861d0d0e1f2c7978fab03191cbe19a861d25564554918872f051a4b6c888d2af239d1cbe955861d008e48c4888870b0e5e4abc966472f845e4c0c3e591948e172a5498b8f2b25b10b1e1639238848b4ab412242c78e0e1c2c394872f058d4b6e0238a9525464c5a955c61d008e4aaa96bc20b1bfd4b2e5268ad72596167c378c7030de14b460668112a5574abc9655231869a0d3c4f4515586ae45528b3c0cd1311455635383708b4f17242d35149894e1192636c4bb095a119256ccad9132e0d446364c6f822231ba888d2c9166626cc37c834f1e5e48e284ec6ff019a08bc395824498db2b644cb8c6d259540ce2ac9352a063191421d800b89ae002a5ddcbbb1b96459c64a4bbb9776081c1068db49f8701c403a827a9e3b05a48cd4e39864e0abc12b4d338216322a658d14906e1326664f8e0703fe37525ddcc77040232025d4c55f0b052e9631e8157206511562ad93450cb9011e023845506aa3eca347c5c123511156023868f06ae3eca1efc3df08a91a3e99e804706a60c8418f833902121a3c5d281b71e92095c15c81b71f222ea4200840702f20f225d2cba5008e0d4c3478a3f03e646b4913855f06da31c25d2c04706a61a3c190831f067204245d281b71e92095c15c85b11753419400e8fa102f2157c1154ba5808e0d4c34781d1067207cc8d692270abe0d4c19e8321175248b47e18977172729048888b928d1f011c18f833917762e940238353067a0c8419c868f154a26cc599881fa4721c1c7a58185103e2c725d4cad9132e2ea4636c6f91e5e4b6a5d4c185103e4aaa5c9c1852462207e0628ba88d1f011c1b6833d063e0ce4636881f1a2a1a3c96b8ad88d1f011c1b68e07008e0cf418f833903a6265c26c868f18320b4c9ac481f808e0db41a980ef103e2e4c56c481f81de011c1b68353067a4ccc07781d3103d31b64ff897714824a8c91c4ba5808e0c7c5d28339177706dc9968220974b011c1a98a3f264a0db471f8e0704060b2464f81771b212e860bb84909727074c999481f932e207c8844b2b89be1acc8db47c786a2136481891a8808f4c9c5a287c7008d232e0bc822a903b18fc5954047808e20740d288cb03da07bc5d09001116e2e4a5d0c047103a232c0f6833906e20694355867f116e2eea5c9cbbb0d021a0c28d48cb86720dc45c988cb0d4e2df2465c04706720dc4516881d04660424355867f174207dc927802300ea232c98386c90a192e86023833906e21aac40e85d30ad2157c80e8d4701de13344f38ba1031a0d2459149e793ce26cc2b891549727011c19c8371145a20740d282330d1a1aac5c9802300f601d414085f30a1a4c2a5c9c1f70b9a15a480e80ef17260d448848ba1a5c21c1a5c9c97713660c043208e3c903f3cbc9a8481d99320ce40238371046609ec7b68109103a207c011802100e22e8435385f326162e4c5204ba18212011c7b6823304f6207440f86ab0cfe17442e9823304f601c40118f6d021228b446586c917264962465c013003a0ce40e1825704aa16cc073481f903e3dcc465481f84660ce433f80ff1ee64034014825503864c1a40ec23304f63db43468ba10d56207440f89770be64c2c5d28b9297430d4499148cd851a0baa465c6ab119a232c9854b95818a3c72378c7d70d1514be9898c9e81fb14bc12a4047a67a1f1c02380fc871b31b465881111a15011e19c837102124b4499c828d008e0bbc516856903ea01ec3788b950b0617fc84e922d071a31b46838d0b066608240888d01049632c25cac3391a651bc69168c6d1c72341a286cba11729011e14692d1067201fc0ba816d02ca07d415c86f10a1a157c0e0900b008e4d5c19953598e0e062a9abcb972683301c1078c1aa67307440f991ad0abe4ce4516533b8c8a38f299cd22d1f854b469138075051a4d0295fcc6d18ce043464852b38c620aea84ecb97177a043c6094fc398da4acc71cc20f1a1d03f607e8c99836e216605682208f8f06dc19c88590f8e2fbe15c885b8c3a04ec95b4859864e2f0c7a486638b2a4b9a07ec663051a0bb4175863d01fa265c42d8859051a0ce40b4817502ca0ae460c81c10fba00b460e817f15b219fc96840fd8cc6042414682eb02ee0bb419c837102d205d40b6816505720af484e86f101fa301c6fa8e3904c64ce207ec1c302124afc07e8c9917de340c99d80f1103d32661018c6d04c6326207ecfc301f94afe5f88203172d1bc695192be8cc71bc43318aa513fe0c04882d22d220a341a9a8c3390df21f2c0c18185232a1a2409d80c5057a1654193825a8cc74d4450b89b301e2441433153558d92160c9a9c55b0d454d469aa9353068e25dc8828d071a060b249a846639a0631b41018d0681db03b4331825aa67f060c0ab933ea6a3061c3838d0d0f9a33fe33b86868de3026c0bb9351154a44149168d070de233fa9a8c17706720dc488293551a0e33fc6818d0d26a21bc43538a1703fa08143388d011a1e344c0e1907aa6ab28b407889b326a7074c1808df4a6a3341c68686711a0e33fc37889b31e5a2cca699c1c30a6a0aea638d22d18e234cc1078d1ca69f160c364855b0d394d362ad865ca697)) (q (ReplayFast.packedGroup 6 0x7441088256a6e301240e6536fa6de44247a789a4a6df3d3c58652cd952a38fa848d2cd2122321484e536b9c6e08346e053699e5e1f64642832713cd459e1198b930fba1c1c4f34a95860e4dca135c26b22124b4454a426ba2ce044a134c26b061e09a27d3c7031f4d4d9e0238a57209a2c2a992d32526e54d9629a85830a1618ca189c7070e1a1f3434486870b2a0a7412d822d06254c961839104a62714e412c52c98bca1a22949c4292525490697084b91fc53e9e3eb8f4e9edf3d6438342c7858e28b2655c55f24810b1e1638fb298e30d8c58ec5dd1e9d0a961528686858f0b1c1b793711c7d0b1e1638a2c947f050c0c142c7808e0b1c7ba8c7119562b8458b836b0e9e3d2c3e692c9163a060c0c2918f0d0e1a24119813b018a2c9c30e8595147d33d60a18f6e99570b1c6388cab008e3dd467a4f218e9e4c9a67acb45150a3c849934cab808e3dd45c9874f264e2d125c9cf4b0f9a32aa163c2c71645279e1a88fa6858f0b1c638937319ea1a3c67a82f906aa011c1198f5f1e5e3c6c33f8b7b180a0ccc5c989e70c4a38ec309936c97270be41a4931309be2e4a891c7a91ec243ba812c349224533d61aa86a7204a4c9467a909ca64b2a548d6c625222143fe3119110a04b3d7c67a9024a13b1f2c7a75025a04a27a27afc6f90f9632ae0c28f5f0d1131c69b89104972718942b88e3b1c6e14d49aa4701a2a245da163c2c70e024d4402393668e030b1c0238a0b142e1c049b28a20947f4d3c12e839d073607324ffc6251d991c061638977142e27fc1a3870106e20c841ab8b93147d0b1e163936a903f2d145ae8b6f06c61d3c7a590fe858f4d4402382c726d11c2602b90e4858f011c38482c715c22994552909d25910b1e3848371067a0d5c1638e3e8e131c24552837106420cf41ab8b33264a207c4d94709a6de31c216cc16109ae0b64384818a98e32b0c0e98cab1c2e021c0f991ad18e14dbe023936e8e6b0d8c39a82a68e03011c50589f313fe285c143822f239e0d1c380509d835a42729b9c04715fd4dc60238b2326df0be457f42c7808e0be454d89a514ae2c34078822f058d4db629a8632a6d7011c9b4cf751c7d4d9e5058a21142e4d9617b8e3e9eeb3dd45708303162d3dd617c82fd15d90aa67ba82a898e3157c6385363818a1bc63788184a6c3096c12b804f21f94d7e1c0837b08c54d76027804d0571207668b881d1665345e32086451719328e56c874c8217334c651810b1a2d34ce6608d331a0d48862e892208797403403e807107954d6e15e805305754be60de92f8a6b313641a8818a97f70d445fd535382f24d129a8c35506e144261a89108a047408c5bd534f8992104425c846aa68b40dc02482b8a67b142c2c15339a09a2a3a999c5a316d54cb61d583cea64f0cfc1b15323a69e4c5e29c8535057d4c4e8918b748d1f1a3c542530b84fa09fc11c8f36a6071704077827ea5f714442848660a5eb10f4970c38f1f3107160e282be8d3b46dc34e84df0ad2198208ac69302294b6e0d381a504f94b6611c80fea57b137c351526d850209f403d900ca3370834645505b81fe47b281bc2b924fe072a812c24516f93eae038900c9e372df45918cf5848a27525efc1e504fd011e023933c859f1a0c82d411584de0bb2023c047022a0a347d58335059e187431182bd02a241345c342cfa2223eaa023c115051a3eac1678355066a011c67a81fb0e560af415d926302ea05e429c919b26ae2f7c936833299af10f4264838f08c533362998583119714242db4115822a3eac347d04d16f509163ec868f06923cbc3ec910905a203bc3a1822d0501045619a82cf06aa0dc40848fab008e04540fd91110c3a1cbc12285f325c2232c0668cd691970d5419a83710bde17dc81280e5238e47b4014923b1195091619a82cf06aa4554888861d0e5e07ec023810925b603bc81290bb0c3a033492a8cc117563c6c2ca8245082a0a4430285770cba19ac6664115866a4554167835506e23eac023872b022a17342f992bd052240da08ad1cf24aa1bfc2ca86e702294af69318503206f197473d4115819a0b3c81b832704fa0a0492780ef0abe045420a8604a06f0b3c023903724c608b427f924ea3bf4afc03f827a99eb0cd4167835506e20a341678355066a444430e82bd02ea05e40a891df25b133761a492bc85a30d2c26c8c1d05a2062a66bd0bb066a0b3c1aa8371145a4b8491d901719ae337433a8cf499af19ac3338cd6a5c30c9c13782bd02f208a296dc33506aa47b4140827f23ce0c9c15e813b029a051c0a892d903c600b49a588c2a5b3188c51a48cb8be63f9c0df88cb057d48ee340923aa597013402782bea57f0a0413d856503ed3f162648fc4871b4afc1c6810b021e330a957c60f1ed218c2956c4450985228e797872d030e09940ab81d105d5228645088a3005944a693f91290571321626c83511e5e1f64642527f8572150c15e5277857614fc9315199844608ac03a8fa0848b49dc1224ad98fb23072124d2ad04911cbe0a692fa8e1702b42c08228859f4c9c16741d7868a0da20eac1d703aa4662167cb45008e1c2c93f83350e5e3eac1179037051a0b3c97a470b866a455419a8ad90e5e48c4385822f206e0a1411787430df2473a81bc0cd048b0aec15e81ab048a40da385c04725b60a343854ad9808e2b62397c72f2679) (q (ReplayFast.packedGroup 6 0x187492ed25d0d0d4ace28c850725654e1e7358cc5048637229b9c4e91f3e06329b4c34d241125b64b6830113554cce6fe82c91b0d4b3624d88f6a3a7134c1a191d2a53f0af43079261a4fe4a7a91cc77509d548b651f905d2049466600f801302a945ae94c91fc8eaf0d143ab916493d30d141a189e8a2af01fc246430b9e961f340c28689018a0c2a8a9cf5b0d1142460b481ed05e140f61848e3ea04714cc7b84f758a8618ca697c625212134766978d1d0cee34d26a5c53f039d0b8e7ba8a1714160bdc510426b8bd2399a099c2e30265032e084819901960d5c1354c05802a004c07f4b8789be1a8230acf470c2a130a5b5c29906652d56150829f1a952a9626f91b6826704cc37b481f837a028c11046f78c2e0a6216cc34905b1099e0e9830104ce455a152c1651809032e5be804701962bfa108c6f703bd032e1528211103e032c084843720463abc1818aa4903f0844065881f06062d1240fc3dd04222d541a283690e9e1f349b886870c3a207a5aac21116890a96065903d0422011c5aa8b6b068a0da418193710e9e2e1c7a587cd030606143448687054a04ec06285950c3a4d3c1ce839b039a378a5b5cb5516d60d1497f4211a07a084289dc34f247144161ac9368a123188c58242a9850e0aa282dc2631c0d40f60fd80ca9ec7110c26147c18ace1f02599c34906a22cca798c4ff0a7e466268dc50b208d2e963e690ee95270d640f0835109b230545d282ec8ea31d442ce92608ea34ccc54940cb81963eca16bc287067e4c9c3a882d69a0306e49c34c71804e008482d4b3b9e624c9a54dd08b09722a6a585c30518e10a96152818295eb06ec12c4aa5a2462cea54dc4c9071e104231bc5410c6d228e12a858710e314fc2da47418a8218c2154c2a9147d1cfe06d825c8627417490340cba1220c4c0658a2d008e2bfc084874106ae0cdc96682330cfe18947a787d50d9a061406290bb0e7d1d061ab873d04660cdc0f08bd126fe1a4c8e182ed02d205dc0d4829501fe40348fd80291eaa14cc910473d866e0dc2065ca2d06264244065873c8e7f3d8c12d87370b2a1f44342473da6e60cdc39e8997154a18947a7828706920bec3e587d10faa1d0c39b86cd045a454a39ec357066e19fc7d38185018a42ec3128f4f0f961f4439b8b23068e0a1c17d8743045a3d8a185c59504b1061e1a3913a8227184c31940cb86260d5c848833721aa1a9c1628361008e34044398871134a2a6c58580f1069a448c57a910506161cfc39e87410dda1bcc1798113018a032c0c3822d064e3dec4518b070df21f2c9038183228e1c1c0a2812b0e51061e85d833706ae19fc199825b052a16cc2d586331a35044e1a680f1030a044c37c8f2f240e40f40c34d018626424468091049a37042490f810322d619ac6894d01808e3e9c0c2818305460a7c9c58109245a040c8b58d01037618cc32790ab1a26086c68d538b866e0d5c33f80c52176011c12a833303760a54319916b821248b48b553898cae410a9c3c0e304a94e165c9874e86270c4c5be53838c32111414c5153830a454c153516786aa0cdc8b34313945a0c4c7d94ae1a7062bb417f8ae0a7070c1417d8b16a7030a54176537f83c24df61ac8f6ca6f7111c30d42d5850e0b529bccc9f199e04447335231a4561f7216ac2f705a93d7e340829706653c6e012801701cd0c4e1898f1b2121279e79787d913cd3c6e1aa833724623c6c7af5231a05e2752189d09116fa2b0c08493731f9648c418989bf1ede48e2189c33724624dec0c28183018a0c4c9bc537b8df23cbc9bcd23913a94dde2c086028e6b0a1c17b8734a6eb3d2c51f5371947e3d848c7536f8372028c115422383460694111536b820a3a2a992d32516f90aa60a182a8a6cf06e40718258a64b2b0c2e38b7aa633011407352f3868a45c618283668e77190439d47e3815a05ea3efc2410e851cee1a582fb050e136460e8f2d0fc61f7c077822d0e7645c413d52cd85f62c8a94dc60f0cb948f61ad9318a373157428d40978b02025a08ac1e117a209fc1938114a05f0d640f0902f0e1a1f8460e91a90c7a17048dc502f86a21364884818b01de055c8178bd0a41706240ab91c3182a1a4c94d5091950a473c7d39372a05f0c9c60a4d33a5e63052602c29318292a560778bd0842308445164a5783da09ea391c2331eaa1a3e12b83a5809e0b1e29c81cc8423084402382c726ce0c1c3128e3b039237040d68a930ae24d9471b42c78d1e0dbc99282c706a61c8c023810915fe295c33f8233074a1a247ab83330faa0a543668185018a3d5412a853f039a005400d80132442482a52bc5951eaa03147d381848e471a3c10886aa8dff05e41e8468f84220b1c1a9826b86e20cdc3474211858e4c9454a8047259a1a9c108826b0dfe1c8c0c2923d022210a471947238df21c0c79787d726dd1bfe04380ef021e34cc719902f0bfe4daa135c2c7264a2a5496682110d4e0dbc1a98c05180e322c0bb8e350dfe0c9c9b987231ede09aa37fc0471d52074437f91cf2122295a37fc6ff0e061c943eb82150ce61a1a391c0ef04f60a0476585f31cf50846353836f008e2e4c38382110e464dbc3ea86cd030a03140888f550bfa38ca391c0ef021e40742fb8e3284230dbc5c9872304660d4c0238c8b042203bc08980c51eaa09542d79370842308cc80e827b0bde) (ReplayFast.packedGroup 6 0xcc425a84ad0346315462b853f0cce154a151c37d17b21a0c34081a317f22ff43db8c4718ba158c28d854318be314c1c287610dde05dc0bc8bdd179630f415190868f6f0df434186810346308c2b187b697fb2f6420a83d097f32f642f285c10b2a10544438c0b0c0a0f8c5af47b78a36150c3db4be1965a303a3e0c7c10f0d2f6e34193ce965b2f64341867f165a2f6c2ac85d50be630ba596cb2d18452ede3418870965b2cb44438c0b176e2f6e59683a1078d2ede29c8683176e16d460f83e30bca2d7a5dbc5390d061a040d185e117b60f8c1f28c1f012622fc5db4bdb96be226c2ba851a97b32cb46094bb78bf22eda5e7cbab117e307a596cb2d154f150c5534b2d982e2cb43db8c5f0cee30f2597c205180d2cb629c8b2d154e2cba5d1c55f05d92cbe60b8669184d2cb629c8aa7012630ac2ad85830bfe305c61386771c7d2a9e0498681223e31b43184887812612fc256840b117e1022440c0a11835154e3e08c588143068c29c87908127028460780930436068c2a9854318361ede6038675184d154e341868106fa4f92050d431172e024c10d8c1b01260284a1685690f0d02862a98c0b184e018c0fd86810a86428c36a8f850c62112c050471f8d0219fc2b482e90cc9154e60581fb0aa619d461d40a18a46418204ac6d31fde4024237865e812750c41148579034614e43c88881180e024c3418681285a146c3db8c41006e07ec340867f154e2fe462880950e3e0bcc05047b7965a30ac195832505da07ec33f87b70ce22ff23dbc2cb110e18fc3db4b2d8d0219fc553c65b02da19723dbc7b720112206a188b968f231a0c340837d23711d9e0188111011d024e195832505d650c40fd84b50976068c1148539247e1d9c2a485770ab2157424a8093174630fc6018be118a21e4462c409398e60c9419582eb180e303c197832504fa19fc0498bcf18020b3423b8881165e171c596409381261c7c3b6942517a52206551863f154d1d9e0d1832b064a0baca1882290a7248fc3418681285a146c1be832b064a0bac0fd888117362fcc5eb8c3b186e1d9c6194881896a12ec1be849517b22f3c5fc8bfd180611c4166888097b30df425a84bb092a31245f08bdb20de2f62624c37d0cfe0b2444388810c7e2e8c6288c4918b21d9e01b8766a47f1a0c34084b50cfe156c91f8664a863087c60d942f980e19e460b542d8d061a040d1837b0a8a146a1c2c527089a0f8c1c2542b882e50a62ce84aea84f167c2d1894a844b15642b28224a2570ab4895542580da11dc1d44fa589923e942354bf7868a2fdaa11c5c71de1508620e80f126e5507e1a184d31fb550762cf84aea60f19fc983537389a64dcaa0dc33717254e861ac93a0a8331d3c3aa8f4b0f9a1dd4a0bcfbb0d0d4c9e17f93269adb0ca419182ea853f0a7c1508d6ca82b0f5420751d9858a176c81450098aae402238cc71903bd3c9671d844d1c5d375e6f08dd7089a376a24bc49717e913561a284d51e4a075a654d1d903053286650844d1951504e2628462a82312e42558462a81f136c8ad540d896213daa05d1d903092f562688bd4a81313242314cb1866e32c2a03c0e104b1501619a93db06e1500e263904b09ed3ce62628f38a46b0ce40db9234a3e34f04271508fa3e216d4341908e97ef2fdc5f1879d0f4a1f3436794018d0e19ac1b353ff851a444a9fec59f24bd4fee91c8754a7f30d448b253f7899e126c273455380c6154a8c4c23b23114dee14b937a9c83020472052db865a01742ca831b04b52f0696d8bc0a0330be480c4f5f82fa3d7a610cc211fb94fd626884d312f54fce18a82eea7e3007400980eaa1eb051c87a53ef992207fc6fd53ed89a2134c26789e4a7d715041cf536981e24da29f4c4d109a6239a48dc91b11a54aee07892baa7cf007400980e4a74b4e9427453e58ad6146a914c40724514f8e7d1848aa7c308f42c953df897212ac2334bd597aa13a29eec4d123254f6e18f831505754f460d193d0a54f0ce412b92a704b54f66193828d249d4f5e7c882288297005c147814b206d453607381c1229a4d729eac44102e514ae148852aa7a70ce40e092b51c720ae29e8c1a704ad4f3e29f85bca1eb111487a53cd82da23329e5c541057d4f2664882031bf54f1e2bb8fa0a78b14d429c82baa7872cfc0678942a7833df434353bf86a60d547c849db893612744ed4e39867238e25c2c49b093a2e125f1c4d117c54ef66e48dfd03fe324a372c28f06560a4437253ad83464eb27dcc4d31f71037e06f802ca7770a341ad82ea93f30d344fc53b98a0e14542de53b78a7e44ba87ac28f21e9474626991d103114ed61a1836892372444812891aa76718bc15d452b8c5a14aa15bcc3508ca0adc23153b186720af29d7c4430c9a123a974d2e91d4d49ae026926aa75b069411053ab9e9647f2914c53d245125b64b6830905fe25aa9c0c35b0c9e4e029d4d20f00114e9e0b093a2a74b3e7c0c553a389a647440c5539f819a4e7a9d0d21f0d454e7e06988daa16f19fc14690b6a73b296c8ee892ca737070c29a8bb89bff4e6c6fa8dff041e32029cdd39b192a0814645539b840e080c71b4b4b893612745a55399851e051c09c539780f201ec466525b9eae496c19953958bba0daa9c9c4d309d14e461808eb0a71f142c27f8630a567068c0d492b2a71b01e4038817aa717))))) (q (q (q (ReplayFast.packedGroup 6 0x23e41f48ce707c633821f4c3e707d23b3a47cceeb19da0f9476b48c58eea2fd2461c30906d51a861ad86a09183137c8ad48bb86a6443a45bc34f284522c668a905b1d1522a61aa8f6c9143134427648819b9632541048e368f431e8444081fd25ad227e24d91dc913b279c7bf4813865e204a44dd3ef1b8d22066fa82011c6d21ce07780c5024d2066915879c902700c412b480580620cbc18e825690072cec8124801974a1d3a331c35d0cc51ff69d5879c89cb3e7c27247d3a5be0dc23c3c03121cd1e0e51f87738f06115a333c30506d5198e2e782808bbb1774902456d83960afa2a9c33523050fb6877859d0fa61dcc1f64517850e0bec16cc64505b111de23b8da88a0b0d4c17544f1a6ea1e72276c41909d1128e0ab8f16843f087c0e644138826393a235c4db0919114e1aa8ff48867136c27b411586b60452205d2390fa90fae26f84c287030cd48aa437f89a60d249d2437d868649721bdd0eb030500ae1468339231500a60cf81a10e51008e1a6942080370e0445b801b06fa0dec2198662803700ac1f5837f0046006c01480e708a611ac2a9889d1002102c067843109e633a2235c4f109e63bca229c453003600a401580e707d6008c44e88010816033c2188bb119d22ecc2778f4688a7145c1f585050c620dfc01185530c463c4427a8eee8817200489188c487d70e042b688b68703008c27683eb07020dfc1bd879d1e961f342298183030a1a1c344813b018a18742ca934f11510fae1bf83eb0f3a3d2c3e6818507d21a221f5c02309d90e06011838106fe0dec3ce84530cce22721bfc02306f6390c011840b116e1e1c25180c506fe10d4215846b07d622ea235c02308d5128e011840b116e06147a5879d09d90dfe1bf87fc87d750ac877859d09460faa3e0c62323e10dfe0628023081622dc3c380cf06fd1e1e01185950d121f543ba84ed89d2134c40c437f8046102c45b837f09da13243c384eb093a22a23c3c79d0f9a451c45444ed8046102c45b846b86fe0dec26583810cce1e721c0c4e909a6204a1bfc37f06f610441c0813b2696060c44e87030fae1a1c30e935e87030dec1c0846b0faa1dd4275849d08ca2272235c37b07021a1c8a3861d08d62272205c40b09ea13c4276440b86f63b546228c43100500ae213840a804710541be837b0792008c054802a8a930d141b3402b8ada00ac28b85050c620dec3118e490aa639ba015c01b0052105420580e706f6200444e80cf0b4a33945d684ef0f81008e20a837b06fa1e1c1e485050056008c00d851700522204461854911421694054880510e6039c06780470c4a18cc6714881a6e202a4439440b898e102a439c805008e21ca3e0c37b19ca2ebc3e0480389de1f062798f468f0f10541bd87c10f0e1e747a587cd0cce1edc0c286870d1203142ca840d0c4622723e0c41506f60df41e484cd0f82133c45847878f0e139c20a837d06f60f2424e88810a92126c44f84190152200a440c49b11811e1e20a837b06fa0f243c3840b094e1f060bb91f28f6f3d2c3e6932103091e1e20a837d06f60f2444d84192101199e7a587cd2432060a331c0a9079116961f283e325c9114e7a587cd0306114c343456d86f60e04262856d10b611922b6c37b0702504a205c37f06f64794331840a8aa7113422792b689db0dec6258c4d09da3d1a2a4c37f06f60e0426484632556102c25ac61d0b2a4d8a256c0452495104e73884771b0d0fee2c3858b05010fe621e914922b50bce1058e30854739741058e32812b159c3bb409380ae00c461c91fe806300c460982a3095a0bcc049911f285a0f041df83b3012a0a8c1df82f30cf2306a103c04711f1025633f8bc7187a2e6c61b8fb10ad22fcc209820701290bce17984f518b50bce04982a3186a19fc1fc82f3086a0fea179c093095a447c5e482a3187650b42a483c1077e0ecc5cf8c53189e00cc107806301220bcc3d784370bc215cc28f8c550bfa316a1fdc6ab18b50fe61fd83f90b4912b61518093186a0cbc18e84ad22360fec1fc825a895b024c1518709063a0cac8894031a85e00c217acb2f17e100c601882a30786306a018c03105ea220460742f58062303c151854506f61a0c25f8331096a12b40d187c080630e8420a82a3006250b4050c55f079d023e27086aa80630284151942d012600c45cb8c1f183622fc2ac8bab220e308a018c2f5172e15bc1d082a3285a15b405080930cfe018c9a08553012a199c0478031179d199e050809302222f3a04ac6d323b202522a9c0a101262ffc60088bf222a2e9a17ac2a3285a15843c340a181422e5c3db8c0f054650b42a985610aca1edc0bb84b509761254192832b05ea305c5f88c2b17a611c41698b208aa7024c1518c350b2a0cbc18e825b0cce105419285530c0a1d841408ac5024625545de888781e2275a3dbc3b705451d86038811b2019199e15180a107862e5a050c5950cce1054151942d0ec202842b186048ec30a8ca168575010e19b620a83ce8ccf021c20a82a3285a199c440866d079e12d425d855b0916305c6078c2b08e22dda336c5e51836156461146678bd215bc0499341145d1696197831d04b5154e2f485e518b90e162f285a485472cb415180a1181d0a8e5f082a318360df45ec8415110e1a040d18aa7070a19cc3368c6118c62edc5ed8567232d0e161be8683097e) (ReplayFast.packedGroup 6 0xd1441146e7850e33d2372c42709ed088e2c082228d532034078884a8cd7189441b464b89a613645be45b9862a0baa290c0cd10490aa617b82a88a1b028c0dc822085b3173c35142ad8aba424a103c2071d6619a476442078cd619c47844125a84e241c2ce890c822f064408b92db17de0d5495c8233066a0ca49ae8bc106e20ab415e82b9036e44b42908fc318ae068c52b8e611852143493f8197024a45543548bfd040e18b416c88f712ea28ec51984d3083a12d624e87c085b3133c32288ed1432285420e849b0f8104961948335024a25ec50d8a3d254640920cbc4b7097a122a092ce61096e12f4092896b0c96122c4ba41258b8212dc25e87c702ae12545158b9d1425045e5f78355257208cc19a8f572476045c062812505b23ca40e1804f17822fe45ee819701c212d42dc84d1281516e637284e909a6276225ac4b516fe459c4eb44b5883a0b7646e916712ad065e0c8823317de3cfc08b83551e7a0b645e18f29009e12d20c7c2810a4a09ea092c18f06aa2fbc79e823305b23ca45e181c305ba08cc16c811717de0d5495c83351eae065c2dc8123024a1b9c5e74197822e08cc794804f06aa2fbc79e8bc31e7e0cd41b8819709ea12d406d8c011f861b9e62b83ce896b404c62692be85b30ab408b8253096a0afa0c7c117018a0d54119833524762fbc7ab92b920022f7480e8bc1023a038c96592a70c3a1654378411797de3cfc1aa8233066a48ec7ab90f71e92095429f875d031e0b6408b46e5a8361e722dcc04712a50b660e0853f06aa43a445485870ab22fca0c7cc0b08da22a208bc35517de3cf419a823306e243dc7a4818f176e05dc2488116831f0d542dc88a90ad24f6208bc96106aa0cd411982551e9207045f78f3d0eba300c79f92bf01f206540778285022e0b6437386e5040e24d40c7895c8dcf24dc47d895f031f0c040c746e592a2126c4b191d102c223b216cc8cf11c2239446b88e3093615c49c8411786aa08cc7a48bef1e7a1d7479f92bf176e065404380ef050a011c08b82d90d2b10744eb42d986aa0cd41b88bef1e7e3cf487b82331e921d7495f82550382300c5db80f9032a02fc15782ad19b60f0421b846907fa1b9435586951cf5045e16c84d3022e1b9c3cf84e892c715c424d8e6885b310745178b77164a0c0416c496186aa0cd411982551e9207045f78f3d0eba300c79f92bf01f22edc0ca81771eae03bc15790f70a7e48ec1b8915517ba4aa42fe8be1115215a42488cdb12c6258420c89c522ce2d824b0c93111ba0d249048c5309362582629c6411e59258e02388e312c624d468b8f2c976f2fbc1aa8335046609540e08f491e7e1d7495f8f3d180603e487b8371176e11b41e785fd18a52ede1aa83350466095487b853f06e22edc454475d866a08cc1aa923b055a1d749c68b2098a713d493484368ebb407403d88a885bb2ea436488a8855b08cc5f7833506aa0ab494292db06650ab65f78355257208cc19a8371009a2f0416e8f29038606dc3ae835504660b74794833517de0ab4199852118ae314c0708fc318aa48441e64c5780fa020c13d4c5584660b74794833506aa2fbc15683330a423f0c1e74c5386aa08cc16e8f29066a2fbc156833302fe06448a642dd97de165402e8f3f06aa08cc62984ff0b660b7413d8c5503ee06446264c5598a614cc0bc900e9103220462a820b2335315663b820f1b81314e1aa8bef0b2a01741198335009a4ae45e08371176f17bc5fc8bb698a3187495b4c4f8a36302c2ac83c697df0cac19a803110272fbc15d4763851a295c340803110261d8c15d4c4d803a004c0734c4b893240c2624c2192655311e0a88f38988b0d0c94a92ba98870d0c7934c418a6a3e2a61fc6530c9a146a61ec4d325752c861198b20987708cc7cd8b2184f63d545908254986f1b1c2a44c339e5e3c5a615c4df0d35308e7a587cd03063d1434347738ee6060a3c1c1430f05307e12682510665306e2ad86170a350b3616682c91c09305e6c782cb1aed3056052809b00591ee620f8ffb0f71304e61a93b70819303e15f8c35269d302e2c385630a351e5e0c187970309097e26d825e980f162405d83da8037006c9d04c0380364baa600c01b24b52ffe00d926a97fb006c9104bf980364c1a5f9c01b24b12fc600d90c697db006c9394be98036487a5f3c01b24992f0600d8bc08a43006c2904525803614923b1c01b0ec52f8600d919697bb006c7f34bdb80363a925ecc01b1f392f4e00d91f4979f006c8c34bcd8036414a5e5c01b20152f2600d90028a37006c28d402d803600b23e9c3350fa5087e024821e978f4f042734bbd809a445a57bc031186e082c5f441f1a1960bbc0f8471f806211bc238847317da1c7c5e6471d8a9a1c7252ccaf714a2167452c4af78b46167c57b4bb7832a1aaa3b3c5330ecd2eae0188be71756090c60f4bb38abe087499547678bf216da01dc03b1ffa1d9a5d8c2770bbd2ebe340867f0ab6196a5d6c6810cfe4d32501ca0305fe28125d3c4ff0cb52e961a18b9fa53206125cdc01b04b6095c05b8fae972f08cc5e883590666305402e80790b2a2a9c12b4a5780360d64119828d1e7e4ae40bf92db26ba00b49cb8a5696770d5c95e4b2f864e0c6415c4b2d80ae30d487b90e481bf006c06c80de9643006c29f8524954f006c290800891f3006c9c0922087d3)) (q (ReplayFast.packedGroup 6 0x2f442ee8a06915b0d648f6823304f607b445688c711924b6c199833717a22872464c23317a203144648663030a1be4518910512e123261ac91ed046609ec0f68bcf01ba035c07080c51f361d8c5e881ed25ca23242ce8a22919328349b88a37029211040b28bcc85470a8c6e348c786b21a0433f8f9b0d0608cc13d8bc9100a16bc7b248ad86b20c5c1498295179e30ea3b1c3390ec5220e26f88828447132411148858062307a426c3491099220e0b6938890ff15fc93745f1806217c243bc0311f2921d601890e88867131421941a98352306a437c5ed204521a619b935085b30d7416c486186a63bda429c4c52295211e29a8ee890470c844114843806243ca1fbc3f7180d087e29c821e868f16ac90d41d5833a0752133c34704cd0b5e17b82d68e6b0cfc39a469d86ba1a7241cc347203120de0a693d290670c7c9ec48318a663cc2414c5332735208e1978bec8d3f137c61f869e90430a5430d4815883a28ba407c34313f1202e14981651d5120260709304900f033c97247f986ba0cca3f6c11d04a91fa61a184d3283e0da40868f328d53033c35447e789a63cd23aec1a5034632dc65e81fd19811b2e1a192fe8d5330f407886ca8cb718743f34521a35e13da0d3c65b034e06a4290875d1ef6203a290c5070a3218cc1b4925d0e9e14847a587ec8cb706940d386a9062a4f3440781a30a930da432d925c834f15240d388e30fd2064c94a881510a61fe490388ac8fd30d0c1a0880a834f201c0d387e910420d0c8ba859f101120869fe88428fd3069c40388c710420d0c26b92c522f60d940ab816110ea220c41841a7900e069c0d187e922f63c7c1b28625018a165412e833910d11fa6403834306d61d3c3e691470fd21a1a403c2ff06120c14403882305a620a4413c3390d51208e0d28847106e20e49dd815710120d0c26b8860900f0b4c403883310370d0c9fe480da72a3d02300c5df0c01196e30e874f25ee0afa2a4c87f10460d1428c850f0cb606940d48549060a0bc41768157062a1aa4406886f22ca3cac9ac454990460d142a447e98c3a068c40d93110fd1208e28c850f0cb6208c0d281a903460c14176882710ed208e442874f240a208a442c1a31e961f340c186871e9e04ec30e82bf10ed21fe43f88c9110a4c9c3a68f2f204a208a43fc34510fe15262a4874d0fb24594456487f85fe21fc483c63f09a921b626e886c91c713748e048e18e9e4c9a33dc623093219ea441c1a50352068c4668827862a209a2eec3050bba3d3a436c6a50859219e7be93f690c34a540c54831906220e2426c1611895212e8849303235120ae24e84e6904b134c1b38f1f0e9a1d540628f2f0eea063427480ef082a049a407c343067e203a3f6c1830fcf04ec79c47e5904a3a02169c1a503462162165cca30a91008601082cb062a1aa2166c7e5059a305c6c042cd85a60b346fa47e59c7a0b346c745159ba637043388dc8859700841a985070a32068c28a87e50c660b2c41c8861105606b46e847e580420d4c1aa82cb109a0d5c44287e50a2a1a1c3e58f2f2276212c3f642cb8a2a00841a983570a1e141c28c865d0c663a340d28e03059638ea3f2c51500420d4c1ab880f1046143c28385190cba18cc3208e8c8cd717044584515804219ac28a859506ae0d4c3f488670c4a21dc26c9153227d145628c835706a6143c32e851510ea167c3f2451586ae0d4c28a87e690cf189443047e98c4a203228ac5210992494428a47e78a4218743f3838f2822088a3f3c5190a1e197428a85a30fcb3a0c31288770c82218228ac62510cd088e2149224804300843f3886d032a064411185070a3218cc25f85150032009c0728bab019a16dc9dc8bb508523f8c29042238a0e1464319867f034623843f48beb18ca06b435582230fc921b63f385070a320084319866b184d209e15c815125651f9e010831d0d5306a40d188128043008442145058d22179427440218d5214140d3802103520ccc3f380088a0b0dbc35485050fce209a418c59f1105209e66781a304863752412cccb048637423f3c019004e048c07246a98a0a1aa419a93ad104a209c0ca87e6904f0cd49d688250032009c41348258a0e146431981a5034620943358638904f20c4413819101c920c60d281a30486241a413c1a5034632f463381ff196d1f9e41881910fca473c37c8f2f100e134c95d8c71104d1aa60d381a90666064447145218c4a188c436450580ba3d5c29085048c73374470181ff1935141619a863906de1aa4486819103461f9c0bb81ad0a0a1fb417c8de2921b0cd431c86a9034606940c887e7035a241e63b88f79b82080c6da47c39b82322c0ff8df48d5306443f446398d5218e419a85070a320dbc31980a711c23a3a354c1a50346088431cc1910fc9148602e8f570a2a141c47b85b7277210a447b8019004e04240728335034a068c31c93ad0a4232dc65e8cc103fa20a415086f08a434eb40d281a30a42226c0888c8b18ee07f46404639a772042400c802701ca0cd4283851906de05e492086390032009c08480e50042068c07f8c711a3a1aa43e18dc716aa38ca3e1c7c3021a2d5466048f786de3a12471c0190042009c072800890eb189443a48e18c4a1fa207ec3370032069c0d1802701fa4f42425c0a727591f061a192d28f3f0c2c7904505834a06a4282475d8686) (ReplayFast.packedGroup 6 0x1f3444c4b6792a21a9c0818d1515a743244e948a188322fa445089e515aa033c0788f188da3134c3688c3c8d5325446298b8b15a62d9c20c86a913c5314e4a88c5322462d92629cc530046313a62ec6811fa5316e1a2834313c9307e1b4874f0f9a2ddc8778b5a92bf0d0c60f400b8016257a07bc00b01ed1e5e005879683ab002c0ea46bd80161af2008c00b00211ad600586b489fb002c27e4555801615523d3c00b0f4d1b0600586c08d73002c35c4c5986860d044ca4c55a2122de2629cad322462ae2627c9e322462722345c62b0d15312e1e385671c0130fe7ef81d715a930ee5bb904d150530b620a86c698533d3c57e4c27883a10645b34c1f867e26c21b9c3730d0d1fa63f48ba498372e4c3ce411583c20454077920a982f134c0118a3d149530564c38a3d13c52a667a78a9898171f6498a47278e4e3d025f7c50717dd301e8a38f5b2279204e19c81b7051a204a5f0c3451e4e3e4a5dbd1471efa20aa5cac2d305012a4e077925313f1222e7a587cd111527e63a6879b0f960d9c45eccff09cd229e30e908a9117002c0c1818521de04a401c910285a30d4479787d905a21d0a3f9c335051a30643f9486b838e07244fc4851851a2a4a40bc8170309141628281d6907f1ff4616481780162edc0c147db801618940328f4f256e1f54094813f0d9a058c0c287db0de91fce38387dd183a4d6431e815711751c3e1c991e0894b04ec97043798df21e6c3e58185264213a2005c00b102d0dde05381268017002c269837906ee1c3c252874517c21c0c3ea879d0d0e3eec453470f86ee0de400584d30e8a1f543f991950e1d1fce00584d3027621aa387c70f06ee0de400584d30e8a1f548af470f8016134c1bb8379094a1c0c0c280c527be2f843ce84e9082a1d143ea8fd10d12002c269837706f212943818185018a2f843ce84e907ce22f4445870f069a21447bc883f239e1fca387c00b09a62f843ce84e90e1e1fce0c887f2917b0ddc1bc800b09a611e4252486b86f20ddc435464f81520e3c21583d084270d6c32786a283a7074c10948b98886499a45ac28705f633d2457c65705b122663348686912b028c1528099004d224638390248017002c45a487d90ce3d3a43dc3c31dbd21ae85881828cb71f347a581830cb61a1a232c4db20850e760d38027073a11923fdcf4f060a4e523c1c6270f051e167a5920c8dcb0a347bd46c7871e2e5430e9257282216549738fe28017002c40b447b85fe491a1b9c61d0d12165492b400b801611ec3c284d9117a135c266819308f60d0c3638373248e0bfc4578fe110f90dce45788a708662e7420a842706e51b1e26b819308f60d0c35288af11721fec891925d0d8e226430e8cd7114d1b1e92e836908a21b1a1f6c4c70dc90dce1b9889911721fec06783ec90cb195c248470f86f20ddc252870f0e060634086818488f31b3c9da400b88f2002c453437d815205ea005c00b08f60df430e8625115e311c435478586860de41bb915d094911ee0ca889088f30dcc1bc83758c463fc48a3400b86f20dd4322834902c2002a1bac47b09ae0de41ba8377032a21ec60587330e8a11e43a787d5180d11ee26b837906ea11ec31f8c0b08f111ee26b837906ea0ddc39987450e9e1e143ea847b08f2055c0ca863d1e9e301c44a886506b6443a605cbe10f09301e1a1940097ff0cd48034887910e2b125fec1bb0afa08aa5f9c62d00592fbe11983170526095c7aa804f004d2fae4508be99f021ea25f0c37706f21cca5eec35923752e5626492b70d0e04ec3ea8b95200923369ed88cc94f329e49b88a508087454489e4021808600825ecc34517ee0d9c3388677228a4f725e9c4d109a6277a5e7c4eb09d21344269849d13bd2f0e2d88f789737327c1018e0694af0a349d84a13942632940ff8dda942707f41018c7a921b014c16345058eaa1dd43a687d9068a1344282925e91f30d747b6488f8b3a497a00cc01912191a7e00c869e90c7006460a483b8032302a413c019187d1fbe00c8c4e8f23006452b477780322e6a06fc01901bd1d7600c88f8812b006404a401b8032006a371c0190f21185600c86148a3700645ff451980322ff2287c01917d1141e00c8be085a700645ee41a780322f620d2c01917a5068e00c8bce81fb00643bb402d8032146a013c01900590086371853121d9006600c81a71f96006416980a90612284a00cc0190322223a00cc019034a0b4c0d187a103f6143c283802101fa160a010c019104e069416981a30f421464431936d17860c1c5f58de080330b4c00c8027004220ec07287ef019a1d72111c151044612e49704bed88e239625f5c2d3034a380c0fe8e3a905f136c7cb42d385a620ba5e1c62510c52f062ce8364976f04a401c80f6976b07f47164bab9d8a385c1008de2848f3f742d18246973b131421884f6964b0d045854a158fb23cbc26c8a15031528f620e941c94770ce485b4a33a28a4fe2515cf2f0fb24d6450ad1791839284e0d281a30f8528360dd8ff893f330d4029846892c711b49f1469ba2de46cc34d49618c0e161c30447878382300a172c0750092150c3c342df85ca0b7c199495f8252019435a40f780ca02c407b495d852646c243ac08310e924d6127824b1d9524360be8bcf25b523261a188ada52a3c5a3b1c23317a222b44b8835923da08cc13d8f9b0ec6))) (q (q (ReplayFast.packedGroup 6 0x383c2268e089b7f12f47bf4bb580964faa5d5cbab176a08141058dbe976b2ed46f84fd184660cdc8b18f7887fb0ef45d043ef84aa096419783ef07f90e6602883991fa1259e40a89669fc712f47ce4fd38e0e3cbc7a587cd0f36505a4b3c9670da227ea5b3c23316ce2c843e781b91ebe009a1fdc35504660cdc7bc8fb107f616d238bc17d0e2d3f4689a82589f7706dc9388f4893fb3e4480f849092e71b444bd8961869e25ca303c60712c2177a4b9c66b1de113964fe84e512e6463c4b449fd93fa463c4fb44e589a6139461e4c879426321a4b3c97b12ce22dc4bc4fb184b614fc12a4faf9ebe317a7cfc23301fe403400a825504b6458429f85b50b0e46ea7cec4bb27060cca7cac0f10b8e27627bfc44327064b740164f7582de2f2c16f4a0d875a0f3a301c5af0a0213fc5068602972f2e5c5a44f5b8bfa475c2834f57820630527a3c3c700960f3a7a2c4df237d1ed619c87b49e7f12a4885417182e205bc60a4f3d82a24bd279ac3cf079a17f488d825900a240522d3c2370b4d3cce19c91589e63159c2ad83ce9e570fa44a24f27989a096a63dcc7b12ad30ae4138c2a9d9f1a4c7674f238c5e305a790c43d091602048214f19815a47e2784c6e513593b7e1a2833f136d1286250882a9daf451c4e84ce399c613aa58fcb73227a2c7a76ac62324b93b3e1a388269d4b24949b8894e9d47451c24e840a9d03195c1784e7199ae216c97a48af89be22ba671cce309d139860718c149c933dd412c4e3d9cce34540878c9e8afb15f43024e2d809e404a5a7cb4f26e22bc270bce1712b535de1cb83cc924f249c6bb88de8e7f059c0b58ad117961cfa70bd37112552566494937112b1381e18a90e28dcf05f495643fd87fa130a17bc2f70dcd3816832817a982b305406d80269c07255420b89449beb134c46e4de39c3a0b2475147f98cfe08cc3fc4d77868645c2551cd77154623aa6bbc30305fa247a68ec5ff1bfd345e96e882699eb096c12c8053179533b627f85030a020a647f24a3793fa25cc0118a3699d303c455f4ce7846e096a672ce5f110e342a671c4d319c312744e84cbd893a2ab265bc17102de009a652c6250c462baa651c5c90b2531ee4aa85c7122d31ce24e894e98e312744994c6d893a256a633c4a921f131962c9802c98c7127446f4c6182ce12ca62fc5b30b5600b260acc15004d180e2ef860298b70b1c38483cc98b34c7c0424c558966164a627c62308ad30fe20e841916bd30ee03e8490985300c49a14c278bfa096a60fcbcb01851ba620c8b6088c71c2487e846282331ba408c43ef87de0e3260bc39b281130565e587ce97d3110c30d4b97a27a2c425c6c16d21f52e2e0db809923892b460b58ad0970312745a04b79893a2d625bbc3db0a22142432e4b67846609525b2c31f23612c2620c8b34960f12744de4ad5a2de46cc59d4ad38cae05b445d4ad182ce009a560c04312212ae612a82590a6644ca551c2f711d92a6603e802695230b4c0f7827e95170fbc21b4a8383de2fc2531c49d15152956094816313cb0b0c00849e3826a11224d1cca3264d26566218c1c8e632d9c54844ed987a3cbc3cd84d309d9088e11181950e61261e281905692eb15048e4495f989a403244ac59525d9215e89893608e63088c4a8873110ae2d0c62d8f2324be0da42ca874d0e9e3d2c3e68b79150606147a78233018a43dc7aa89a3062a279a42bc95111c62ddc5a188570cfe413454187fb112a0d0c4af89a3051a0ce460c8b970e9e230c4ba48958ff6497430e862315fa43845b6485791c6313c1a18c1e8e63088c4a8885716861cc461f874d1e5e2b4c62a89d28e63254443687311581215e5a1895118b20da43a787cd18524a0461d422383320d8411147fd8afa22548fd4731a6022d6a111c22316862dd4398895110ae261c20a84190ffa2d6c5db86c716d9261e3fe895123b62a0a42bc73112a2045c42b841916b62f0c06281850e061f5c6144857866e1ff4422cc1b09d11ff626693ed0fe71a9c8df473192a21cc45c59339008e2c1c3128355066e08cc8918f4f26e24adc5b287d5170204ec3668185018a3de412a90bb0b662214089904e8e63254439890bd12a21fcc26989e3209a261a3f9cc1509d21e748ed8f4b0f9a1a1c5db8f4f108a060c30e8a550276154c531834906fe05640ae879726e51cc64a883370e621fcc20a841d13c6134c5db86c717051fce5c9879d114213a2398c337184e2e4c627879d272513f639884fc8e0b1ff427446a997d213a2111c6a910ae2d0c1118951008e2c1c31289e115a21c148888a8e8e0b011c583833722aa2e347a787052275088e4a882231572265452584d3176e2b24888925523b618742ca841524ad088e4a883370b6245549f68223132a2b543f98a990f961f5479786cd0eea44240c2810d09d11fce19b8b690fe61f7489f8aa284470cdc8aa93ed12a2088c4f28c5313a527964f28b091ede30f2111c5b116d21c1c3ce8c3d09ce088c4ed4b699e9649ea5b3c64114c52ae64e98a8321b230f2450c4d313a5215e5a18b7516ee254442b8c1713a5215e4a8833713a6215c20e84d3004613a43ce87cd24f22a6242bc41d09a6008c5db84e910ae2a8c3ce834906fe3d2c3e6937302ba05647a787968d531aa45a18b7512a22d9c4508ab913922da4629cc3d01e20d3479687072412) (ReplayFast.packedGroup 6 0x17e412982a283534c6405d8235014a404468486a701460cdc4029015066624d415784910c2e189c2f9857b0b2606a2313c605078e3d749e68708855f02941d583bd0c0a177c28081cd1c72336a14bc09b014a42ec313813904aa096c0189161110a48ec1578c011eb6030c9ef911a82730c9c09c8bca83e7304419b838d1c66321c4188e5d0af615d42fc92a103e620141778bff0d1d019e68480210d4e028c4fd8a3118a625c2010c06702f2008420e8c3f110e4bd4686824d893a2dc2010c06702ee05e404d80a509c2008460a844523620a5c35584df091a123c1d583bd0d26317c672402189c21aac0338d0909c2028c010824d263208d401280a5202205dc1b683370cfe137c19986c90922456c32b86530dee0e641e388290b051b2626f80c5077a0a8c1298ce50d26410c716424d82ee026c05286270d560db419b84df049a1232313c09b014a12e42228840849b42ec1d583bd054604bc6729161110a093429f87870b6a0f64061412fa0be04ba010c06701462054052809b02f2008460a92f521ea28dc4b485bf093a189c7774021814634244b384df0cfe2054033817702f2026c052836d066e1b2498c9011004a08d405d833300420ef481984910b06195c41486f68043137c33f881508de3ab466d865721961bdc72d829b055e38e424e8dc70242008422c8e191aaa366474a871d1da11b2672d849d02ee05e404d80a509be28dc8ad9043077a0edc3268cdb23d212ac36490f51083307c43146c9a2623922033c0a3071a031403386c901c6036c568817b0276210420e8695158a30f482e8180908338cc6438831172239741e4853717511b261c68c3f1c66321c4188e5d189a21022ebc4df2479019e1c680a3102a38cc72d86710cf239740338b9110822ea41e483911899019e03385830d920eac2ad8ef91dba348c2eb8e1e80cf14d429b806696d70f3c1e485370d912da622187928733446c1cc90b5202928362818f6893ef0cdc4fb493597224c7c49a849093ef4fd44fb84e916d21e724fbd3f509d21e743e68f4f12d327dc36889689063083c64840a38206028a1f7c65905e107e6221865c814702b40514171866e0eac2448b3b106204be67385d880e701cc03b915a8147028c684836d066e1384613812f044a16c45fe936702e22dac328865905de00b412d834701b617cc0bd9201034d04be61384e11a12028c1f7812f0bfe403c114841517fa3e4421e81f922b612442668ee91952422a097cd0909c2028c61383ef025e0e3406d8ad102f6069c2c08a0c87df10f41b683371bfa335c85d838d0d56137c6ae83ef045206dc1dc8847091537f607180db15a205ec0d38c55875a37f48ad4c27814634241b6833709c2309c7698bfd0b0208ac1148031037207a40f38aa71eea3dfc2fe85f705de31747658c5500593dfe5538031071a24d473d4ed391061aaa613c0a3087a34242708c2717fa1604114900f1f220f3c20a81f922b6124425384cd1dd2119c654c13b195107e67c8843d03f201fc2458fa1094e142c0ba863308cd309e769836d066e10dc1c69011022710f4355867f09be357411482210afe06dc125833302261bec8ad9043076a468423446fb887a05d40998469076a122a097c013037208ac9e382208147309c37d812f013305b40518098825f1bec613812f1a120db42708429044b1aac26f923d0cae08940b88b6a844b06e49b3822520bd1bee05686fa903320645e746fb984e04bc7bf817b0276105437d8ce29da7004c0dc8ed29eff05ac0b38ed303723052613c12f1a1213847bf80ad02da0db419b84370bfe2ff479a8fe5184e0eac177c327046e0bbc7f3c6510059208622188209eff02b4684812f066e138421b85ff27ae3cd2778c1f909193b4e11582210af23e825b5c2f105de0a4c0f38c14958f137c1b68337045608a480781bb0ef63b3c0f58197158d039e1b6833726de08ac807901101ce092c0128b6a9bf71064579495d875a0212097cd0906da0cdc097895d0b624d9c76980db15a23dfc7788099813237ea778cd090b624d9c76980db15a220141b6833702f640ac2c081551de208aa7bfc5b1015a2ee69b380db15a205ec7bf9199036e403c8c28bb91f223104248495d9a1204bc769895d015a3f966f885f91c87094c115495d815a3b4c097858127ae2572097cd0906da0cdc2708e431da6038c06d80ad15a23f9409783ad03ce0212097cfe5015a036c0718ad102f630540978f7b0d553f9605680db01c62b440bd8f7f075a4bbc8cc83c91e6241240db9229068e03f45dc4f7f81c630544fe822100623bc612587169da702b41c64e43815a30fc1c680c51c5b2064671495d87920f3c028857f073d05be0b7895c9c1312346fec4df0d5537ee0bc895d182920863288820906320c48344df1866e05b40bd804d20ca405401281b702a9375e2228bcb1f3936de26580e7202242526aec4df0ef63e448ab4d0b9ef238b412b4ac79efe1252500c9d901e22b1a4b9c9731de22802650c501039932266498e35040637f2643d3c91c65320e71a8e69040a37f2033ce631c86342c6fd8c9100ce124a63fc68118be201263ccc79089a113c0bc8d5c98f33b4c0bc84511aa9284e5098ca1190e31e40fe8c83089a322263ccc7f089a31e2650c209040636f46dd844d1b6d284e6eb8df1142607fc6504df19c2a)) (q (ReplayFast.packedGroup 6 0x39e0f381e9066e0d4c01881bb03722a9c7ba82ef01ce0ccc0168293004e0f6406182530b2637c4441810488a7044c27086ab02e3195c0b682f0826701d40bb89fc822702b40898f9109c210dc6848337079e157c10d8fa1189a2ae2089cd09045215e411081b7037206ec270833706da36fc08986ab09be122c246882702d6144c0998d168227342427086ab04420eb4553822906da15e40dd833709be044c0978171167605ec326882722564b72089c221037608a42bc81b71b7e06e401881131b6d07ce602895f022e3f42010c1f31a12008443443ff8b92189a1fec33722a90fc6686810f192507ce08181f31a1200841f88337014a026c0bb8179182a2d941b843f182060ff401081f31a120cdc2978e3d018a038c06d83f107fe105486a8ad1263e257460a817d088a0abc40c814925e91006102871c87fb00840f98d0902060cdc1b883211a020d5c056852f1c7a031406d8401082a2b44658817b037606dc40c8cd7034e3ba4977433d82ee05e48d88c1483e73424010833d08fa07cc68483370042435419e847d07fa4c7c0818d15140213444b084e90f361f6489e8a9e87fb040c1fe80ad0b024ddc721852e87fb040c270843707f907e60fc849087fb30fc6928efb1d5e3bcc4438a011f2a264c1a8867117a90f2e0c08582867b040c0108d09066e435419e8453020a0f2c2fa83fd1c79114e68483370042180a19ecd09066e008486a833d06e205dc1ab81050796114c248433d9a120cdc01090d50a4a45bc2e0868f06e237fc8aa833d1c7a10544b9468f866e0414301c35706e1149619b90d506e20c841ab81050796346c30185250452114c5d045258aca14947938fa08c4f0d5c34f44538776158c30343cb9eba15848234297846e4a1a073c35318b9028e244817a80433424010823306aa039c14b8bc324da039c6848021052e2f0c19b82330b62095c27080a3022e0d5413b85f70be640347e182290e120f2a14bc4e11a12008407380a304660cdc22988a900f640347bc8fb1052e13967678b3a88a71384355802109c2342407380a304ee045c1aa8233066e137c3498c0508a63f4406d8ad1091e12f41788f9c88a71384684802101ce028c35d869309be19fc08b8233066e3dac28c8443091e05ac7b98fb70eee3f142ca8453083a2c049b88b7088a7338c0cbd03f0f39028e08b835504660cdc80e84530aca31fc28d8bc30b62038c06d825709ca0734281819703da028c5538332832f4afc236801f0532405c0cb833289cb08cc7b581e309ca0b4a28dc51b0d5517f6568817a8a37114c80e8355066e146c0f68f7b052a0a4c7308b208a370cdc1aa901d08a6146c2b282330bfa317c22192bf08da05ac24a451b8466340428d45fda03a114c2b28c7f022e0d5411983371ef2095c07180db15a2146c95f846d039a007c24a84bd19d9146e1198f6b03c61464272cf5f1829039e6848021022e0d54119833709c2053c073816d18ba0fbc272851b0a0e1aac32b90911f3d139601080e71a12053c270901d08a617f435385f309ca0b8473d45fd987e138421b80211a12407419b823301ce2f4408b88570bfa430466d45fd987e039c6848021066e045c1198bd110ae138421b872319b5125626f86930929039e68483370042053c08b823306aa039c28d86270bf2257c35d8255110a1bdc73d40e78bfa3424010814f06aa08cc19b84e1203a114c2b286270be617bc2728f79100a095c6268c49257e039c30b8e7a8c4f023c2fecd090042053c08b8233066e1a9c3fc85fd0a36257c35d8fb11af60a622fecd090042053c19b87f90d4e137c08b823306aa3e74270901d07f610dc61f86931f5a0abc265904302ce449437d8cda87df07bc1f7451b84660cdc68544e589ca173435544e586aa08cc19b82cf066617542f7880487f309dc17842978b621aaa0a7c05d217604662ca920e81470a540f78bee8043008420a80a31a120cdc270836d029e040c04286a70852139404383c1077605e40bb829707f2031408c8bce89cb10a42ff83371a3a22045c8931f1e6a0f340b691f90e1102160818437010a0eec0bb809b014a30542228e08810b040c1b683370d5602141f5cb91263e087e0b68864810b137c33f84371bfe0ee481985830b6614e40d4821f07fe038c3738c150e7e02121d2d29f11750abe33f83ea843f10dc54583f104b1053e0818d0900421054051814f0d4e17f44fb414f8146342401084e1086e259c26f814f077605dc04d80a5091a111460a414f89c2087c97a8149029e05d462a8c14843f259c26f867f082a28dc671849d0f3a4ca43e683f107fe038c06d84e50dce30545688ad3075a3162010c103004106a6299931283030eac2ad849080cf129c82540218146342419b836d00421a9c03381a903e616c40c08177014a026c0bc8c15088a43d409c8257039a087c27f85010bbe437a0c0c5b1100a0e3406280db01c62b440bd813b055e17cc2bd8575068e00b422183a507921244246838f0c2e3e2c32884b706664c7c125863903021be43ec8623163d0e965c883ad076a146c0d385bf074a284c31c862515f50abe6ff8b91079d07ce20c86e9156e314c4e241a99a12019c010836d01460cdc0f980a5013605e40bb81a9182a4bd42d8844519c604e43ce878504b506a668480a306da008403381f302ee05e419b82970352) (q (ReplayFast.packedGroup 6 0x28ca4a5c43b189d24d621d917d228d22ee0e080268eaf0c243ab48b7898a119a42dc1b71e923eec42d8b2e9163143c60448998612491a181ca3f0606428243dc50f0d4521d632089a290e3068c093406980d20f42434ce4b199e0f9473348658c4a0c1c71d485782521e5a420c15708c920e611c80269063409452d4829a85629ca08ac357022a4d4200cc67f06ba4ae411983390cc645b407c8019034606c4600481984721dea3f7c32706320af23edc34509a22fdc5ec89f90e9e1f643e6889927b91f4e19f834313591eb64a591cf14f916867a787cb1e5e4d643ed9108861f1684124d16b061e09223c8c5cd17bd089e0f082268f0f1f6479793591096055c978477b86b2401a39fc0f901f6009a39ed25113051c7626f882705b11bee26f87f28def279c84e46ef8dce009a124d1fd01a60922205c41d08163d02374c6a71fc11b2626889d88d3716bc91745918b220f6a0e2c5652541054e317815303891a3e778848a8cd747f448445918b220cca313cb091279180e020907e87ff1a9c1ff457d8b5e15f22a1cc3f1c050ac61588c288a5f0ce48c64353876e21ea172c35317fd086610c82e48a4b0d0c76f451b8042088a265c23317a1125661c887488fb01e488c414f8212053a1fdc5230f590fe62c387ee87d70d0c962439986721e42177c341068a0d0c4cc42dd8dd2255a160cb47082e2cd2110cfdd14b507ce377801083d7134c4dd412f8582165481d411983463d22089c5c7168d0216928890880e70f649f040219a120cdc039835506e23424039808500421a9c16e40859a1201cc270808502da044c28d86ab09be48f432b83f88227138435580211a1201cc042816d06aa0cdc26f923d0cae3dec6fa8e0323860a5427481f316421e143ce408f95a201f42464085811e3424039835504661384042851b180a044c0bf84bd25b63dcc568926d00fa1252089cd090d76008426f8073022e0d5411983371f3a1fe437b848f224a05d484584e4810b34240398337022602143fc41139a1201cc08b80211bea380c274879d0f9a088408984df023203bc35d8fb90dee4b1a08ccd0900e6045c27080211bea380c274879d0f9a0884089843709be40741fd86931e36410c89286fb1d59044e0108e031a1201cc1aa8233066e1384265893106924dcc077901d07f63eb4073811900b9039e7ce82ae810b017408c92da80e70084684833700e604bc081808502a2455407390d506e21f4c18f81b712ae4c7c46e8c190fba46a460e866b07d5039e0108d0900e604bc19b808522aa0544073811311ba255c94187dd08fa3072089c35302da4f3414681eb02f5039e19b8f330bf2044a042cd09066e01cc17790d50042021407342ef804234246fa812f00e60cdc292835302da14bc1cc84e9082a150c2d892f519ae0e3c0bc936123ae0f442bd82ee8a87008468480730d4e255c297852502da0cdc46e89250a862e4424886510cb2432c28380130136316c80a454386a2285484e452f9a120cdc039852502da0d4c010812f0d4e255c38580ad0b02079c0f48bfd045605ec55382ef0062052462e8ecb0a0e00b42598cf50b2603142e088dd246246a2292c0211a1201cc35380e792ae039c20a851311e637d44928ac1107224c2289c70b015a16047c883ce81cf255c0738bd508fb190449843eb8c8224421ccc79d0f9a3d3c49242219e9e2352073c34b01cd07ae03a81f082672edc4ad412f804202149f48c7309ce1e743e69147129d044e80781b7258205e415c828d0265026663a8f00810b34241fe80739a12008419b80730206041448b8085116243540f5408589c21aac039cd090042021426f809907d60d5c33f843d066e04bc47987a11bfe01240bb817900e604e4821915b17b60ccc32683b708d2150c7f4408580420264042839904424fa40894399810a00841cc8917020a040c4584453973638fa1ccc0851a120a5e19b8602810b00846fa80850227245c63984e70f361f644aa8f9312ad0216684836d0132008419b84df02260a5c229809b02ee029404283bd206612340b88583097a20a46eb40858042026468484e106da137c089829708a605dc04283370f4211f41e3849107321514767447d8042026468484e102260a5c1b684df08a6026c3d08bdb014a05dc042810302e211f460a90f509cb253c49888b5124911f601080991a120a5c08987a10cfe138470184cb1cb631c44aa82cd0d26121472f858910e1114e6ff90330b0620a429a85391ffe18e214bc8f5119e08962698bb68443137c7f0869a83d7026498f41bb80960e7a0dccd5f040a34fa097c4df2066160c29c81a90a660e5429a825708d2335c11a906482270cdc26f8ad5247a195c2b292a103ea06e42ec88bb00263282073c34f122102660818d09066e026486a8021015a1cf41908357020a039c48b8d0111623e4408981b71e7a501487a92af25de3052089c02102264bd466b838f02ea0f3442384908227245c0828c731c2e25642e38f0c81cf380c48b8957116e255204cc10301ce044c04c80e7022634241a984e10449044e05680e71a12138408986ab06da3e4419b84df24661dec56381eb0afe086c0dc84e48227039c68484e1044208a40dd85790d560db419b8ecf167604bc82f8dfd1771039e08180ad1a120cdc08984e108a607a407381b90bae1aaa0dcc2970bb1) (ReplayFast.packedGroup 6 0x7561a08fd903aa230c993823720564fd211bc6e5135d07563a787550f6e48e206ec54910e203cc4dd88a508960d0487a88110fb6273c37289ad05fe0d9478f8595018a07544c083390a36037434d825b046e14bc5e541d5a64e1d3c7a5818300720d0417f917b0c3e0d94293874d0e721cb411787df0b320324144814503aa1bac132800b0f4e190c16d48a58682229467085a513a122964e387db248e273c17f8f088b4b451c3e887810c463a8c5db85a5229d15264528548915710bc36348a590e222ac48d834d114a10f426481512716119a452c34d09a6290c0c68f171fbe1d3ca0c8f4b114a215a521cf2f14671d347ef491d893a2dca48dc8ab1e7a24662698911976e2d02455c87113a6244421e88ab02a2422c30e9274922324444554915893a2612488cfdf0e9e1f3476b48ab9ce2213e4de81eb176d17f605485fc8a93088c43889d3069a2d0c56084d306d23f6c969874d0e9e105409d8f2f1e963c5c0c28157018a05ec0538c130a91129696983690276213c3a644a3894605ea20bc7cb0faa3cbc366933f031507ce0f58a3c81e721c425281f316860d34269841725a60da43a6874f1e5e3d2c0c68f17030a03cc07a81290072244422581450dd622ac35a4911893a2db220bc635168509361a684d327464824273806501e61e743e6891083e721c42528d09122a07cc31a834d09a609347388ad316bd07ce1a684d3283e4b4c1b484170e9a1d3c7978f4b031a3c5c0c280f301ea04a401c874f283205140f986eb0d6a225c21e88ac922b2d1c2698915093a50ac5a08e7116692456438834d09a604249d1920909ce0194079879d0f9a2234488cf41111523fe054812683e722940f94635869a18d2252c9d310e226ec4eb834111fe129444789c4894b0d04670843d094a4b4a47fc8ff0682497476a861d19ae274247fc341138a0da420b93fa915b1324611482b89a6144c415487184d22a5a42ec1571159215605391848a270d0c269879b0f3a3cbc7a592d31e2e0634519818484d309a40c882690a26146c9fb879d106b0cd4941451384d2264c2698335106a215428988ff10ba126c1118f3d148e1aa620c86a890bb23fc0a884d309ce1e6c3ce8f2f1e961f3460c87a90d0e0a34523861d263a292a289c99310aa134c19a925110ba126c11185131e7a2452289c151066a476c88884150c3a4ffc98884690a2630d242ec4d309ce47743ce8f4b0f9a30640c28689050a0a34120891106921ca242ac4d3176e2afa41ac2691326134c19a885508962174527883511fe1074274879b0f3a3cbc7a58c19051a290c1a4837f10ae063242ed25110ba21c4470c49b044521c64388f3d157921c651e891690bb139c8ee879d0f46247242ac855149e292447f841d1d4521565db8acd147a2462427cf2f09460df2134c99309a609a41a187db13f22edc7978f17031a055c31d849b109e2f6c684484f959e215456488570dca3d2c4708aa084d321744c984d304d2126c65e8aaf02a243d479e8aa924a20de45228f2f0a3640ac21a80a9109e05b41be484f953a4c7c1a4818b031a055c077895d10e109a6427885d1326134c273879b0f3a3cbc7a587cd030a060c34391470c3a2ab4134891b06724ffc54e83492746215c904491b955a1a1c30e86890b2a04ec0628a4524a22aa445ec42f22e509a6134833927fe246a42ec99309a62f3c42e8ab3068627e45db8f2f1e2e063442b8f4b0e061d3c3ce87d7117a481242bc06510ae060a5e7cd091326134c5e7849d17b20d0c94a818b02ae2afc5edc15106f92f6665e8aaf1ce250ac5544bcf89a6139c3ce87cd0c7643bc8a386890d0e2aa45568a378b2a187451b491b8a364094010891b0fd22a72525c4d312364774525902514852ee62698f2f17f63c5c0c68f1f186e05645dc4ad98df219c456c4bc980e600b2557c49b155d2f0e0708126977300e407b4913871e4a4c9468fa484d3244c8e78a4483b3076413442998c320a62528c0cf019a29425d0cb47147a29aa3c2c41d095e13a42ca879d0f0a4bb25cfc1bf276522560c28689018a22525cdc64512711cc6267849b23ba1cc2562c49b1589199679886649717378c6d0422184422c3a5bac7cd1e9606140c18689018a04ec2ca8c0e96cb10a43634b2185fe19ea398c7310c8a299a584c42b0d8d2b565b893fd15012b4e5cf925f07ce3f6a11ac2350f9d23163aa849b118919ee322867a958f0d047ec4ac58c7e2f8a560c36925021d3a3efd12706ca1f7c78f439d89920e72181c34306052ae600b801302e5083e19d8332841b083c1068209041632b2106cca7041a3af2107cddf1bda083c63e4a9f9a5e3b3206ec0dd244507c60f882ea951716345e44a7d81f2479a2dcc3170b710a4e149814922d1218614693c50b062ea42ad88608ee70a3486682bb027618743b94a378856495a055c0ab0856049a519c129028203da50ac4d716e92586182896094270a0c11a89a294030c7c0c7c3270522063a297c82725dd046608c81470a5d1e1e60587868a1b0784152850d099527f64bb82fd136527de69791bc8a1b03ec07c850d004d04661198118838b0d6c77b910f038a1a8a4d1c147029a009a08ccb8b0231266628c91b69173209c45c4973828e009a4b4c2ff1005259e21d84990f0525861848a0a83e707cc0a2495b833e06843a149598c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13847df8bbd0c8a01ec03e8491255e17dc33685cd1eba09c40fc84b7247519b613e8327102a49dc30245f7a7ea10542fb84e904fa49f43ce464582a24fd44d18f731f6e08e491d82b704fa17dc2f98f5d0bde319c2078ead0e62106451142b788da271c0fb41b189c23efc0a98d0906aa051c0a593f502f606c421e928f0c5e18b4169864523be09fc59782b712c519160b580ff0c8a08e413e4645887a05ac23681f712c6157c253866d0d3613a20d8c17b02ae052c9fa8153036223b43ef88f506923f4c0c541b189c23efc0a98d0906aa4d440a3817b02d60cc40d891df04fe0c9c2fb9129071906c62708fbf02a634241aa9351028e05ec0b58c0501fe40dc11c82910ada17dc2f982d307a230d49e54147828e0dc40bd414782961914111813b02a2051c9f381b100f6060c37c8f2f0fb228c442588108c8b23b447e92cd23c506c624d9328828f05340a8814704464fd44d187bd047203bc4b58b8513b64d240d88f2c86e32ae481b831f051e2a0a198c9ed03ee0c9c2e6856c82a713847df8d0902a60d64270814b065f1aac1b841539a1213847df935102a604ec1dc8331065e31443bd4153851a3c741ac9183219a05ec93f9037186a2a9c0b68c05059e19143168a9102a519169c78f97079a17fc1e443b9851a3c7440c89a28297292c684814b02a21efc0ba814d028e1fe42708fbf06ba0dc452784df0ba6251c2368dff21e219149aa83b9076a0eb44198c030a66226c3de8693017e150c5de8c670821251e68487f91496052c0a8814d02ea0d742708fbf06e2293c2e984df0f7e251c4bc8490949f1efc1118a4f1bfe43c424d93bc949f11b44a38ba9246e261624d8412928f491444047bf8f7e3a8c514414b82f6342452587f909c23efc1ae8947149e052c54185d302d626140fb93171bfd2a0e55c8173206e4e3403f9076949f1fe45258d09128e13847df835d149e37fc440846d2489251e2708fbf0f7e3a8c5148947044610f4541898586ba26141b84a838c5e4c5c791843719b5251e24d894690c31a9c9a847f989c20a3478e8fbf0cfe20644d187f924fe43348c18d0910c218b407f851906ba19fc5538a8304fd218643086e5051a3c7433f88191346433461a9183271e3e5c1e64947899e139c3cd879d1e5e1f344a34a4fa62e160c5d4850b0cfa498225ac4b5126527b681b8a4f0579251e4a3902514323d044f6481982fe20624b5c4e70f361f645188c0d13ce25aa527d38f002607da2b6d24f050213fc9c78c050ad907be1ac828d21f63c7475481ef2306433493f860f00622a9c5f84a4b89c21fe2110c34904411fe61c081988e6323a492882da84b702940bd41b18c7e1cc449c418f8cfe0d7495c833901c2063c96d87f8831f0ce411980e101b206c412d8fb1031e009a122c641048a40d479686f910ad0e6e2e784c909be351c3268653034a4624413862f07363e32524c8e7239e263223ccf410fae11e45884a478a4a0da2522c1e50059290e03483d10b0614d4299925681b308e407c83d701b2030a0c7c0fb031d26162e988fb0a562612519c46d2656271e2b4849091f70d74349864d11f5174e2e986531675261628c8b3a92f31a4c4198644928f25e47a089648ef70a343bd8031057524767da909287e30fc472d474b89521d2a47dc823249d20e613f827b0ab2208a40ac32706321f169e292628f7f3fcc40a88fa856f129c15b47bd90724afa3d6c327173e208a39ec3350be6450c13f83270476157c9e2802c8e7339cc5f68e908af315e42bf802c82a74d6c0a98bf28cfb0c9c148851904f919169e2935483f307e42464643866a4d420d8c233067206c2271c2390f9d099e2b8849b099e1914180867d0f7a1efc3e2872d0e721f343ba82672592138a276c9dd1e822612112c9b51e8225f206ecb3110ad021606e80850322088a042c0dd044a06444388643004213b404246438322008439e422581ba06443d688710c8603740108381044a251426992bb0e0e3d2c8e78c5314fd089679e8224914f2edc5464225914e089448e8c53129d229e9b48225129d1eb606e81910c8621c445380210f5a251248dc85703151eb626992bb00461c1c7a587ac914f190c4388f3d044a2dc4011894e8c87190c06e4811935e301c4e846438322190a2a4c54913b1190e4e286430702204424e8f3d13a1229688891dd0c462f4a408c6c909ce1e745db87cd13a21a1c21e8151114d1f7e46f8df5176d190e32189c48f3f41344c6469b98461e72321c64300423cf46318915209a275a205c40b2222188c4ee46438042275c46e840b130518d646f93e9176d15262e389d686f30ce4941931a81bb037443883790a9218d44e9454981ba2d0a1bcc0dd0a922d6a0ead2511319037606e81d510e20de431ac34d0b4b134c5694599893a2a021bcc0dd03aa15241bc452f9f221a3a1bcc379089621c41a684d314663cbc0c68f17112e215c7a68fde86f321c45bc863485b72edc4a341d58a92075406e8b3510e213b4132834d09a60de4797818b02ae2f6a144d25114d509960109251120908de26992092746139c7c0885683ab152443880dd09a6074c5c0834d09a648249d184e70f3a3d2c2d2802910ad074e5db8b3681e72edc49f40dd90e203cc4dd80dd0e7a1f6c0ea89d9068208dc99382ff20561d4c8bd879f12e21c9433981ab03a5) (ReplayFast.packedGroup 6 0x15b43cd87d9028e006c2058a6b06ba1e743e683350d0e3064344861d052216549889189037e00b40f2867c8b9b19fc0a8843d09be13b47cc85998b2a01743c9456d8f3a3d2c3cd8f2f028e134c2708513066a190c2b681150d5515b63ce8f4b0a2616ec3cd87d91e5e051c00d840b09da088c81289030f522972289c9050f5229a2276c151066a174c25284ed26220af49ef81bf0522146463244ed86ba18bc3168519005a09f48a1859303c63eda252c7ad0c5a1fba205c4e10d56190c2fb41f392fe23640f989c086e3253416e870486633d045ab42d18936298a120ca7514de0d4456241d39372064446d419f868647f456c8c2482a71fa41a18bb9033e0b42099c3590815006e00d8983053609840a9801b03a6166409941d389a609040c881d284832edc48541d3976e29b20d8c83114dd068620b868882670d0c26984e723a64e8c3ce8f4b0052144c42b401b8036068409981d303621f6c4ef41b1a36a1e740d841d383a6064400d884e8267074c00d81330322213a0e9c1d30036054c270819908f218d20e9c1530342006c46e8191109e04cc36484e71efa0cc2099c9d1228e2edc3eb84cf11421b3c3729327135d006e12081a1053604cc0c884d309ce1e747a5863b030a03148fe84e100361abc739401b89a6139c3ce87cd0d1216542e7823703a62edc1a4842f23122c4c8c08605081a14dc00d41338342134c273879d1e961f3431d86870c3a060c09d82410f36054c269837106aa11e43f789e7026509060d0815309a6139c3ce8f4b0f9a1a2431d81830276061412086870c3a3d043cd84a503222d1a252c941066a154c60c8cdd126d06860d08ce0848b137c16c8f450b9e13b20f7c3430949037681a8f2d01ba30720d0c1a102a612740f78d0912320d0c26980a9104a105c67f41ef853606441aa814718da1ffc122902f18e106860a981ef093a494414d84d30ada0d0c8938f2f031606340778663045a1d0c0d0929910ad15b623c85cf166e24fc5a5842f0dca137c7a282d90c9a194c0d284eda42e18142bd88fa88f30cd44304265868607de642912683df054c0f784e10d56190c2698bb71682206c3ed8b8883df07bc47081911696134c40d8bb709362e0a0f7c6e503de064426981f708f22edc59441f78692134c488849d15a907be2698c71028e02b41a484171e8247da0a9c153021207da0a9c5990212054c26991cf0fd23d2c3ce81ef04ca13ae9fb822284cb476c132841d2222188c5b842658df624420f7c10911c204240f781530fd2473c37c891906aa102c3ec90ff163d054e08481f702a624520fbc26509a647740fb440b83c24f3216dc9a3057107de13284d309ce1e743e6814703ee229c42891e30b9907de14d81f704ca134c273879b1e5e1e743e68147066a0b6c1a4823789a6139c3ce8bb7005208da16dc4d3022a1732132c983081607de0fb84d309ce1e743d287cd0d9e4ed427641f79306054e8e787030fae3b5a0a3c2db02a20cbc0fb815304460994947861d028e13ac2b684d30d0e1f2c3ea87d90eea13a420a92510d8e24bc2a1913d0df60b72132c26525ea24ea2b6d2511e7a236a0a9c49b02a513ae0fb890885b707dc639815283ef07dc0f7815109d507de0f7815302a24a3c30e849b04461a1c73887d5252229da0f7c15303de34240a3859909a628f424d8223093a2dc48e786fb0df21e1c5b94147866a15b40a341ef82a60cbc0a38087160e245419a835522224b4430e80ef02ee05e40f787ef265d054e0fb81530e560b6a25ac79d0f9a191216dc8d124a2236c142879d1bea139a142c7cd232a2dd20a9c1f7065e0dc419a873109a6139c3ce87a509a63d2c0c280c50f9a30640c18689050a0a3409d859502a61cf4928824105b61d242068349082a12d239ed14712151cc60fb87de86e303cc26988d883ef0dc40fb872b89a6139c336c79d0f9a0544322d195251d07de1b8815103ee13ae395928e83ef051c1b88151065e191419a9345051a25f48f1898d03ee1e745fa84eb0446107437d898a83ef3d2c3e681850d0e19b40fb46458c8a134c8ee84d309ce1e743e68f4b0f521a1c534866d8c3a2dd2322c97f03d647722fbca5b22ee29d21b8c37109a6139c3ce87cd065e051c27685f7066a4d4c1a4920901de0b141aa8327265d17de1aa833509a6139c3ce87cd0f3647742fb42bb857600c41dc45f789a617341468c85268a229c33f83b88b9b451c53044eda3ba451c5364371828e0cbc1b8833509da15b6146935289db13b4205d1dd0816229426687f289db25944be83011c690dc64de90ff12fd0cc68a384ec865f0d84684427191d2494447841f7819e03344c041b18d92139a0a5c349274d028623680a103ed051e2708fbf029634241aa8147065d054e61a8975057d051e684835502a613847df814b26a2051c0d8813b02a205d419885cd1bfe34742f9866d04fe4abc61d82708663052c32f8223066211b44c243319bfe34742f98c510cd909c61aa89a31ee608e415888810be64cda0d8cfbf26a20d540bd837102d643d40d8928f0c5e18b416982710f7a09fc39e846d1aed09c61aa8c0501fe40dc0e5823910664cd444041b1866237fc2f9856d25b209fa0a3cd0909c23efc9a8835502a6052c0a390f5036205440a6817504e21ef44ae85cd88da12449578f430a064992138c17502a2)) (q (ReplayFast.packedGroup 6 0xd3423780d111c22fd49d1879d02c21f348a38932822b126c11b40d189364da204ecc2d09d1006e00d811f029602741528133022a03440c4925111562724120896e8313006c08f814b013a0a94099811501a249440d882850f3a06220d8c9cd12de0c24406414b8266045400d811f01a205440a581b1135e0cfc99382ff184a1d3c3aa8f1f0f9a1dd406293f7139210bc48941b1836226c4433822483634c9c3aa877503134fdc4e9414b803610f4099811501a2052c0c4833f264e0bfc612874f184613244e2418982a249443ed89ad073626da0a5c11506c2034427086b325aa26ba099c0d11305047e197811581a204540c889ba822b0454068801b0446047c928813316ca051e267849b27ee47743ce87a311c904ce267889f03a5047e08a8223028e034400d897f11a2126c9fb833506aa1e747a587cd18321ea43438689051a0a444c0861d0b2a25f498891e3037e292433e91891489045608a81470266006c21e80d102a2047c0a584c90736422c30e8c2322221f7446b913d11cd052e08a80d1029611e44dd414b823e051c09980d1029613440ea89ce829749440e989ad139e473c598913e823f04540a38133003610f4068897f11a225f423c898d09a244fc5f587dd115a260208ac01b028e034427081f30c860cc435540d181a2045414d801b089612941a1885d01b90276099809c81bb029c8fc40d1803604540c880d10362027426980dd24a2047c274841509d9047e336801a81bb006c0688115032206c404e815114de12d49fb40d18362045414d819109a6006c0a880dd05ba49440a582dd09a6112c3cd879d1e5e3d2c3e6818503061a1c34480d10192090c30e840b08d20d2461a8b150936372206ec11503120a6c0c884d300360544225843d14d649441bf811f09d2139c20a82210d0e1a2430e859508ce422c25388890cd2037459f82d90ca60912110c7cb0faa3cbc36684ea823f112c3cd879d023e08820d8c01b022a064405382a50362062426982eb24a20fbc0a5c4e9082a1b1c587814b16710fbe928819102a2112c14d879b0f3a3cbc7a587cd030a060c3438689018a0344064861d0b2a102c1a488bd161d0bae00d81150322029c15281b10312134c0a8843d02f6055c928822109ce0bac1bfc35106922c6c1cd8b0e85d7105c34386770ce6160471b42218f361e7479787cd1846062c26482208363134c0a88a5b05ba0d240bd815703160dfc38387b70361090646288c28313090414d801b0686062422592951e2e10641a184d3094627e2120c01b022a0644269824109d2105436382c08483006c08a819103120fbc175835904821e743e686871e8218747ee8b751679090627086b302a227bc1208a7314de15c4991849b1e090bae1f7801b022a064426982dd05d613a420a925109db1b1c9fb8b38881706340c580650252051437586b510f2058444943ef83120a6c00d8115013a0fbc20544a588320d0c2699127094630ca20cc1510e061f5c32243ef86864a5478b84d30686112c9da81238e9a1d3c08fcf4b0945027687a8151051a0d6478e816d171a0fbc947817b0ca218bc091809d023e208c016802705021634061440b803604540c8843d02a2112c20584190f961f54366829b0322134c79784a509d7128c0c544a586922c42251cf2f031a256c42b44198d0e3f747a0861d21162cf2205c4d3105206c20c4c01b022a06440a880a703120a942058343252a128a152c28d03c20a9478e881f004e03e411c8bd08817134c16e82eb09d210540bd815708161f2c797818b06924fdc58a440b9fba3d041b98b3c85d71e6c3ce8f2f0f9a3d0458c902516a50b7652d814b14dd062608a80a700360544099817b02ae232408a81910036062427086b3087a134c0a884e905ba422c16042dd8c3a18bc31686870f963cbc0c5935906922c6c26f899883cb20fc59a41b1a5ea29a20c4c4d30f361e7479787cd1e2e062c1a48b191e82296a08ac4e11f960454111818927ed04562708199066a006c0c48147022a134c0a884e9082a06c43e586870d1218742ca9311057a06fc14882d3242906c608a8479028e006c0a881e525ea0b720c4c1b1028e134c3cd879d1e5e3d2c3e682eb044640940c4840b09364e72205c147022a006c0a8833508f20794343861d27fe473c49c42eb836213840cc801b087a1e743e68f4b0f36051c08a815108f207947ee86870c3a422c8e7894c83cb0d5419a87d91e5e279c42581e5094906c60d884eb09a606c42748115028e006c0a8813305d60e6c23c862685d70bac52f8641251640d2175c90f08324bd453f41b1828e0454269879b1e5e1f64205822303620626146835903c20a9478e82eb103e009c0ab8239152a06220d8d025036211e49fc8a6688171e747a58115028e0a6c00d81510266102c1cd84790a25102e2258a5f0f3a3d2c3cd87d91e5e134c1a4913d03160634424806502b21e5a08ac115028e006c270840b0d561acc19884ea8297126c0a5440b89c215b2198c4ed0b9a16ea08ac4e11f961e743e6879b1e5e051c26984e10816174c4288331022a0662198c4e10d56190c19845d388161e6c797879d028e134c00d81510ba60d24945818a8ba71f347a591cf1e8224da2b6c6430331102e3cd8f2f028e134c20588510ada04545d08904822b0cd408a456d89c21aac3218a748817) (ReplayFast.packedGroup 6 0x1e747ac8af0848f10d407c411f969e1bdc575849d048d03e61ac82330152079407c811e83d70d0c0cf882506121f6c50740d98322003404280d9050a266c1558019031e07ac4e0942b13710aae0068085050a03644cd833909c21abc4e182ab135644f416ccb930fb90aae6178398850b03640068085133e0ce411b89af270a4c9a11bc33904660e6401887ed118d03663fd89ba815702a407080d9061a0a1405541ed954a174434f41bf8466198c2e7835d05d6160490b857d079e16a438e891c823f049c13d81ed034503ee2928b0a81f303ec07c80a9034e079439f839723c211a41e8816d23d2211c6334115851a49fa042c191046e06fc4388085069a0452042c08515d2047c0df8871046e0d34054882505fe02142698afd15ba2edc4418afa846f06440df89bb10e20b64042899e837f064411b811f055606fc054819f168221f416e824189a60b0412042ab89a602a40c8843505560d34168cf4f055b1f2c3ea8f2f0d9a06344398184855702a40cf8aaa846f06444c98b25137508d60898aaa823f064411a82ab032e0ab426980a9104a08dc24e8677023d0aae11a819701520b441558b49111a010a156c2ab010a2ba2155c197158a2d2211ac191046a21c415582ad010a0b6624d84cf158d0ab63ed89a8846b08d44dd42ab90e2270c4cd834f158a021214cc693091d0a4e577932715c509c6268889c848f134416c423585de2c2a112c0a7201d07ce0b581d583aa0e720d8c5031171065e1a182928313134c50a4085853602120a9c1370531027606d823480370ec478c400d80360034187809d1306134c35489011e9e1f54366866a813b003404e8a76824b0e3c0c1818502760314123904f0a7607ca04ec12503620e3c269809d09921e747a587cd0555049618781b1099200344688e71071e1b1c11184150852133c274898b0f0a1a6a021c7010b410036112815309a6006c00691cf23b63e9c6fd400d801a06c40a984d3061e0894092801b0312088c21e804306ae1a9c37d86e909be2e1c29783ff0e1615ec4358bab04e1010e269837124a2248c3f88042831321f40c441258a86476c2748125032d08960d88b650449091e82792e1087e18ca112c30f02a606c4269801b044a091c4948e7110fa088a112c1b1061e054c269822528390a16054838f050a0f2415683d0861b10ac1c78a42855722546114247a3b6089620a86c70a85054e0d8800d0036054c1238357044a1c2c2c080ad045630c41e6908d087a1bec3748d5c844b089415581ad12e10aae00681b102a60c3c123801b10d61a9c5b280e9273e32ea123c30f02a6006c1238581015a08ac61883d1082a1b248ed88dc848f0c3c11281b10c4a3d3c3e587d10faa1f6439b86cd239e233c4738307035a0aac153813b06220c34123916511b64bd4111415393ae06c41878331099e088c8268e7102a50cc651e8153185a50720d8c1b106622a020d8c33126e206c2198c33100360d548d68afa86ff3d3c57d435586620c3c4a74331a1fe0cc219ac54913250cc600d830f065f4dc4492430f83220032175c07b01410b664f390d68193277406489a685132dcc3158b02819313c424b400d85120034064429386a20d3455a4289801a07ac00d8ae926e22d04616824189d23d643ce41ef8d8e2d020a9d25111b5003600680ef0fce054a0f2c1650525054e00d899f163a006c333899e801b13840cc800d048203261448b348087010c2d0400d83ca0904006815301920d0c2d240c994ee07bc1a184d30bc2042400d8fdf283e4b4c3a6874f15e6225c09f8f2f24563c5c0c680c900161de421141ef8bba21c20a9c00d02a6264c610898282a709044e2400d848207940a9800d0b9e09fc1ae91e7015210d409393f101d6014425691e10b02220c050400d83ca10d40548127018a090400d81ef001a067e1a182d0801b006c0f784d304c2178408481850df23d2c3ce84e909ce0034529819f160500361a18af9158a00320f7c1851e961d3c4cf92f313b107960f78b4704820b640f781e485bb09145a141e594d6134c0f242d983de26ea122c0a908560e3c1e4867f087a137c97a8285075a05240eac17f03a907be0f7824485a30c14412428581520e3c21592f5079209a61d681a6848b0914120cb0902a709045a0824100364dc4574400d9e5e054c1a184d31e2e00340c6424184824ed43a7941f1e9610540c280c511fd003603284230ef21b84379800c848b275c4e2830f13050906112937113a1089600d899e844305540be909e83e74bb47cc41d58992130c1eb839c83a7361472d84731c9906fe51f8f4b0f3a127425087828363006c5294189803624920a5d12f057d051e55c93f11f5203aa099c8230b2503ce180933a80370a6c00d80f3010a09a49fb87a50d9e3f7c4dd81910536006c079808527ee1e747a582690f361f649a38a4902660e040a34133930603ce14d801b010a126c14d801b010a133c273879d1e9609a41a693a30f3603cc225834d0536128a08fc2210d0d03ce14d801b010a126c14d801b04d203cc04284cf17ea1e943678fdf03222442079c29b00360214267846f01e6276c4c191dd176e237a079c29b00360214267846f04d20d3408f828d02664ac44708bf527461e743d281571e961b3c0c18fdf027603cc19a83a4826711bc1688bf526d21e748da890a823f))) (q (q (ReplayFast.packedGroup 6 0x62c07781570cc6443c18c832d24fe2f9a0fbc30906b213a4152828d094a07dc25a44e98c52195427481e11456449a333c0e110b50a2e361828a8cab0c1427e46538c8a09c4182835489d30c142744645808e0aaa321c3010aa50bbe35985af05dd108e211859d093512be26784b5095e25a425646418612132231dc19104e118d628990250aa518ce07085b1085e1032317d0a70c573ddc24f400d801a4a22314c00d12c1189e00693248c4300344fe45f7801a34ba2e9c00d0f71032e00680ca85c7003417145d1801a27a22e6c00d1665171600687508b5f003457045a5801a49222d0c00d253915f60068a4c8aef00344cb4421801a10822b6c00d1291127e006849e884b00342124553801a2c5a2a4c00d16c5150e0068b268a5f00345a64527801a2b2a28dc00d151d145e00689e08a2700345a8450d801a272a282c00d136513f600689a489e300344df44ed801a2c12275c00d15d913a60068b0c89cf003453244e1801a2622269c00d14f513460068a70899f003451c44cb801a282a264c00d13e512d60068976895f003450b44ad801a2882252c00d1481128e0068a3489430034513441f801a107a24ec00d1165126e0068aba8847003456b4419801a2ac208ec35109b2196c3ee8707183a062c31e88408233047408c919f1ed5102e2058419084608046ca84731d3d125e10582051b7911e67158def03fa3b02234c71f08e6082c5eb44239c1611cc6bc44199d620804707440b9bb635cc6ec407180e2490a0d4c4f507a104761ac81e1023a4dfc20c840b062e0bb4754921d03521d740b687aa883b16fc5f44419a6fe047420c82d3052a160469944198b5e2bd208dc0b702364c6208ec4cb12be0474265440b8466228c7aa43ff8d4a3f820cfc657033d0ff6329930887df0b4c411828087d71a04341802c8523033406789f083b314e441e413f836e0ce47a48a13219904f619c936f106e4be42bb82910a0d03d60068a2c81ab0d5c13840b3a40a3c7c8bd83650e9a1d3c31086290b2e1674396895b1e96060c09e813f053a1d0c05980d50dbe1ad435b87a701ea17140ec43b9801a2a121d7c00d16f50e961aa9371073b00345b7439b801a2d721b9c00d15850dc6006924916150d5e3fd83568247491c091435783260d560068afe82470d0c902812307d50cc632591aa86230eec10f430f8d2601cc413430d8c4a188c4d04207840e3a0a181ce3b0ce23a3204cc303013231d476086711e250c0e30e875918ea3c0c33b8ec285df00342df8a9e85bb322c719811119810b660878d0685a3003471a8e371c5e3514853844f1f0d0b06006896115da0c1c510429989be0a62156c6230c4a2822155c00d12a50a4e1498e370cee39a2149c6750ce638d2142c00d13ed09c60068b4484cf135c49a424d801a2752123c5cf06ba07845ee938104fa195411c87fd104509060068b170a2e26fa0f7c0ad23c1011e0068046837f003459140c98c7e2e6a042c00d1039008e26b8c4480432df4006c00d09360322006c0851a1200840068023019103461d7849081930034042851a804302140648993001a146c010834f1589008601080c9801a146c06481bf001a034428d40c78f9a3d2c0c286870d1200a406341bf801a146c06481ef037d08de0b491cc83df003428d834d1589031e063852709f9008601089d883d71f341b941bf8042255a0cfccb7091d047e19c881907720a348668f1d1175008604280211a11044e3598fe080430214089802082334dfc0f0875c8227003428d849b001a146c011c4cf066e306c2734021801a008c04280210446032643e88708047003408c80850042088c26780c9083a12bc27485950f3a3d2c3e6818503061a1c062813b0c3a21f4011899f0aa648d4011897104ce26ba064c0850042088c26781190d52044c08f8695139a13a43ce8f4b0f9a06140c186890d0e031409d85950c3a032441a89a681930a6c54d80c8823f1b4461e84150a863f4c3638b708233021401082230226046446e80850fee126c1264119810a2552089c3fd001903e620387ce81ef0c5c9f940039116061400180f681b32bcc1818b588157044c5a4408583220364269800d010a047c08c80f901560ce40c782c1108902ae07c80ab023203642698bb7033e10ac0f7419f89a60b04274879d0f4a1f343678f4f0d120a4c2ce8ae681f306fc055c119010a003408f80d909c208dc07c86b3033e10ac05585bf194a3a3a0cfc4d305820904573942915dd03e6006808501b208dc2698435115e03e46528b4b178d046608f80d909a6003404280a90686209417f830903d6091c0cf818f02322844a158a18833f02a406c80850686209417f819f09a60984084885f15c620aca158adf16122b6a123c1eb037f02a40068085023e173c21a81bf11f107ae05480d9001a02141a188250612134c5498762823f047c12381eb16920364123811f03d62c441a4800d015219047968bd501de10545e182c083d70364006808501520d0c0cf882505fe0c240f581191432141450d4247823e0034042824704e20ce416c8b9684e3047c123843501b202a457484d304e20d44168427196363d3c1a482ac848f036400680a90686067c41282ff061207ac81587db143507ae3ed8ae4823f03640068085046602a41ac850d046e07ac08f8247061a0b0426984e904e2) (ReplayFast.packedGroup 6 0xa3c15891b0820f100c1f980310986110c62f8c31056205ea080cf97083a1b9a05ec03100ae30e422f8213223604042a2849501260cdc0838f910ad6040c5df80bd05ca06dc62f85bf10410b9601880571872446c1f984851f220ecc24a8c3105ca443c1ad84670ad60c1c303841d0d5d119e2338193075d119e334841d0d5a13da22fc56b21250406018854500ae125461c821322360cdc08383b30ad6424c7c8856b01060404118c74b2302103c24783d51fcd041e7c883b30ad6020c26384032126319c32b865105c200b408381050b1e182411886ae820f01cc08343379f2215ac0418fcc85b3120424387928427084c22d82d90062015c08c833702920df661c8083004e1cfc05f82ab083a130a19bc0830062015c61c82d90426118424a81070ad6020c7cb80bf05bf121404c4213876e05ec0188057187215ac16c808304261484233421380ae15ac04182131f221cfc0b38f9685b3015c08c856b0106131422f82ab05b21cfc7cb816706f90b662b5845f023213141558f9104270df40b69092823300c402b83b30a8a0edc08482d9071a084c1cf8119066d0abe12882de823330e42b580830a4212940bd845f034e02fc7cb9027055e107408c8198894b05d423384c501da0662233c467223a1292290c43d21250cde109854500ae0e7c0188c390ad60edc1d982d9071a04240418c31008e107419b84a59f6e116219bcc472125084e018854500ae30e41db83b305b20e340848083042630c4023901b083a0cdc7db84c2866f00c402b83b30a8a15ac1db82d9042630c4023901b083a0e3425c83370dce424a19bc057187215ac1db83b305b20e340418027017a084c6188109066e0ac41398102866f0e340bd84812125084e018805718720e3c2b583b70766024c16c82dd071a04240db8521004a02f405f8155066e12c43a585b118be094422186190666045c9df82730ca63e4410782130d590cde1d9838d021215ac04184a5066e121c0bd43378f26130c3bb84c7066e0662290c3b707660e34084808301fd12961d9909307190b66084805701060b6405b86bb004d128e72f85e70bd239fa20ec56b010620ba1f7c605075e3e5c26d86e685b3015c1db83b3053a0fc424a82d90cf2325216cc057076e0ecc14e83f1092a3f2402b83b707660a741f88495021e19e4687429d9c660b64645410b82160a746378cb287a706048ea406980d20f421d2c7ef18010dbe1f392e886db4234849827a819303244a843498bf210b2183c5ad034a0fac7b142fb8b024a92153cb6903490a76087810d18d10a5e1f28cd107c6334a143c0bf153108c61b6836f066508b61b4874d12b61fec3a78f4b1e5e129497e420f895250320f4c4db0a41057e528921282b7410443140b182a6083a011c81b0023135c1a192fd111e0da4969925f24ba1d343a785971e5e256c7a5818b030a057c0ad80b10072004444586c10d7a008c11883d30e521ccc305829d0d7d05c61cf852b02e1079e1ca841c830f0d748ce41718f220fba076c11901da1a2c14b86a706aa0c1c1d781fb0ae238dc9b28864824b0cdc39190c10a661ac2076c0ed023304641b980210d160644155824d22761c1c7ac8354823300848b3824c81db03b407a82970d4e0ebc0c882ab0232448c1cd41198d160e9419b8f6b049a0a5c08c8191024a088c5c98707204a06fa092c29709be3b3c821817525e903b61268297045a4dc435383af03220aac891868b01da088c0928f6f240d04969b891230a4e126c7a787d50d9a0492076c1870d160644155833709be220c0b882950b7e128c29385f70a92079c0f480f118be03b4688422d8d160d520c3c68b066e06fc1aa862505f60a1c7a787cb0fa21f5439b86cd054e06140d580c504aa08b43a18187069215da345c1910c890a5e3688109066e435414b868a8da30644155468b849a06fc15580470d161f2c3ec917700411a2e7a7835480872564021441d8d2614ac28c41ad947e3d84345418f81ea0d540d683b8822f01f485940198326063c00c83af022e09c4126850507350a560b68651052a410c20e46c98d920932069c10901a5025e21480ad012d134e060833281a7033c06984d28d9303c41b946c39c621ade2398d808d6b08e48f380c304f63d947b38a8a8d632ea445446a98a062e9a34fce790bce3a1a34dce750bca39da2b6c56d0b3e16744f8456d96be168c4fa40d3819a034c2b6469590a6015479c4681a6ba0704986462f889e18ba33ec4eb0aa622d4297466da6323812335c04b20a119a62f086278d62189c9b5465588561712097c33924ba497c30e812e80d301a42c145e38bc6195476385e91d7d19562f186550bce3af232ac5e50bc518a62d983912059171e2e38b5e8bd70d6c43d42019c2a080423c43e59d2e3a9c1f28cd881030ed404091e08b8f2d842e38ab68a0b20049da44e9901e3b521a6cb210a0908d62d28419069a13c2055c23501562ad2267c19312a912de8bf9204894b135c48d426b9d0a09ac73e432d89062ddc26142bb851a0aec8c1432b89fe232a141ca0526e2287a12bc59f0bd63d02004c009154e0cb418d805d0b2a095c8e3408f82fa12dc25e817f011e009a123c32b00620ae209ec13f036e04f401580d7050625ca0fbc3090ca60d640fb88af0b9e091c1ab84cf14fa12d414684d71e3a268c8938f2f031a)) (q (ReplayFast.packedGroup 6 0x372416a81fb092602446e886d90c1e1e3416c82e5893e112c62042d99b9211bc23986611ae20ba442c42d58742021c1c183cd1b9242e416b42af8742021c1c183cd006e018c6e482af0eb61d947f786dd20c602446e981fb0ab60b547eb82d79ba219dc6e042d58742021c1c183cd1b923fbc8318dd303f60f2403185f51b9e153c1d482cb88e635c47d188f6855f0e840438383079a372482c8dd107920b2c0fd82af0a6a37242c190b90a16374c23890630ed61e3424f844b0c610b2e6e490591ba20e840438383079a0f2401b806301221b4c7f790631ba60b5416583dd07120e1c294844b2132373216acdc90bea17ec6e78dcd0a9e14a41d4849907150b2e21b819104cd0af68148db485673e0c20f42af8bfe3752133c6b31ba907961a1850c81f3079407c412f986a1ecc45f8f88822304340888c6a816b06dc0974025802e0094222819e8017135c1a191470126099c21d84990f961f540a083751e5e256c366910d031a061405a800b07c2440214cc4e705fa1322147c28f0d12167c1dc428f8fae1b3c13bcfdf04e109d6268851b045a1382139c4d109ce146c40184e084db07ac3a74253899212b440d84b484a3168425685a10c8507960f284771e1d093e30e8f390559091e0bf817d10c508f647782cb11f9079e26291e883cb11cc2388db083c31d3c7a587a90735024e24c809283b33ed41b641d586721a020cfc4df033d073e08784208363157c0ec41a38a2206c20b9c31d048d05c626f83fc828f2d9c7cd412780261c3a08cc3eb0c29041e21e8f212086059c0ea40cb81960aaa080c41308e611c46c740f99dce3b8c6cf849108ea088a078c42b084e0aaa06fcd83082611d472b40d78b22130a05ec97101e227ea049c94b0c461e043e886868037015c2a28083076e0ecc05e801b1f22035c09380df073e024c0f281a28127006c7c88c310a8a015c06f839f0ad6035c04980831f9a037206fc03100ae30e41d980bd0ad60edc06b81270106125407080df080e1014618810701f211147cb40f9a0d639049cc40d78ad6151402b8495187200c41d9811901ae051c04180bd0556406c20e801b1f2203e41cf81010b1200b47cb83db10421944060862d09660abc0e741018202130a0a3c6050426255207cd01b1f2e03ac01683d50dce009c11e80f900e503ae41086510c2212cc1eb8cb681af006c2b580eb0bb215ac2a280eb02320aac20e805720360ecc27b801b01ad03ae0758119055610742a28057203600c461c80bd0ad60edc041849507aa47bc7cb8445090a120460a817b0fea0262075c119055610742a28057203630e41d984f7003615ac041839f01d647bc080c43d1f2d03ae2ec80d78d4a177a00dc0bd023200c402b8c39076615141db80d702020e7c00d8587107610fc07582ab2036107427b85ef211d03ae2a2812704a616f200dc54500ae00c41d98119017a035c080839f01260edc00d81270f2a094c50080eb07660edc093839f03c2051c8fc40eb8766049c61c83f701d629f418a8171204e116415e4171890e47e200dc03100ae0ecc08c80bd01ae040400d825301d1006e08c854500ae00c41d980bd01ae04041cf809303c215ac04181710472030c2c48f97005a05cc00d852a82e708e48f3835d2286015c2a2839f01f609dc2ee892d0e02250a0b8c119055610742a28057203600c461c83b3017a035c080839f0106009c2208153a396130a080c56b076e020c20383f30806049c27182ab0202009a06bc1530bc200c42a28057092a046405e825104ea09bc1d9856b076e020c0b881cf01ae406c20e84f702e605ec0f3911b02aa088409883d521660a642ea41e7876e05ec1d9901b083a13dc13a8083034e116c13690b305321ad20b9c54500ae1254049811903c20944137827502e2073c06b8195032607440ab8925127a0b542ee88d681af02f408c803100ae0ecc2b583b701060aac09380d703463e5c12787170bf905c6018854500ae30e41db80930232054c2f08495017a0784128827504de0ecc041900f056205ec0b881272166390424084890f7641ac261839f08ba02620b8ce4104ea09bc1d980830556406c27b817121662b4435a87cf03ce0e7a0b8c08301ca09b4012848102e5054e0b880310a8a015c24a8c390232094413a826f076615ac1db808302a60ac40bd827304da12047cb427385560ebc0c886090b9e1aba0a9c27504de024c0f080bd023200c402b8c39010615140e7824f0666054c13682ab075e068c7af8b9484db30e480d841d032641ac83384c282e300c42a28057092a30e40498119017a0784128827504de17041d9856b076e020c0e881ab024e0aac4aa901b083a06544718b951f2e110c261827302ae05d413683b1073e05c49ef80fb0c3a1f1c13b89430e6a24e2139c44302f6123c158863d01f609cc495891f10ea248213bc2ab023a24aa139c27305ae1cec4a142738fd6010c49c40fb91b203ec46a426d80ae0e3c2a28495023202f4128827504de0ecc1db8083024e1f3c4aa8027172a0ec47af937b056616fa128c3b30c0a084c26783ae820f084c1fa83ee817b046402b83b3092a02f413b81070c0a084c1d789550e7e020c0c98fd48427397c251869a820f15ac84982132236100c05e826d04e604640188057187215142b583b705b2041c258837d051e073c1288fae851f) (q (ReplayFast.packedGroup 6 0xf4c8b082c7039a140475540cb81a606a4054810310a611bc0bc82e1019603dc66d8ceb021a415207bcd311a3e34b43178cfc81973a647608eb70c5e3542055c0250b0202b411480250d5e034c2c080ad03520f3c026c01b0455009605580cb004a065435640258bae087c1d585d90b1e417c32b80cb0dca220c2df835b004a02ac26d816d1d0203dc5c887e3015a064c27a81031bf219ac0268053205a09741c6831d1ffe0c0a065c0cb0dca220c16a811281971aac055cfe1015606440c986268157032c0ca8fe1020a032c08184db07da34547458c7b066a02ac2e38887032e223a18ed38707d229e2100c201092e11e217ece791cde19e471d42e7a70e0fa453b4289861a32944ca828885cb3a7c1e18e9285c30c341568ca511861d34515828881670d0c05988ea847b08f446742db8c7e23f204ac40f0e96103425983d5012a11aa16bc33f08f50b3e06780cd14ed0b2e47688eb0e0223f20f1c3b924a20e6a0dec5cd0ba213c20d0c60516bd06360108270831306841738189062a0c6416585cf04fa0a043028581195506260d082cb0b9e18141ae8a7d059e0b841c082e705ae062433f82e5031a3d2c3e68c1903061a1c1938329027618748b6827d05020afc1d281bd195506362d285cf07021c1c3a7818d240a03bc128866304fe0c9c10d81e305b50b2e16782e107020b9c165827105fa3d2c381874f0fae4c9c8a3854285fb0b3c17380a70306061409d80c506ee42240bd42cb846a094416542e785ce0b820d0c2e103420b9e1c080e0834306440d082cf05ae165417341a1859e0b5c0c4859504a2029c17285a503410b9e17285a506c90b962978513109a154a170c191059e03841ab855309e214bc289922d09d50b5e4e884f1069a145a165c2d705950b661b080e085af491c1ce42cf873a0b3c13880e10b4a11ec0df42cf87020b3c26f87f305ab16fc2fb81910556040c3648d10859f038416783710cf90b3e2d784eb09da169492342cb8a5e154c33d8512840308046f0410197221a3a06bc15701ad037e08080de857b1b0c71a42a5898e429214bc0350e2606ca145cce913a109268068fb70821090e3568e72845f4b8c8a341e587a210347c485890ecd078626d846d12c611aa0c7d2c3148d055e26984c2828b0f941b78296827b0b4473986791cf9010e1528668804303840108043068a0934893864b0fb2464c31e8345224e3cbc9ac8157051a43ec6428373062a4b3c7ef4043893a0d54021824c82570d5c15540e1858a09c4070812b027e0dcc1bc813c827f003409f8039077104fe24d916b0af904ae138813f05560d5c1528019025603840a28271027e0aac1ab801901c20dac3a783b91e9647f41cd41458c8207dc0f285a3049104fe084865301c209c40f0836a81c30384322813d831e0d52070c27101c20d5c00c82a5025610bc1dc8243049904ae1d786b3207a094a070c2710256038409e86b306ae04fc81e80f4827b038421785a70b6218cc40491810a8a143c1ab813d038904ae1dc8271001a0b141b98039845e3f7c3a7818f1e961f343948183030a1a1c8a380390256051430f828a857704ec01542b58b76171474242b1a5ce216a121c343276a497c3a785951e9606140628243081a2cb40194287862a41d20e4cd9108e639620ccc53d0b69063e3fd827081a7066421880ed086a0aac21482870c8a034c07481c9199617dc435818e839310c421a8645050e07240c7c18f00650abe2c28554850f0a1c2c0843508620aac21480e901a6331c660867919890a1e21880ed033310d4218819884833274101c10f1cc9079e22c874083b3029404d833c822b3e8c15b40fd9e724f5445b409191621724350408d848213aa044c3390575018e2df8f8b06720452030c2b102a9017e262843d22b60a1c26140378d2614b2019c0331b82087463b80611b6a018c6e2856b00be35c46e486770ce237440448dd28067372416a821d18ee00cc04690d11b9603f410e8c771b920ed46e18037092602446e886d90f1a0b92046d0d11b96156c10e8c771b922f940fd8dc10cee080c6e88db50a6a183c01682af076a11b45c8808d05ce0b8441182cf0c62076442382b503cd02368688dcb0a6a087463b83b51b8600dc07e8dc91f16112c24f878f0dba02340848645108d0abe10e8c77006700cc6e2421d843a0f0c869421d9b9208741de831c843b371415783c7057a37242a785571b9e36d410e8dc10cee37448968dd4857b37146e182cb1b9205dc6b883a70ed61e3415e844f093d0b2e6e08dc9059637141de82fc8597433c6e442af9b920f1418e40fd9b920c746e4851501fa35c42398dc5077a31dc1578dc10cee37446208151108d0af60bc8d3a81fb05dc07e8c76855f03f4043817a81fb00cc1d88dc48067372428a803303f60b2c16c40339b9200cc6b8847305b100ce1b6817500c6372469d803301220abc07e82d6855f018c69d803301221b4c7f783371b9103f628a80871e620abc6e180fd0da6176c15e92fb08de0b6215ec2c505d20af21b6c2af1b860efc86943379ae211cc1d14333841e11aa18ed0c51b950b6628a82af1b86018c0438dc91b820b641df82fd8cf2372a16cc3a11b920f3c29b83a30ed61e3424f867708963e2c6e842af9b920abc16acdd30ce23702157c3a1010e0e0c1e6855b07920abc218803700c6) (ReplayFast.packedGroup 6 0x204bc4dd000102360ca80008117109c000408589ee000203fc4f5000101ee279800080e313bc000405f898e000202dc1870001011e00084c508c5010e57b82f51f4611a201ac0712019008613e811704f5006629986e2801b102c10581fd1afd000e00084db00bd000602382ab0322000c006804705561acc00083af056a39f42b882530152193c07882851c7e09ac84d8675130e18c47474003831a000c13885a516160d52001c047055600343598001044a000400683af234e03d2000c04705560644010801903f6003402386b3036202141338c9f1c7e00d400086d51f7a06cc7478e73000619c474840038afe000c010804705560ba462080dd1dd1006600686b3004206c4042855f217e3a141338c9f0256082471f4003808e0aac0c880210086016c001807f00322ecc03d908d1cb2327c00680470042086c01981fb075e00d490186d5011a3ef40458e84811b0084006886f130e1a72045c59b0b3e3faa03dc00d0d65016e0108043043607ec00c8bb30abe15bc006804705563e8402d807b0066035414d86b3001a0ebc02382b5193e34541ee803501161b5436b8fbd0ee206bc0e7825680ff0084021821b0afe07ec0018bb30abe003402384df011a1acc7c88fa125de327c71f805b00fe00cc8ad8c41052e3a3a021c019000600845d9800d008e0aac89b846d00862cac04b86b316d619547424043808605642684043801a0ebc021829910361882021c5a5001a0ebc39382728033011c155800300420034021823306ba00640538cab08da477c07088c105dd0386171804705560d5c27885530a2605846c040a7808e0aac0218003003200842bf821b011a0d5c27885530a260c2c448408d801a1acc09f4043804244dc02382ab01aa003402382ab25020ac4333874f04ee108a010c085011a008400680e10086029c31390c326f9029e02382ab10260352021c021008e0aac06a8021011a003402382ab0d66029c0708043075d029e00683af08a6094a046c00d0042011c15580a7046a000c1d7808d031205742d7818b048a0e6c5e082708317003435982848313003401080a7075e0a3c2bb8419103615f2046c021011a06240aec00d008e0aac01086b310aa114c07a40a78042000c02382ab014e00640ae818982b209cc26882ff09cd057602382ab0032003401086b3075e04fc43f85391932094a053c00d00421acc001808d027e15fc29c8c99014d023602382ab06ae02320acc00d075e3d043e58f2f02b218d42784159801a0ebc2d293fc827f0d740f6412b808e00341d782ab0b3a167c25094070991029e00686b309960b049b289fe807300cc01c87c2812f0034666403983fa08246404021808e1b42006c00d008e18ec155400d86c200840068039008e0aac06983610006062409581511e6616541584039801a0d8412885a506ce1d3c01c8b0b250213f201cc00d06c209442d283670e9e17749408354801b078c0068361008e0aac0698039031203842d2813f014e056404b85a082b310f48bd83650c3a16548c48c170e39029e1b080e1014d04fe01c8361008e0aac069818901c216940fd825122f628dc1b240a7895e025e02382ab01a6025c0c44039801a0d8400186af0ba207dc71f400d86c205641b98039014e00341108364814f00e41b082ff027d00e602382ab01a60624095815105b2112c33f800d02ba1684053803909be10f487a81f302f500e61b0827505fe0d8401c415d801a09b41b1412b808e04aa0acc021000709340018271037a0da43258261008e1d343a78f2f12b63d2c19888170315000e0018085808e02a4155400380061abc1288e3e8007000c06986af010a160411d4003875e19a413881bd037e0934130864b075e011c40d818f276a05740ac874d0e9e3cbc4ad8f4b00060cc216ac709121a0f4211dd32d0c0d07fe6fb81ff191908861dc85a30735021632f80851d2103b689b8f91244e0f3a023c0ed0772011c8d6835481db03b47d9408d811a144a087cd11021e398a0f8c07d1f6d02fe05f80b71f1d06a64e8831303090696222846a8203034c1e3847f09e6136c2618031020102ae0ca83ff034a4a5c05541a582da0bc42488b91171a044e2df80988197136c0b6857b0b0206042fc85f30196124425982f1091e2e44221882318c9032e2f985f902da06042c0857b0ca231040168073019611ac25c84450b264504431832706420c6411d817b0f8a46640f840cb8bf217cc03980d30b02064c1d683b5077a03fc0bd84f313463c54486866d04b20e344848fff0fc900960b680d3004a3a040ca80ab01961812080c4f301a60f1c0d48547090a05e40b985be8197064c0b6810105e2196432881a50a0e03a40654101814a19ac0d440cb82da0bc484c86510cb2141c0d283ff032a469446690b5019500960b682f10cb219442dc8d6d004a0ffc069811302020a349e69261064a177c2c684f302f212141e7411389b610f426291ef0bbd0406012816d05e235b42df8113004a0ffc0ca80d31e8e0402089c65907fe136c23f85df09e647ba080c16d004a1abc055810105e219646b6811309b6503c23584a9097212ec222822102f6218c0cb825d8f420ab417e41978af617e42f980730231040626d8b910202503c24884a9097212ec998822102f5044e01280ab02da044c029c05304b5044e384816d01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x30c41d844326f6041a061c01901ba017c0428ecf0cfe02a483c848b09221b9c221817115a1012600c808d01ba017c042805d0d5a0024767867f013e02a402d92bd02060c7c04e8be918be030c3738049182a2b4406840c38032037425c83f320f21b142ae83d08093002400c80e3011a037402f808500ba1ab476792bd06420c540df805704a90026061801900ba16dc7b883d50b1604bc00c80dd00be02140248013011a017435685d7067602a407e86970012039a07ec32b00b63e8407e404980921e5461881e481fb0cac07e412f811a037400c805f010a0174356867f07aa1b9c2eb858b0676050c6a58fe306ba1a5c09792ef004d04be195801d1f4203f642c90bf1cf5030e04680dd0032017c042805d0d5a19fc04f80a90b2a43d40d1812f0286055c0b88f710186040c6a3848301fa05e4056814a818701742db858b1ee20cac00e84b9011a037400c805f010a1ab4372809f0152030c77a81c11f42078423f8481257a0b3418f831524c602b41128d071a1a19c468942259262090414e867107e107861e483c7015a42fa0e0c0dd0032017c042805d1e760a020b8c01d18be05c460a415780ba006404f812f21ea2b442ca886301f9050e00c80dd020f03dc083412f829a1cbc95a82bf0b6e0f54097410781ba2b4401383ad091903de02f817f1ea5027e06e801900be021402e808d015214ec356867f01ee41142df90390c6243d419c8443047605d40b582b903823054013809f0e2a055a07bc08d01ba006402f808500ba1ab433f853b020e3cf477440198032023459a80a9011a006449e8595100d02c659a893d08362d1a047c709003608a200cc0190b2a093200cc0a911ba03dc4ec8019011a16544dd88070ff6497c4ce86e50fa5006604689bb01ee02a42ca801911ce1b1c1bd89d102860b5c46a86e511ad006602f80b1015203740f0853303c6023c00c83ad044a0024261422581520912047c05f01ba122c1e48f3107e6101c1c983eb011e130a0f1c0dd02ee0ef424641e181ba02c407b808d08de2764090867f03c205e436280ad076e195c4b682d083c303741e8840707261e4c047c08f171d04860f98177079d02c60588120835b0b5c46b4121887a274402e808d0152165409085bb137604f41bd8807035a497c09d899d14ae1f4a09ec37b035a0b5c09d88d514ae235a058c4b90b2a02c409e83b725ce06fa09ec481027902c62228443035e017404680a901620f241e78407072607840b5848315a2078c62f8c150d5a05c60b8810283c706bc25c86ad0ece33cc2c592bd0e2a030a0f0c0b1027b165407ec17b02760dea058c43d035e12f425d84b901ee0174046817902ee02b4248823d21320f1c29e89d90d2e087c7678827025e162c15f80b081ef02344dd8595068a497a02ec0fd02ee01742fc83bd03ed01760f180fd02f20784110808d078e04f4053805d0a7614fc15f80f7015618f414482fc81ef283404c405d8bde029c03d80ad014a165402e817904420fac11285bf22c203dc016858905bd03de0bc82210b7e026c056808d015203742378443052a1b14261932b0c7a3edc3d0828904fe045405e80f6844b029c05680a502f2088406e825308861b14328822484a708847ad86310295089684c865d057e185c388929e827b03f40bc81e108de04f2110c43d03d9078e8eb81e181fa05dc0bc859501ba012c29e80f1010a17e402e815324520e7c1db85b107e602b42488c13060e42642b482bf04b9054e1db8208822b0b2c46740fd844a14f4054859501ba03f42fc83b503c616040b08085035e07cc24582212452446c1cf816b02da3e2c08a8c05057e00e41c688eb035a23d207ec2250a7a0234054859501ba0f3c99683ad07d6078403d80a700ba0a9c0a9839f087a130c7db858907ee0e34016804d01fa05ec24781510ca2045416a825281fb10f404680a901ba05d40b683b101fa258c29590fd04a72eec16580fa809b0134114424f97760b2a0a9c0dd002a19ac240815283c3089429e808d015203740b08085035e03d4110922922360e7c0bd8c0502da08ac0f08bbb049e042c46788f511de188c25b424f835e08ac0f08bbb0b2a25b450e824d8686497a112c0dd07a217e407a80a9044a4de44af8e3c844b0f442c080a901ba0f442fc80f5128a17b4299808d0aea0f2412685070b5230ac128846d049e114c112425182da19440c9424f88da114c47682ff11dd09360748868848b3edc1fb838c847b14cc1e5423b81ba4eba059c0b3119d04466e38111197108d634f8e62844b42a411e422180aa3f0205fc0e901723ca2000c0bf000106960d280008203040400040ab81560002065c0cb000100960128000812b0254000421b854a00020f2c1e5000107860f08000841f0ffc0004209a81e00020fbc333000104be09780008123024400041f388d600020f6d0af000103f607e800083d3093c00041e3869200020e7c41d000106fe7c48000837b1ecc00041b3916e00020d8c3ed000106be1078000832b1a54000419383d200020c8c6290001047608e8000831f196c000418d88ca00020c5cb9d000106264718000830f21b40004161886600020aecc470001056612f8000827f214c000412b9e72000208bd403000103d6216800081e3406c00040e1a05a000206ec4db0001035626280008153064c00040a78d4a) (ReplayFast.packedGroup 6 0x12ac7db84b30b1a030404286930bbe09ec143831f1c0e4a7c0e34001800e05e411080ad02ee02340548075146605bc1238863000243743cc8565000a002403983bd01b2172c0c48609015618f4328802d020212fc05d83d707d2251472d80fb043200641449121059e331200cccef003234b207dc25905cd036611080d903263f847b28f8b1e0a3aec33a8f1081b3088435686e50d26044a039c21f03ee0f1c2f990c2800b02b40bb8a33000e023418880d3048500060bc8177015a28cc0b78863015e091c16280d7000e11bc0028d631d6a369c020812900020eec2488ee10ad201b406c400188de00247768f070a520f8c1c4875b0de6058c032806d1a563b8400083bd01f500160bb80ad146600141de83bb0bae05e4110808d00e6064c05586ac81fb40842f385e51dfd01ce0bc8177015a28cc0b78863000a0eec00480730ad60ef41108651005a03f401881730b7e151a07ec177015a28cc002847f077600240bc816f10c62e4411c8359077a001c06e80f7050203ee05b83e904260682002c177015a28cc0bc816f10c6091c16280d7000e0884054846f092207cc31e85690ca210e46c380051d3a3534036854f01cf04a4007c6db07510016057800500da393a002c2c501b2355c2a783a90ed21dac7c28fbd0586058c0078005025a039c69e85311d720e2c1ee80fb1aca115c318877f0a7618341578d6081f734f430e82a1057e06d411f80e902be32d2073c843078e01fc6b340d9808204a40b186f505861bb435c876b0c0613ec0cd83a91bca086477140d7800e391203bc177008a01dc0bc847f027202b42b180dd010a12148f7869301763eb42ef8bcd03b20c7c13d40b9801202b40bb80a901ba12440f981f70ac212a425c8f3f0d264c641e381972185006620a810d0012103479540078032001c1de817908de0b4200cc007003219e41de8e468033001c33c80188147039407480bb037900662378177015a0ef405283bb001200640bc8d488033113c3178041093e1e2c7c286ed0716147429885291b5a03646f64007815a05dc0bc846f014a00641e3807f014602e406b844f0c5e010424f878b1f0a1bb41c5851d0a62001c6ce8de701b3036484340078082113c24f878b1f0a0e2c298851d09f21e247f786ed0c5e0ea4003806d210a35d406cc29b0399035e33c8d6a817300641e3807f1db219e4051c019078e01fc0bc846f1d8a354c3178e9a803305dc0d2886303e612f425c84a90922023406e855b078a02140cb8019043e1ab200cc0a5015a0f140468177092207cc25480dd010a005c16384bd0ab6069443184b9032e42e40048409088605e411080a91466405c22a86970032046c05c932f09ca00cc0518b55140e0c2457440a39a0e3c94145401982f202340548019028a011c06b80d9061a028a06bc08d015202c463c8b3681a3280c18282828033021c12c930b09ca00cc00c8b5503fa296464b40c399e2337c33c8cf6814726744e889b9055226b2024cc432351011e50e8a1105ae289200cc56d0522332200bc019262e006400b90f500060374024805d0146156c5d68455008e07e2051c05d0092037424586ad035d027e7188e570ce2393a02ec0490152006487a80030012037402e8491091605dc0b584430c620afc06e848b088618c41e4911b1f8e1d2c88c80db011e2554484859f040d023e14e83f10cee0c0a02ec67f21ea156c2c187e3008f02b40b580470791012600c80030012037402480a7010a06bc255848b1882209c3f78ca28093006400b800321ea002406e857503f20fac0bb816b0792011c2459079097a06bc22181e70be600b43f78592808f03742418c41057e446c07b8fc68033005c001814d00120374054817902ea07cc0fb8491095212e425e84430ab6405c0fc83c90a6e0c3c08c839f134645049f3874a802f000c0b6821f03ee032c356400382c2005c05380030032011c09583b502b208242ad816d2535011e001801902ea0ed4104401981ba088409f817502a2211c821400380061bfc1104003800605dc0a9400380061504230843d0242035406e817b02d6059c00c80311f8e015c0bf84c307560f64016862d009a073200cc43d000611840bd80dd02da08ac4b18bbb08c205ec0b68161002e029c30e8a1d0a4a4972001c12b087a04841348161025605d421e812101ba410c2b3814902f206540ae813f002e029c06a80a9003a05fc1ca83eb000612141ec80bb005a0a541c680fb009a011c15b824e802f005c0ba820901ba410c0a8817902c200241d681a700320f441ca830f0d5900661da8847027d005e0b0843d001204ac0f68541072e005c1da81590412156c0b68ad1061e4a6a00bc43d03da04841db80a3025610f40f6854102420eac1f583ad076e0e5c00b80d502c203740548009031a2b440bf845907b23edc05d802d0c5a184c1c68955003241f482a85e28033037479d80d70676023c12c4017a5ea03740bc817502a2410c66b838f108e0f42004c08d0032002404f853f0a6614f41e88179057e037402f808500ba1ab4237803305a22d54580809905261a4c11a40098032023406e805f010a017435680091d9e012434c80c301c6005c83c8393037d005e0548c050032038c0098017002a16ac04f805d0ac620ec2ec8be910c60e4c18b814700d1030e00c80dd00be0214767867f013e)) (q (ReplayFast.packedGroup 6 0x1ae4a289c506864ed43a78f4b030a043497e8223031e3b545ac4045808a275c4aa86cb0161011620d80b1008325144aa850511b900fe21f860f036500f606e8084806b0e44070401981be088a003c35910164f340aa4005805a0b4c099400182ee00041db820903e6110c003800500320d4c33a87411dc500660008177076e0824002800703e6110c1e187410cf219dc772400f986a446c06d821a800b11bc0bc8177000202b41db83c3000a001c01e8035003207cc22181a5092202341e08863001207dc057803f1c4635f47108e1d0a3e01b42a585e9001e0ea43b687af060215ca01fc6791afe00fc2a790171c5100fe094806d001e0e9c3b4876b0f1a127c17f8301105a050435c40359a7e19e46a04019807a001c0028177015a00041db81f3088612a410483c3034a12440bc846f058a16e432c83c110c60024057803f219a18dc01a80191a8234e46a1820b055900fe2a28c352236036c11840198b720b1486686370cf2006201ec00702ee02b400083b703e6110c25e849104120f0c0d2804b02f211bc2f880751466009c16280af0e8200d433c846f003219dc6b44019803219dc6f74019803219dc6d74035806a368c6af8de9003301b40948018806b00d433a8d64806b152c00786751b51003e03680e6800f00140008177015a0edc1e1817908de001c7078d4d1b263a747588a33025201b42a582c5001d001e0bb80ad00020edc0d28863015e00140f984bd078612441c1817908de001c1728e111a9e36542f88a33025201b46ee82c5003341b40cd803f13c9001e0bb8001076e07cc2218209000e1d043398ea0800f05dc0568001076e0f04004800503e6110c104817908de152c0038a33058a00645da86731b2e35441d3806d215900661c886310ce638ea003c3c11af23834709806d0bd219cc70a8bb507ba174a002c03d0032155c0378005033a05dc0568001076e07cc254820907860694248817908de0f0443183a900121da43b5878d093e001c01a8d94800f11bc2ab806f07521db43d783c103a20f0c3398041176a06ec88d8ec919b6080428e8006808301bc1ee83911f163b2466d85e90ba500d605783c31a9e04a422886b91d8200fc5da8095006a377201ec0190aae01bc002817700020f0c0bc846f07521dac1618679007a0b248368d48807b0f0c6c44019803200140008177015a0edc1e181a502f20f044318009007a19e46ce403d815e0f040ce81f3095208241e1846f00d60b2433c8d59025241b437a86770d723b9401f8bb5012a379c01ac0db1869006600083b71c61001600083b702ee05e40028e9d08de0edc1a98d9b0802355a002c00102ee11bc0378557078600146c98da3040a0f041d480091b421db46d287af0a3e001e2f48572800b00041e1855700de05e42378e3507520b240e8876b0ede0b0c390816303ba04a40dc400182ee001c002807f003200046d582c91c690006002807f0002001c7134019800a01fc00080071c4e001403f800702ee36ac035819d000a035c003817702f211bc1dd83c5034a218c05780191a9a355c6af855707521f24838401980822952002c00101ae001c0bb8179015211bc004800500323bac70e8d5b1b422e2c01a852900d63eac1f480a28033029400280090002035c003817702f202a4237804500ee00646b18da71e0e01ac29483e3014500660bc8177000e035c004807308de02a40bc8177000e035c0008009000a02940228077015a01ac01e80190bc203f42f283bd1ac21244051851d20f500f60358551033a0f741f483e302364c646b08d29015e010409482630d721c6c0ef401988de02a40bc800701ae00040048005014a011403b806b0aa2026c05680ab007a017c79f824903c60062055c55104c6077c3be841e807b01ac01e811b19f634a429480a2807b00f428e85310a52148c6948deb1dfe040c16390f7225d00f603580a3196a33ec01e81030712098438c40a3808204a4839838880ef34fc7118e25008214a42f283e307121d7c3d88771070a109411f80a3081a0b3c65f4045800a002400080d7000e05e403b8d3f1c4601147124077800a001c0bb80771d6a0b246d3407782ee001c00480d702f201cc1648d4d008a3aca039cd371b4a011602085290bca0f8c1598388806b38747768d5b1b422e2c690806b0aa204a4131821102c50016056817701ba00141de8559092207dc039869303f1001602280050012035c003803500f63bcc78583e316be17a4782403582ee001402280090002035c00380ad00ee0bc401a80ab07c63ab2055ceb31dfe19bc741407781ba021401b85610d2617547b38683202e35b42428072806f037425c84ab0966163424680370109011600481770152017c0de840d098212fc25980450ec2028c03b80b8806b320c71a93331421001600285e10012000406b800702f205dc05480ab1e6e00d400c40ab877a17cc0fb40358012001c0bb80a901ba03bc01a80452632028c02f81bd1e7e201426084b300ee123201ac40d07d2251472d810d198900666828d1919f634846948d2700820f8c2a6820507f500160bb80a9015a0f4c0bf80150012000400381790442006403d85f3078e001405581bd01f600d405180bf100a01dc08940ab81760f5c07d400582fe088405580bb000902ae01884851cf500660fb83bd0c11001600e801501ba) (q (ReplayFast.packedGroup 6 0x1405480ad00d6105402c804b00aa00fc4aa88870206341c1028d0280cb02a4035841500b201541db817700020194111404b80da0014517803f876e012c035841500b201bc123803e80df035403d8fc104d500fe02c806b02ee02a4000822301be001401f8e691ce617a42f380711cd601bc736403f80b201ac0bb80a90002088c06f8179039201c403285e90bce01cc2398d8d1b16158429e8587005a046401f83f3037501ce0028e531caa01be29e85870ac204641f9819880db01ac20a805900a901ae02c8fcf077602a40bb800104460af40bb80591f9e0eec0548001044601fc739867900cb39442398d8880b302a402c83bd078a01940bb81d280cb05dc1e183c5015a11bc1de817901be019429992370d522ebc04b80451e7e03dc0ad404581520014022406581be156c002858280b30004111405587a200046258e7a80a74cac236856901bd0146281933c808f05dc0408b6a804b1e4c1cf4005804a0144029800509ae025c053818b0312011c0468059019e01540d48aac80b3025c053818b0312061c0028047011a2aa459b92b108761264426896714d22c3c57383390122070c3b94053800a013c028c025012e029c0c58189030e001402389d100d6451c3ea87d70d9a1b3c7ef87a913210096046802513760144012808d000a011c084802927862cfc0c286f90e063cbc3eb9207204a2ad40298b1a80ab061437e87810df210ec31184990e8e0f7c3784053a4a21a1c7a78a750c3a0224578402989ae18fc1a8895922724fe479687dd0fc23d2c014870d123501460468051004a014c1a88b4880a70234002804701a6270c1a7834b131e26ac36389bd0126188c4b3813b2222266c4bf817307310146012808d000a034c02889c322ca1b1c3ee91b5137901460468b49000a034c046863f183a1f740f5806c804b00140278005008e034c012890712f60c241b5874f1e961f343d49147139e1b1c4e84005800a01360548222808f02a402380258b02034c05683d1009a0092023c03d008e1a3402882db09a9014601e8757008f00f402380a711fa239c2ee830909ae0d0c0914047807a011c027c3431daa08b2023c8e7119e025c0c4818b11a6237c1a08898807b023449e402581a60bea009c05f081d000e0468002800f2a8c49688ef05f22482002c0a901a6037404680070aea16040018005030e03d40658013004a00ee4e881ad11b1009649e8957002b21d449840138152000c0098001002a0c2406e829d05ba446423e83ad03f100564dd8b4906a213645a08417228d004e0128a1d0a4a004c4e8896d248d004e9da874d14623cbc26c8787017a46aa002c0d3011a001c0018581000202a40028013008e0054012806f1439009646788ed11de21d447e40158b02034c0538189020638f447a88ed05ae23ba009c0d3000e1604000801307920eb400280a1002a029c229401581a6001c2c0800100260f241d68005014200540548009004a114c2f9803904fe0b1c878901321ed009606980070b02000400983c9075a001405080150aea15ec0548009011a0d7c22985f300724ea416390f121ea0ce40138bcb24762f22002c0d30002004c1e483ad011a001c00185810aea15ec00480cb007a0944255800503ea114c003858101a600042ba8009011a000c06582510af600f425580050152040c71e88f2802b034c000801307920eb40468007000616042ba857b0152002406e8015180a009412d80530cda05342df804f052a032c01e84ab000a07d401c82ad1a6a37cc6d98cf91dfa32bc76d80650075013e2c080d3014200e40398050804b02a40698001002630141e483ad011a001c00185810af600240b681750142009402a804f007101561c68945028a0c24180892c804b3014012804f071a01464a288ed11de0bfc0a24025980a016407480250b7e40e40ea4025857e07a4042810f1935004e00385750af60fac069808d0006160400080a900120ed41cf911b002e004c02880550cd616fc0b680a1004a005460280390b7e07a403a8077010b23d447688ef05ee23aa03bc10b02220a7c501407581ba029c03d8115029e0cb2012c5810aea15ec06980dd091641e40d78443014e001401c8103011e0452003c0010152034c00480dd079e0f44003817b02da12042448075010a01dc1cb80570456258c5dd805700a2005404c85bf207218c40ea82b90a22009418d83db0c2201ec061408581a60f3c24483d10a82026203bc0d3011a000c1cf407581a600041e78481265a0f4406e91eb07222b441f580f6800f034c00083cf07a2037400384b9097612f4221847f03ce0262003c00101a60f4402a8175079e0eb499680a9001203740468003000e017c0c3839107d603dc01380ff134605f48358231009a0b540508bbb022a01ce068810a800f05d406e848f0002034c1e8808d000601cc02a83cf075a4cb4054800922360e7c280909700ea083c00380770bbe09bc5d88227010a02540748f1b1e52055204ac00101a60f4488d80a9001209640128cd4810b034c004860900f600041e8808d0006446c03983cf015208341519357090a3eb41c6894507ce335203bc0d300121812012c2911fed001e1078009000e0094300407581a6002450680a70c1101ce2a08f8a80df149497f406da2722d02035c08d13750116035808d008901ae035808d0161) (ReplayFast.packedGroup 6 0x8c2d585d90ac6040c029405b9d9e468a011c3930722022c011803b004e305405b821a8077001400a809b003200ec02d806680770044054803d06c200541a385eb007606c4767805d12a1008e0088393072206c404580150d26008c28885092312003c02c80db004e019e054803d06c200949778951046e018601d805d809e00f2011c0a90116008c02e81f100fa4464009405d802200140118015072606c434c85630bb208cc62b8c148047008c029c011002a06c434c83930116027460a8863002200141e780532066176411981da804702a4045802322323edc0094023802202a400a81b10d264bbc03c80df12a1002e0548fff0b7e1a143eb86cf124e02a411f800b0279005600a803d00ba0014054895511ba04744a89349004500a600881b0802b00540548ea4802b02a446e8005015201744aa802909b200f45f089171886307431e8b8d002900a605488dd015201744a780a9007a2544030802901524d2401e893106b20a34132406181520cba02ec0a912ad00a600280a90051015e00280a912aa206c46e403d815200f202ac08b0d8d014e0028b6a80a3022c0934049800a275a01cc00516e100ce0028a868063023459a402f800a0142008c08d0152004446e8011137602a401780dd04461334018834503ae135497f874d0e9e1d5432486470fb21a442e180a90022037411184cd094e12c40638c230e8a10ec4e84031812e00444ec402f800a00444eb402998f60122008c097005200145bf809700522d240548029012e255c05480dd012e00a411193b50e9a1d3c7978f4b204a00448e78a88802308fc0084029815203740148222804b02a446788ef09d223d200dc0a911e500660458017801e140c0fd8051079e01a41c980171776017c0e7908d08da30e40754017801e140c0fd806900a2006c1e7400f805e022c007803f0791003e045802f00c2022c019854503f630d400c8059001e1c2402b80310786156c2af801707320a3417690ab064600e200bc02f000a023405480330062151402b81fb186a0e3c0078019011601643848017004a157c2ad85590786014c41c838d18f603247444053805e0234054808b00661514018805703f630d41c7801900b21c2400b802500aa0d7a012c2230ab6025c81983231c0e037c4f180248033003c1c7803303f630d438480570a8a017c045803101520234002802f07ea092c033803f079e0064191803906be025c02e84c3044641ec224813501bd00e60458005147604140298f310abe0bc40b2816918290066045802f03f600cc2a2800500ce00fc1e7870900ae00e4082801900a60a347988ba28073025c9aa401980ce07ec04580ed005e00cc2a280a9000a00fc1e78c35001e02741c7805700320414568805304463cc4644809f007211c407984991a26080c4994067806607ec61a824b0a8a003c384808b006202a4002802f0732019c95f8fc323be0a041e785190031019e045802f00aa018601f83ce80ab0d741918033006207ec3848c350732003c02b8545011602a4002802f0786006443b8b6b04fd006600c82230cca037a00cd07b0921003e1c7803303f630d438480570a8a022c01880a9005e1aec081811f046600fc1e782eb00aa003c7a8806104f2014c7988181003101860bd8bc500c10156054808b020600cc01881fb186a1c2435d811f007e0bac01783cf000a317c00485591e62088c7b68f3b0e7100ce01f80328073323c2388c9c806700bc019808b000a0f2429b81fb175200e2006c40b001a082c1028dbb1ade36e2006c055001a07f471084731c3501566f48de708e635d2019c02f007e00ca025c005168d00ce04583ce805f00cc02a856b03f6019c1db802f000a012c5dd403380ce0e440fd83b7005e001402580550116017c01683d5177600cc207406783f600bc002804b00aa019c2b587a080cf00bc0fd80050096022c1e880011c01012e2ae83b5217e0382017c02f00aa01ac440402f811a0ed42ae804b00aa022c02f802f005a3c54036803380124232017c3b5077a022c01791e101524f9a017c08b0a6a14cc2bd83b500ce06f479f811700de0ef41eb851d00ca11bc1ee802f00664ef431c81ff089a18ac1c4406f83f6423423686ad0cae2e62032c0a901c9012e02a808b00be07ec07180db00ca012c2ae8c5f037a3cfc78a8117098212fc016857b00da4234041846d172244840cf81250d5901b61de803880970154025806b800242343d0404b809601961db8055076a017c04580e301b60e441fa8065211a2eea032c0dd265a0eb41f586ee80b3017c0168c5f282901560fd80550116017c2ae83b50a7200b41ea8f15117e06fa02ac08b00b20edc02a405981160f4400dc01b1bfd014e01683470395012e04583d0808701fc667403f815201640358415015a091c0258055076e05dc000822301be00fc7348e351906082c2f8821c807f05dc05680a900d6105402c804b00aa0edc000822301be091c0328043043a17c401f40438cf21adc179403f80a6019405680a90002088c025806b082a016402a83b702ee037c02187a1007e1c2461a880b023d014e03280ad01520004111804b00d6105402c8055076e05dc06f8043014a026c123817900a61e843848c350a8a03c4022838f007e01b43b08fb70d76103c8d18025012e197a036cc1504fe436c5fc930e807f)))) (q (q (ReplayFast.packedGroup 5 0x42006c343001a015476a8038801b015401e93b50ea61c94045805f14520c242b8801b001e005c10b82150a1600bc0008177013606ac0e8804d1f2e003202fc03d276a1d3c3e68f4b06861f040c2837f0276031405a403d80524ed43a78f4b011a022c0c280c5032200f4026800901c2004c10d874b07260f545688043104e008201ec08b25fa126401e8e5a803319fc0104005800a006200bc005002d001e3cf800680bb0b3c00340118022071202dd123000d0166888800680af473c00340538f52001a023d04d000d010e008848e80830334003403d821a001a01dc0a901d100de00289ea805b00144da4027800a2702012c0051601008e002898a80430014356401f8086330a00dc005010e006200ad2ff000f0234054893d000a02a40038040801718740ae4007815200f400380571211001e02a80110362005433f805f0016006c3738c611d9e0e4400280110152006c00a803d06c2002c010867f00be1b9c2eb8c610c9a003c1a3808b047e255400090f507a215e400380b2803700440548021002a0d1c00d81910bd6254401e836100c1006e008800b003e05f400a808b0cfe006c28584471f2e41ac1e383c9015a00ba00dc011002a002c00f817d011619fc007802320d607bc00d4023802202a44a88021068e005401e8361004613fc2f580608047022c0168c5f07223cfa010c0110152002c00f81b1002a022c33f805f0d261a640108023004e254485980df0022001400f90b302fa022c02f8024804f004400286e702ce00da012c13523de41ac1e38579008d008e00880a9002a19fc00581b10d261a64010808b032218c402c90330ac60f1c1e780230e96122c4a880251ffe05dc07c402582ee4e62011c011015205f400a867f00be0fcc3c986e7026204d409b895101f222148418ffe8043001483e937b257216fa005c005015200f400a808b00460094010840d03223fb42ca83f920fa2fe4004800a8043004400280150362009434c86930046022c07180db004e218c97780190792019c8468233004100960088005002a19fc02980f70046022c01e836110c600641e883c900b60174013803b075a020c2bf923726fa009202ec08b00a2038c004840c80b7001400880230116005433f805301ee00f41b0886307a200641a38d470d46019c012831f0642478401385790c3600243da85be80a7008c04584b91e7e06fc2d980e301b6014a011c011015206c400a83910726008c02e805b1a8e00ec7ab405d8022008c1c98391002a19fc07b80538076009a011c011002a008c33f859901520e4400a80530a32008c2ca803d097a110c5fc800b80162542029c0050152) (ReplayFast.packedGroup 3 0x46046800d804200a2001c08d000200dc013800313a20b5c9b8802d0dca0092005c13b005a0164012800f00450016004821b00261d2c56883d5104e010a000c08d0002002c01f8005002200340238a6a802300a40458e71071e01448f081e5003a0192006c001276a1d3c3e68f4b030a01048a38a808017000402e803b008a007a002c0010066012c0208ba4800300040028343002a17745798ed5009e49745ac800b0099001604680010062016c0254001801a023404580290032008402a8b41228e4d2c9b887d502762ba43668185018a003c588884d009a0004004800504b206dc50e400f8672204c8c1839900c6)) (q (ReplayFast.packedGroup 2 0xe0008007011619fc3468003009a01544e889670c460b5c005934a800f001c04680011375001e046800100220d14003874f1e96014c00689ce8023000400a80111389004e0008048800f000446183450a4a25ec1b583051352001c4e891910025001e000803702a200ac00340138002015c0c182bb1319) (q (ReplayFast.packedGroup 1 0xc0048005018a08ba002c08b006a03841c98004800700044e8804d12ce267c00080030016011c4c1400b80022744003867f05ae4d2c09d800f135d) (ReplayFast.packedGroup 0 0x1011a26ec00080030026016c4e2400380aa0004003808b13a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31038 : (runProg 6 (evenMask 217) (s31038,get4 s31038 0) p31038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h62 h64 h76 h79 h80 h88 h92 h100 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z5339,Z993,Z993⟩,⟨Z1966,Z6436,Z1966,Z1966⟩,⟨Z2887,(R (R Z7573 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z129 65),Z4492,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R (R Z5481 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,(R (R Z6806 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7679 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z349 u103 103),Z4800,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u60 Z1422 60),(R (R Z5628 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2507 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7820 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z5213 u79 79),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5838,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2673 100),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4238 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5368,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z6478 u24 24) u88 88),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u62 Z2953 62),(R Z7612 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u100 Z180 100),Z4602,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1322,Z5525,Z1322,Z1322⟩,⟨(R u45 Z2302 45),(R Z6829 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3261,(R Z7702 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z388 80),Z4827,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1490 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R Z7145 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5240 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨Z2750,(R Z7370 u108 108),Z2750,Z2750⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5411,Z1105,Z1105⟩,⟨(R u109 Z2116 109),Z6536,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3006 60),(R (R Z7643 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,(R (R Z5560 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7720 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z477 14),Z4855,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1555 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z7221,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3586⟩,⟨⟨Z926,(R Z5264 u79 79),Z926,Z926⟩,⟨(R u100 Z1857 100),Z6182,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2787,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2787,Z2787⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5447,Z1148,Z1148⟩,⟨Z2182,Z6680,Z2182,Z2182⟩,⟨(R Z3049 u124 124),(R (R Z7663 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z289,(R Z4778 u79 79),Z289,Z289⟩,⟨Z1401,Z5593,Z1401,Z1401⟩,⟨Z2435,(R Z6994 u108 108),Z2435,Z2435⟩,⟨Z3382,(R Z7778 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z531,Z4893,Z531,Z531⟩,⟨Z1606,(R (R Z5795 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R Z7273 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3637⟩,⟨⟨Z967,(R Z5298 u79 79),Z967,Z967⟩,⟨Z1931,Z6288,Z1931,Z1931⟩,⟨Z2840,(R Z7519 u92 92),Z2840,Z2840⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4194 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1003,Z5345,Z1003,Z1003⟩,⟨Z1971,(R (R Z6454 u24 24) u88 88),Z1971,Z1971⟩,⟨(R Z2892 u88 88),(R Z7578 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z147,Z4517,Z147,Z147⟩,⟨(R u29 Z1266 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2235,Z6815,Z2235,Z2235⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7683 u24 24) u88 88),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z353,(R (R Z4805 u39 39) u103 103),Z353,Z353⟩,⟨(R u60 Z1431 60),Z5642,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2511 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z7824 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5217 u79 79),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1735 u36 36),Z5849,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2713 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5390 u39 39) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u100 Z2068 100),(R (R Z6486 u24 24) u88 88),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u62 Z2964 62),Z7619,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4624 u39 39) u103 103),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1330 u30 30),Z5533,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2314 109),(R Z6836 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3300,(R Z7708 u92 92),Z3300,Z3300⟩⟩,⟨⟨(R u1 Z408 1),Z4834,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5689,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),(R Z7153 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5246 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z6054 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2764,(R Z7380 u108 108),Z2764,Z2764⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4365,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5424,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2133,Z6564,Z2133,Z2133⟩,⟨Z3016,(R (R Z7649 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u14 Z255 14),Z4690,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1368,Z5566,Z1368,Z1368⟩,⟨(R u109 Z2360 109),(R (R Z6977 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R Z7724 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z489 76),Z4871,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1565 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R (R Z7232 u24 24) u88 88),Z2575,Z2575⟩,Z3596⟩,⟨⟨Z931,(R Z5279 u79 79),Z931,Z931⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6208 u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2815,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2815,Z2815⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4438 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),Z5455,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2186 u108 108),(R Z6720 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3055 60),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4784,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1406,(R (R Z5600 u39 39) u103 103),Z1406,Z1406⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7015 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3399,(R Z7797 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z546 76),(R Z5195 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5806,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),Z7280,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩,⟨⟨Z971,(R Z5306 u79 79),Z971,Z971⟩,⟨Z1943,Z6368,Z1943,Z1943⟩,⟨Z2852,(R Z7546 u108 108),Z2852,Z2852⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4217 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1010 u24 24),Z5354,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1975,(R (R Z6462 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z7582 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4523 u39 39) u103 103),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u93 Z1287 93),Z5498,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u108 108),(R (R Z6821 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7687 u24 24) u64 64) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z366,Z4814,Z366,Z366⟩,⟨(R u29 Z1477 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R (R Z7831 u64 64) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5226 u79 79),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u100 Z1750 100),Z5958,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2726 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R (R Z5396 u39 39) u103 103),Z1065,Z1065⟩,⟨(R u100 Z2073 100),(R Z6494 u92 92),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7634 u24 24) u88 88) u92 92),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4628 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨(R u109 Z2318 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3314 u126 126),(R (R Z7712 u92 92) u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4841 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5698,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),Z7160,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3559⟩,⟨⟨Z906,(R Z5252 u79 79),Z906,Z906⟩,⟨(R Z1817 u103 103),Z6070,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2776,Z7395,Z2776,Z2776⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4387,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5434,Z1139,Z1139⟩,⟨Z2152,Z6596,Z2152,Z2152⟩,⟨Z3041,(R (R Z7654 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z264 14),(R Z4769 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1376,Z5572,Z1376,Z1376⟩,⟨(R u45 Z2385 45),(R Z6982 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z7742,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4877 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1569 29),Z5738,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),(R Z7245 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩,⟨⟨Z936,(R (R (R Z5285 u39 39) u79 79) u103 103),Z936,Z936⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z6246 u24 24) u88 88),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2828,(R (R Z7509 u24 24) u88 88),Z2828,Z2828⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4450,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z5459,Z1190,Z1190⟩,⟨Z2197,(R Z6747 u64 64),Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z308,Z4790,Z308,Z308⟩,⟨(R Z1410 u92 92),Z5607,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2476 80),(R (R Z7021 u64 64) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3418,(R Z7801 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z558,(R (R (R Z5200 u39 39) u79 79) u103 103),Z558,Z558⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5819 u39 39) u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u60 Z2646 60),(R (R Z7308 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3665⟩,⟨⟨Z983,Z5318,Z983,Z983⟩,⟨Z1954,(R (R Z6404 u24 24) u88 88),Z1954,Z1954⟩,⟨Z2869,(R Z7556 u64 64),Z2869,Z2869⟩,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4224 u39 39) u79 79) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5359,Z1018,Z1018⟩,⟨Z2045,(R (R Z6470 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u113 Z2939 113),Z7589,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4591 u39 39) u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1304,Z5515,Z1304,Z1304⟩,⟨(R u60 Z2245 60),(R (R Z6825 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3246,(R Z7694 u92 92),Z3246,Z3246⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4819,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z5659,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R (R Z7121 u92 92) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),(R Z5234 u79 79),(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u100 Z1754 100),(R Z5986 u92 92),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2743 62),Z7354,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5403,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,(R (R Z6506 u92 92) u108 108),Z2083,Z2083⟩,⟨(R Z2997 u126 126),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4635 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),Z5553,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),Z6956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7716 u92 92) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z455,Z4848,Z455,Z455⟩,⟨(R u93 Z1531 93),Z5719,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z7202,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩,⟨⟨Z921,(R Z5259 u79 79),Z921,Z921⟩,⟨(R u100 Z1850 100),Z6118,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2783,Z7492,Z2783,Z2783⟩,Z3833⟩⟩,⟨⟨⟨Z87,Z4402,Z87,Z87⟩,⟨(R Z1144 u88 88),Z5439,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2170,(R Z6648 u108 108),Z2170,Z2170⟩,⟨Z3045,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z277,(R Z4773 u79 79),Z277,Z277⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨(R u45 Z2398 45),(R Z6987 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3355,(R Z7758 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z524,Z4885,Z524,Z524⟩,⟨(R u93 Z1590 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z955,(R (R (R Z5291 u39 39) u79 79) u103 103),Z955,Z955⟩,⟨(R u109 Z1917 109),Z6260,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2836 u103 103),(R Z7513 u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4469,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z5474,Z1194,Z1194⟩,⟨Z2210,Z6796,Z2210,Z2210⟩,⟨(R u60 Z3072 60),(R (R Z7675 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z329,Z4794,Z329,Z329⟩,⟨Z1415,Z5624,Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R Z7035 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7813,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5204 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5827 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2664 100),(R Z7321 u92 92),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3689⟩,⟨⟨Z988,Z5329,Z988,Z988⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨Z2877,(R (R Z7569 u24 24) u88 88),Z2877,Z2877⟩,(R (R Z4018 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z997,Z5340,Z997,Z997⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R Z2888 u88 88),(R (R Z7575 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z4498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z5482 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2231,Z6808,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7680 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4801,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1424,(R (R Z5631 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u113 Z2508 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7821 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R Z5214 u39 39) u79 79) u103 103),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨(R Z2676 u124 124),(R (R Z7334 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4250 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5382 u39 39) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2053 u36 36) u39 39),(R (R Z6480 u24 24) u88 88),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7613 u108 108),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u76 Z181 76),Z4604,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1323,Z5526,Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R Z6831 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,(R (R Z7705 u92 92) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z390 80),Z4829,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1491 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z7150,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3509⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5241 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6024,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u62 Z2754 62),(R Z7377 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4338 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5419,Z1114,Z1114⟩,⟨(R u109 Z2121 109),Z6538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3008 60),(R (R Z7644 u24 24) u88 88),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z244,Z4656,Z244,Z244⟩,⟨(R Z1359 u92 92),(R (R Z5561 u39 39) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6974 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R Z7721 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z478 14),Z4858,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1556 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z7224,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨Z927,(R Z5267 u79 79),Z927,Z927⟩,⟨(R u100 Z1860 100),(R (R Z6186 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2789,(R (R Z7502 u24 24) u88 88),Z2789,Z2789⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5448,Z1167,Z1167⟩,⟨(R Z2183 u108 108),Z6704,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3050 u124 124),(R (R Z7664 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z292,(R Z4779 u79 79),Z292,Z292⟩,⟨Z1402,Z5594,Z1402,Z1402⟩,⟨(R (R Z2456 u46 46) u64 64),Z6998,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3385,(R Z7779 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z536 u12 12),Z4897,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5797,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2613 113),(R Z7274 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩,⟨⟨Z968,(R Z5299 u79 79),Z968,Z968⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨Z2841,(R (R Z7521 u64 64) u92 92),Z2841,Z2841⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4198 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z5347,Z1004,Z1004⟩,⟨Z1972,(R (R Z6456 u24 24) u88 88),Z1972,Z1972⟩,⟨(R u49 Z2913 49),(R Z7579 u92 92),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z162 u12 12),Z4519,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1278,Z5488,Z1278,Z1278⟩,⟨(R Z2236 u108 108),(R (R (R Z6818 u24 24) u88 88) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z354,Z4806,Z354,Z354⟩,⟨(R Z1434 u12 12),Z5643,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u113 Z2512 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R (R Z7826 u64 64) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5218 u79 79),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1736 u36 36),Z5853,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2714 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5391 u39 39) u103 103),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u100 Z2069 100),(R (R Z6488 u24 24) u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 Z2965 62),Z7620,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4625 u39 39) u103 103),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1333 u30 30),(R (R Z5534 u39 39) u103 103),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7709 u92 92),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4837,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),Z5693,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z7154 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩,⟨⟨Z883,(R Z5247 u79 79),Z883,Z883⟩,⟨(R u100 Z1799 100),(R (R Z6056 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2770,(R (R Z7382 u64 64) u108 108),Z2770,Z2770⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5425,Z1127,Z1127⟩,⟨Z2136,(R Z6566 u64 64),Z2136,Z2136⟩,⟨Z3018,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z258 14),Z4706,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1369,Z5567,Z1369,Z1369⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6979 u24 24) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3335,(R Z7730 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z495,Z4872,Z495,Z495⟩,⟨(R u29 Z1566 29),Z5732,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R Z7235 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩,⟨⟨Z932,(R Z5280 u79 79),Z932,Z932⟩,⟨(R u100 Z1867 100),Z6212,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2817,(R (R Z7506 u24 24) u88 88),Z2817,Z2817⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4439 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),(R (R Z5456 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2187,Z6734,Z2187,Z2187⟩,⟨(R u60 Z3056 60),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4786,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1407 u92 92),Z5601,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7016 u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3412,(R Z7798 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z547 76),(R Z5196 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5807,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7282 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩,⟨⟨Z972,(R Z5309 u79 79),Z972,Z972⟩,⟨(R Z1945 u46 46),Z6392,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7547 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u24 24),(R (R Z5355 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1976,(R (R Z6464 u24 24) u88 88),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7583 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z4529,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1292 93),Z5499,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2240 u108 108),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3242,(R Z7688 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4815,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5656,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u113 Z2516 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7840,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u100 Z1751 100),Z5978,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2731,(R (R Z7346 u92 92) u108 108),Z2731,Z2731⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4298,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z5397,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z2074 100),(R Z6496 u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7635 u24 24) u88 88) u92 92),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4629 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1351,Z5538,Z1351,Z1351⟩,⟨(R u109 Z2319 109),(R Z6890 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7713 u92 92) u108 108),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),Z5701,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),(R Z7162 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3560⟩,⟨⟨Z907,(R Z5253 u79 79),Z907,Z907⟩,⟨(R u100 Z1845 100),Z6072,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2779,(R Z7396 u64 64),Z2779,Z2779⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4390 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5435 u39 39) u103 103),Z1140,Z1140⟩,⟨Z2156,(R Z6632 u108 108),Z2156,Z2156⟩,⟨Z3042,(R (R Z7655 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z267 14),(R Z4770 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1380,Z5573,Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R Z6984 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩,⟨⟨Z505,(R (R Z4878 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),(R (R Z7247 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3617⟩,⟨⟨Z941,(R (R (R Z5286 u39 39) u79 79) u103 103),Z941,Z941⟩,⟨(R Z1894 u39 39),(R (R Z6248 u24 24) u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2831,(R (R Z7510 u24 24) u88 88),Z2831,Z2831⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5460,Z1191,Z1191⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,⟨(R u60 Z3066 60),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z314,(R (R Z4791 u39 39) u103 103),Z314,Z314⟩,⟨(R Z1411 u92 92),(R (R Z5617 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2477 80),Z7024,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3422,(R (R Z7802 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z564 u79 79),(R Z5201 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5822 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2651 u36 36),(R Z7309 u92 92),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3668⟩,⟨⟨Z984,Z5322,Z984,Z984⟩,⟨Z1956,(R Z6408 u92 92),Z1956,Z1956⟩,⟨Z2871,(R Z7565 u64 64),Z2871,Z2871⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4226 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z5362,Z1019,Z1019⟩,⟨Z2046,(R (R Z6472 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2942,Z7599,Z2942,Z2942⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4592 u39 39) u103 103),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R u60 Z2248 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3258,(R (R Z7696 u64 64) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z380,Z4820,Z380,Z380⟩,⟨(R u93 Z1487 93),Z5662,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R Z7122 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5236 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5988 u92 92),Z1755,Z1755⟩,⟨(R u62 Z2745 62),(R Z7363 u108 108),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z5404,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R (R Z6508 u92 92) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7640 u24 24) u88 88) u92 92),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4636 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),Z5554,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6958 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z459,Z4850,Z459,Z459⟩,⟨(R (R Z1552 u78 78) u126 126),Z5720,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2553 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩,⟨⟨Z922,(R (R (R Z5260 u39 39) u79 79) u103 103),Z922,Z922⟩,⟨(R u100 Z1851 100),(R (R Z6122 u24 24) u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2784 u126 126),(R Z7494 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4404,Z88,Z88⟩,⟨(R Z1145 u88 88),Z5443,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2171,(R (R Z6652 u64 64) u108 108),Z2171,Z2171⟩,⟨(R Z3046 u124 124),(R (R (R Z7660 u24 24) u88 88) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z283,(R Z4775 u79 79),Z283,Z283⟩,⟨Z1384,Z5589,Z1384,Z1384⟩,⟨(R u109 Z2409 109),(R Z6989 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3357,(R Z7767 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z525,Z4888,Z525,Z525⟩,⟨(R u93 Z1592 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R Z7265 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z959,(R Z5292 u79 79),Z959,Z959⟩,⟨(R Z1920 u103 103),(R Z6268 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2837 u103 103),(R (R Z7515 u92 92) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),Z5476,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,(R Z6799 u108 108),Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7676 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z332,Z4795,Z332,Z332⟩,⟨(R u60 Z1417 60),(R (R Z5625 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2498 49),(R Z7046 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,(R Z7814 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5207 u79 79),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5828 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2666 100),Z7323,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3691⟩,⟨⟨Z989,(R (R Z5332 u39 39) u103 103),Z989,Z989⟩,⟨Z1963,(R Z6422 u108 108),Z1963,Z1963⟩,⟨Z2878,(R (R Z7570 u24 24) u88 88),Z2878,Z2878⟩,(R (R Z4019 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,Z5341,Z998,Z998⟩,⟨Z1968,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1968,Z1968⟩,⟨(R Z2889 u88 88),(R (R Z7576 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z139,Z4510,Z139,Z139⟩,⟨Z1254,(R (R Z5483 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4802,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u60 Z1426 60),Z5633,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2509 113),(R Z7100 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R (R Z7822 u64 64) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z5215 u79 79),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1733 u36 36),Z5842,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2682 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),Z5383,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2056 u36 36),(R (R Z6482 u24 24) u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7614 u108 108),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4621 u39 39) u103 103),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1327,Z5527,Z1327,Z1327⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6832 u92 92) u108 108),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3298,(R Z7706 u92 92),Z3298,Z3298⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4830 u39 39) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1492 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R Z7151 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5242 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6030,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2757,(R Z7378 u108 108),Z2757,Z2757⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4345,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5420,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u109 Z2122 109),Z6540,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z247,Z4660,Z247,Z247⟩,⟨Z1360,(R (R Z5562 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R (R Z7722 u64 64) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4868 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨Z929,(R (R (R Z5277 u39 39) u79 79) u103 103),Z929,Z929⟩,⟨(R u100 Z1863 100),(R Z6190 u92 92),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2794,(R (R Z7503 u24 24) u88 88),Z2794,Z2794⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4427,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),Z5449,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2184 u108 108),(R Z6708 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3051,(R (R Z7665 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z294 u78 78),(R Z4780 u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7000 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3393,Z7784,Z3393,Z3393⟩⟩,⟨⟨(R u76 Z541 76),(R Z5193 u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5802,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7275 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩,⟨⟨Z969,(R Z5302 u79 79),Z969,Z969⟩,⟨Z1937,(R (R Z6354 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2843,(R Z7532 u108 108),Z2843,Z2843⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4202 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1005,Z5348,Z1005,Z1005⟩,⟨Z1973,(R (R Z6458 u24 24) u88 88),Z1973,Z1973⟩,⟨(R Z2916 u61 61),(R Z7580 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4521 u39 39) u103 103),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1281 93),Z5493,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u108 108),(R (R Z6819 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R (R Z7685 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z357,Z4809,Z357,Z357⟩,⟨(R u29 Z1473 29),Z5646,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z7829 u64 64) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5221 u79 79),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1737,Z5856,Z1737,Z1737⟩,⟨(R u113 Z2719 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4269,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z5392 u39 39) u103 103),Z1042,Z1042⟩,⟨Z2070,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2070,Z2070⟩,⟨Z2982,(R Z7622 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4626 u39 39) u103 103),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1341,Z5535,Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7710 u92 92),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4838,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),Z5694,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),(R Z7155 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩,⟨⟨Z894,(R Z5249 u79 79),Z894,Z894⟩,⟨(R u100 Z1800 100),Z6062,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2772,Z7383,Z2772,Z2772⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5426,Z1128,Z1128⟩,⟨Z2150,(R Z6568 u64 64),Z2150,Z2150⟩,⟨Z3037,(R (R Z7652 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u14 Z261 14),Z4708,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1370,Z5568,Z1370,Z1370⟩,⟨Z2382,(R (R Z6980 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3337,(R (R Z7731 u64 64) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z499 76),Z4875,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1567 29),Z5733,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z7241 u92 92) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨Z933,(R Z5281 u79 79),Z933,Z933⟩,⟨(R (R u100 Z1868 100) u108 108),Z6240,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2820,(R (R Z7507 u24 24) u88 88),Z2820,Z2820⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4442,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,Z5457,Z1186,Z1186⟩,⟨(R Z2188 u108 108),(R (R Z6736 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3060 60),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4787,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1408 u92 92),Z5603,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2470 80),(R Z7017 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,(R Z7799 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z548 76),(R Z5197 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u80 Z1642 80),(R (R Z5817 u39 39) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2626,(R Z7291 u64 64),Z2626,Z2626⟩,Z3649⟩,⟨⟨Z979,Z5315,Z979,Z979⟩,⟨(R Z1950 u46 46),Z6396,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2867,Z7552,Z2867,Z2867⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4222 u39 39) u79 79) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u24 24),Z5356,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2030,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7585 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z4551,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u93 Z1293 93),Z5502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R (R Z6823 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3243,(R Z7689 u92 92),Z3243,Z3243⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4817,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5229 u79 79),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u100 Z1752 100),(R (R Z5982 u24 24) u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2734,(R Z7347 u92 92),Z2734,Z2734⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4313,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5398,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z2075 100),(R Z6498 u92 92),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4631 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1352,Z5541,Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R Z6910 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R (R Z7714 u92 92) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z447 65),Z4844,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R Z7171 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨Z908,(R Z5254 u79 79),Z908,Z908⟩,⟨(R u100 Z1847 100),Z6092,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2781 u126 126),(R (R Z7489 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4393,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5437,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2157 u46 46),(R Z6636 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3043,(R (R Z7656 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z270,(R Z4771 u79 79),Z270,Z270⟩,⟨Z1381,Z5576,Z1381,Z1381⟩,⟨(R u45 Z2394 45),(R (R Z6985 u92 92) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4879 u39 39) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1581 93),Z5743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),Z7249,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩,⟨⟨Z953,(R (R (R Z5287 u39 39) u79 79) u103 103),Z953,Z953⟩,⟨(R u109 Z1905 109),(R Z6250 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2834 u103 103),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4454,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z5463,Z1192,Z1192⟩,⟨Z2199,Z6770,Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R (R Z7673 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z317,Z4792,Z317,Z317⟩,⟨Z1412,Z5620,Z1412,Z1412⟩,⟨(R u80 Z2481 80),Z7025,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3424,Z7805,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5202 u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5823 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2660 100),Z7314,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3675⟩,⟨⟨Z985,Z5323,Z985,Z985⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨Z2872,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2872,Z2872⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4234 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z5365 u39 39) u103 103),Z1025,Z1025⟩,⟨Z2050,(R (R Z6474 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2946,(R Z7605 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z178 76),Z4596,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨(R u60 Z2254 60),(R (R Z6827 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3259,(R (R Z7698 u92 92) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z381 80),Z4822,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1488 93),Z5675,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R (R Z7127 u64 64) u92 92),Z2522,Z2522⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5238 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5998,Z1756,Z1756⟩,⟨(R u62 Z2748 62),Z7364,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),Z5407,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2110 109),(R Z6512 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R (R Z7641 u24 24) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4647 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1356 u92 92),Z5555,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R Z7718 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4851 u39 39) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R Z7208 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩,⟨⟨Z923,(R Z5261 u79 79),Z923,Z923⟩,⟨(R u100 Z1854 100),(R (R Z6124 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2785 u126 126),Z7498,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4405,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5445,Z1146,Z1146⟩,⟨Z2179,Z6660,Z2179,Z2179⟩,⟨(R Z3047 u124 124),(R (R Z7661 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z285,(R (R (R Z4776 u39 39) u79 79) u103 103),Z285,Z285⟩,⟨Z1385,(R (R Z5590 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2411 109),(R Z6990 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,Z7774,Z3359,Z3359⟩⟩,⟨⟨Z529,Z4889,Z529,Z529⟩,⟨(R u93 Z1594 93),(R (R Z5791 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),Z7269,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨Z960,(R Z5294 u79 79),Z960,Z960⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨(R Z2838 u103 103),(R Z7516 u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4483 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z5477,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,Z6801,Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z347 u79 79),Z4798,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1418,(R (R Z5626 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u49 Z2505 49),Z7050,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R Z7816 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5210 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5831 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R Z7325 u108 108),Z2667,Z2667⟩,Z3696⟩,⟨⟨Z991,Z5333,Z991,Z991⟩,⟨Z1964,(R Z6424 u108 108),Z1964,Z1964⟩,⟨Z2880,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2880,Z2880⟩,(R (R Z4020 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4190 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,(R (R Z5344 u39 39) u103 103),Z999,Z999⟩,⟨Z1969,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1969,Z1969⟩,⟨(R Z2891 u88 88),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z141,Z4512,Z141,Z141⟩,⟨(R u29 Z1255 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,(R Z6811 u108 108),Z2233,Z2233⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7682 u24 24) u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4804,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1428 60),Z5638,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2510 113),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z7823 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5216 u79 79),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1734 u36 36),Z5843,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2708 113),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4258,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),Z5385,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u100 Z2067 100),(R (R Z6484 u24 24) u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u60 Z2962 60),(R (R Z7617 u64 64) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4623 u39 39) u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1329 u30 30),Z5531,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2313 109),(R Z6834 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3299,(R Z7707 u92 92),Z3299,Z3299⟩⟩,⟨⟨(R Z402 u88 88),Z4831,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1493 93),Z5688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),(R Z7152 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5243 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1789 u36 36),Z6052,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2763,(R Z7379 u108 108),Z2763,Z2763⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4346,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5422,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 Z2128 109),Z6548,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3011,(R (R Z7646 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z249 14),Z4678,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1362,(R (R Z5565 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2357 109),(R (R Z6976 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,(R Z7723 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z488 76),Z4869,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1564 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,(R (R Z7229 u24 24) u88 88),Z2574,Z2574⟩,Z3595⟩,⟨⟨Z930,(R Z5278 u79 79),Z930,Z930⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z6192 u92 92),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2796,(R (R Z7504 u24 24) u88 88),Z2796,Z2796⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),Z5453,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2185 u108 108),(R (R Z6719 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3054 60),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4783 u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1404,Z5599,Z1404,Z1404⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7009 u108 108),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3395,Z7794,Z3395,Z3395⟩⟩,⟨⟨(R u76 Z542 76),(R Z5194 u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5803,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩,⟨⟨Z970,(R Z5303 u79 79),Z970,Z970⟩,⟨Z1940,(R (R Z6356 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2846,Z7533,Z2846,Z2846⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4206 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1009,Z5351,Z1009,Z1009⟩,⟨Z1974,(R (R Z6460 u24 24) u88 88),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R Z7581 u92 92) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4522 u39 39) u103 103),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u108 108),(R (R Z6820 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z360,Z4812,Z360,Z360⟩,⟨(R u29 Z1474 29),Z5654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7830 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z750 u13 13),(R Z5224 u79 79),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u100 Z1749 100),Z5954,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2720 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3732⟩⟩,⟨⟨⟨Z35,(R (R Z4282 u39 39) u103 103),Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2072,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2072,Z2072⟩,⟨Z2992,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z194,(R (R Z4627 u39 39) u103 103),Z194,Z194⟩,⟨Z1342,Z5536,Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R Z6882 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7711 u64 64) u92 92),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4840,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5697,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨Z904,(R (R (R Z5250 u39 39) u79 79) u103 103),Z904,Z904⟩,⟨Z1811,Z6064,Z1811,Z1811⟩,⟨Z2773,Z7385,Z2773,Z2773⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4377,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5427,Z1138,Z1138⟩,⟨Z2151,(R Z6576 u108 108),Z2151,Z2151⟩,⟨Z3038,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z262 14),(R Z4768 u79 79),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1374,Z5571,Z1374,Z1374⟩,⟨(R u45 Z2383 45),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7741 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4876 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1568 29),Z5737,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z7242 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨Z934,(R Z5284 u79 79),Z934,Z934⟩,⟨(R (R u100 Z1869 100) u108 108),Z6244,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2822,(R (R Z7508 u24 24) u88 88),Z2822,Z2822⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z5458,Z1187,Z1187⟩,⟨Z2189,(R Z6737 u92 92),Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z300,Z4788,Z300,Z300⟩,⟨(R Z1409 u92 92),Z5604,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2471 80),(R Z7019 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3417,(R Z7800 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z554,(R Z5199 u79 79),Z554,Z554⟩,⟨(R u80 Z1648 80),(R (R Z5818 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2628,Z7307,Z2628,Z2628⟩,Z3651⟩,⟨⟨Z980,Z5316,Z980,Z980⟩,⟨Z1953,(R (R Z6402 u24 24) u88 88),Z1953,Z1953⟩,⟨Z2868,Z7554,Z2868,Z2868⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4223 u39 39) u79 79) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u24 24),Z5358,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2044,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4589 u39 39) u103 103),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1299 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,(R (R Z6824 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3244,(R Z7692 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4818 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),(R Z7120 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩,⟨⟨(R u80 Z823 80),(R Z5230 u79 79),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u100 Z1753 100),(R (R Z5984 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 Z2736 62),(R Z7350 u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5399,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2080 u103 103),(R Z6500 u92 92),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2996 u124 124),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4632 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R (R Z5551 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R (R Z7715 u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),Z4845,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1528 93),Z5718,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),(R Z7181 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨Z920,(R Z5257 u79 79),Z920,Z920⟩,⟨(R u100 Z1848 100),(R Z6100 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2782 u126 126),Z7491,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4397,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5438,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2159 u46 46),(R Z6644 u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3044,(R (R Z7658 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z276,(R Z4772 u79 79),Z276,Z276⟩,⟨Z1382,Z5577,Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R Z6986 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,(R Z7749 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z512,(R (R Z4882 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1583 93),Z5749,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),(R Z7258 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨Z954,(R (R (R Z5288 u39 39) u79 79) u103 103),Z954,Z954⟩,⟨(R u109 Z1906 109),(R Z6252 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2835,(R Z7512 u92 92),Z2835,Z2835⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z5473 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2209,(R (R Z6794 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u60 Z3068 60),(R (R Z7674 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4793,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1414,Z5621,Z1414,Z1414⟩,⟨(R Z2482 u108 108),(R Z7026 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3427,Z7806,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5203 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5824 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,(R (R Z7320 u24 24) u88 88),Z2661,Z2661⟩,Z3677⟩,⟨⟨Z986,Z5327,Z986,Z986⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨Z2874,(R (R Z7568 u24 24) u88 88),Z2874,Z2874⟩,(R (R Z4017 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4236 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5366,Z1031,Z1031⟩,⟨(R (R Z2051 u36 36) u39 39),(R (R Z6476 u24 24) u88 88),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7610,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z179,Z4600,Z179,Z179⟩,⟨Z1321,(R (R Z5524 u39 39) u103 103),Z1321,Z1321⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z6828 u24 24) u64 64) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3260,(R Z7699 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z384 80),Z4826,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1489 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z7134,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z6004 u108 108),Z1763,Z1763⟩,⟨(R u62 Z2749 62),Z7367,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4335,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5408,Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R Z6528 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3005 60),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4650,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1357 u92 92),(R (R Z5559 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6964 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R Z7719 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z476 14),Z4852,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1554 29),Z5724,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R Z7220 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3582⟩,⟨⟨Z924,(R Z5263 u79 79),Z924,Z924⟩,⟨(R u100 Z1856 100),Z6138,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2786 u126 126),(R Z7500 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4421,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R (R Z5446 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2180,Z6664,Z2180,Z2180⟩,⟨(R Z3048 u124 124),(R (R Z7662 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z286,(R Z4777 u79 79),Z286,Z286⟩,⟨Z1400,Z5591,Z1400,Z1400⟩,⟨(R u109 Z2420 109),(R (R Z6991 u64 64) u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3372,(R Z7776 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z530,Z4890,Z530,Z530⟩,⟨(R Z1604 u79 79),(R (R Z5792 u39 39) u103 103),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2605 113),(R Z7272 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z962,(R Z5297 u79 79),Z962,Z962⟩,⟨Z1930,Z6286,Z1930,Z1930⟩,⟨(R Z2839 u103 103),(R Z7517 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4490,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z5480,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,Z6803,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7678 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4799,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u60 Z1420 60),(R (R Z5627 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2506 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,(R Z7818 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5211 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5834 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2670 100),Z7326,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3707⟩,⟨⟨Z992,Z5335,Z992,Z992⟩,⟨Z1965,Z6432,Z1965,Z1965⟩,⟨Z2883,(R (R Z7572 u24 24) u88 88),Z2883,Z2883⟩,Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31038 ok31038)
