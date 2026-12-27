import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 134153572876356) (lf 57349)) (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 963886874261880878) (lf 499757) (lf 499757)) (node (lf 17114587295) (lf 138004547862584) (lf 17114587295) (lf 17114587295))) (node (node (lf 4899086345) (lf 3252619) (lf 9002902911963730853926) (lf 4899086345)) (node (lf 3825606693) (lf 9371900831738748370960) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821732469624815622) (lf 139652339056726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 7305649318299359805448) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 1144021517937393688) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 8264852999531353325596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472298741900) (lf 747682759824424974) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 65427854778423) (lf 675618013189423118) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99516339626117) (lf 954862087988478004) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 9371765731446508404766) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 15838961772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 130851950936086) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3260743) (lf 135255500439656) (lf 1335435)) (node (lf 105014031999119) (lf 6715317483540607893520) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 7896071253637961613364) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3473791) (lf 7305793455477668479024) (lf 1006739467)) (node (lf 7181033515) (lf 86871619387416) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 792718755695558664) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 7674638242969750470664) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 13087506460) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879678096) (lf 1144000075715166236) (lf 11879678096) (lf 11879678096)) (node (lf 53331750363153) (lf 1107970730014720014) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 8560027918612425900046) (lf 17249001717) (lf 17249001717))) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161190) (lf 954857684640055340) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 1130511269615927332) (lf 761931) (lf 761931)) (node (lf 3408145) (lf 1062931982679736342) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 792723698129174564) (lf 11074117765)) (node (lf 3557138469) (lf 6715389541134645952528) (lf 3557138469) (lf 3557138469)) (node (lf 11806492703664705568816) (lf 105565330604086) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990851) (lf 78074452492296) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 963849490866397200) (lf 1107994367903711288) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 6715425574329711493144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 1107970729612066824) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 7674737322161552801800) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 7896107269240841109532) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 1130534358286712852) (lf 7852433477) (lf 7852433477)) (node (lf 1711438234930348092) (lf 6493929535256949604372) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 7822320301741961707564) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1130517866820010022) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 11140530214) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9445777891021384646692) (lf 9597689991)) (node (lf 56628540203047) (lf 7822230214356251344912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9445408580458776805384) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 819738699561877528) (lf 8560226107782356140102) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9371810764144247308312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415749) (lf 891797947766325260) (lf 14027415749) (lf 14027415749)) (node (lf 7852564533) (lf 9395699724) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465157) (lf 98966985670702) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025196665124454420) (lf 94568603549726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 9445881521099197104318) (lf 8560081965106489327636) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825410069) (lf 14228676692) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 900819985864507438) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1044931880975925296) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 134152230699056) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 127556637229126) (lf 548883)) (node (lf 103914386137229) (lf 684626311284719632) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1008923970718318638) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695248) (lf 138005219033144) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 110510650499207) (lf 3187075) (lf 8781695105466144456742) (lf 110510650499207)) (node (lf 7046897701) (lf 139647641436176) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575462789314) (lf 698136016694919176) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 9445471630853560107016) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 107212853067804) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 6715389547731715719196) (lf 3288719405) (lf 3288719405)) (node (lf 7449698375) (lf 85221681070094) (lf 7449698375) (lf 7449698375)) (node (lf 16577880279) (lf 96766553096206) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 12080021539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 16846323828) (lf 6510272585) (lf 6510272585)) (node (lf 3350935) (lf 738672806019235862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 140753327095916) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 85771570872336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 7822320306140008218676) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 9002902917461288992816) (lf 11476787339)) (node (lf 15771984011) (lf 7895981166252251250712) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 936823494652919816) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 86865915265054) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 10403086356) (lf 15101206673) (lf 15101206673)) (node (lf 140753999134952) (lf 747675607227482126) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118207768879251) (lf 1144021519950659638) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 91270471270436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 1062939679261130788) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 116560447045686) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 81372987424776) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 9664225296) (lf 1107999865461932088) (lf 11610988683)) (node (lf 97318390292645) (lf 98966247473176) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 1130481581190922252) (lf 128106595131529) (lf 128106595131529)) (node (lf 17047609574) (lf 8560226073697495678984) (lf 17047609574) (lf 17047609574))) (node (node (lf 12013707411) (lf 107213926809644) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 7896161312436369653788) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 1130500273559961622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70927023792239) (lf 9932570644) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 7896026205551489900690) (lf 954873085252239432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 7896161321232462676012) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 127554489745446) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 9445831934216913190948) (lf 10134610055)) (node (lf 1035927981061849222) (lf 7084369458605781860368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953868501719538221060) (lf 139650862661696) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547845) (lf 9127264264) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 878307490654584856) (lf 8781695123058330501190) (lf 3154239499)) (node (lf 26941189349415) (lf 7896161310237346398232) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832771269) (lf 1130531059214909452) (lf 14832771269) (lf 14832771269)) (node (lf 16443662517) (lf 130851279847436) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 1335342) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 900806791724908574) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 1269816) (lf 65426781003799) (lf 65426781003799)) (node (lf 8658083905) (lf 936830091722686484) (lf 8658083905) (lf 8658083905))) (node (node (lf 84122707067016) (lf 14362632278) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056363) (lf 12214255662) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1071953478740197424) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 13288128568) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 140750776959046) (lf 1204357)) (node (lf 990895282651873420) (lf 7822104113566684741648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 1144037459110920238) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 1044942876092203076) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370117) (lf 3416479) (lf 9445804913718660546598) (lf 110511187370117)) (node (lf 7046832137) (lf 7822122132363240767512) (lf 7046832137) (lf 7046832137)) (node (lf 1035945575395639430) (lf 698140414741495816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 878307490923020316) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 94568469331996) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588385046542) (lf 891797947900542990) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114783927) (lf 114358739402766) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 1144013272338382900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 8265105202209998159902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510256153) (lf 17181925504) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 747680005273993238) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 135256305746036) (lf 4630618117)) (node (lf 319523) (lf 6641539514444890226704) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371900851529957670964) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1130534362313244752) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 107212047761424) (lf 9445804919216218685488) (lf 15944059559947)) (node (lf 59926672416811) (lf 819738698689396760) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 936833943771676680) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 1107960283043135496) (lf 7315693613) (lf 7315693613))) (node (node (lf 114910844559497) (lf 864777994370547742) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691405331) (lf 7822239228152575868956) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 1130500273425743892) (lf 14430150867) (lf 14430150867)) (node (lf 17181884648) (lf 8560081961807954444302) (lf 17181884648) (lf 17181884648))) (node (node (lf 100615582834823) (lf 954868679756505152) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 98967589650476) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1130537657895387172) (lf 1810587) (lf 1810587)) (node (lf 3326231) (lf 108862657576996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 7305793448880598712356) (lf 1543577607)) (node (lf 1026919682631049378) (lf 819734300642885648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441922736) (lf 9371954895824997842998) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852630117) (lf 82472499068936) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293082253) (lf 734172511369134104) (lf 1153051255569743928) (lf 95118293082253)) (node (lf 97318390243469) (lf 7822239225953552613400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 16845471756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 9445804897225986129928) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 864785690951942188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1130512368188047382) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884494345342271550) (lf 127553281785876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1130538757541249062) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 140748629475366) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8560081975002093977638) (lf 13355901063)) (node (lf 2617548809) (lf 9371765723749927010320) (lf 2617548809) (lf 2617548809)) (node (lf 15369576645) (lf 117661166649416) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 954852741401444376) (lf 8781713142954398154832) (lf 87420906365067)) (node (lf 61026184060943) (lf 117657945423896) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513037) (lf 1130534357749841932) (lf 15906513037) (lf 15906513037)) (node (lf 16443416757) (lf 8560027917512914272268) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 139651063988270) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 10603577374) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164759) (lf 16845930564) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249067201) (lf 9003074038853966594068) (lf 17249067201) (lf 17249067201))) (node (node (lf 10268885128) (lf 1144031961552699459) (lf 10268885128) (lf 10268885128)) (node (lf 4362575925) (lf 963875879145439278) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 107762541953080) (lf 1040479) (lf 1040479)) (node (lf 3408183) (lf 15972810808) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 135253889826896) (lf 1204359)) (node (lf 10551960965571011592206) (lf 9371630615761105649680) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 8264961099116549947444) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652176) (lf 1130538759554515012) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900799099506311300) (lf 3359103) (lf 1044931877552980016) (lf 900799099506311300)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 9445480638052814864392) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 963877533110681628) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416605713) (lf 954848888547033116) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1044920335231418382) (lf 1712209) (lf 1712209)) (node (lf 140204310421719) (lf 140747018862606) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836387863) (lf 954863187500105782) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 9371954882630858309662) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549285556453179416) (lf 1130500274499485732) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3178765) (lf 9076590800270807924758) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 1368227) (lf 7822131135164449013776) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 123157382692916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888517) (lf 878307490117713936) (lf 1153029265336860728) (lf 24740957888517)) (node (lf 59926672416805) (lf 963853888912736280) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 1071941932593037320) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233580) (lf 8560172030501967134728) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256140) (lf 963859941058854942) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1107963581578018830) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 1008913531800387648) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 100067101294636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 137999849816102) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 134151425392676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 8560181053094384680996) (lf 4764852231)) (node (lf 1368103) (lf 1008885487811018768) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 107212584632344) (lf 9002902928456405270596) (lf 10537246853)) (node (lf 130304812884133) (lf 7379562404179991855128) (lf 130304812884133) (lf 130304812884133)) (node (lf 876619) (lf 792718755963994124) (lf 876619) (lf 876619)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 11543085091) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 139648446742556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 11007123492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310388927) (lf 140747421515796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910025) (lf 963886881576763476) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130511270421233712) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 114361021104176) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1140924423) (lf 3228021) (lf 1044926379994841126) (lf 1140924423)) (node (lf 7046832167) (lf 7822320286348798918672) (lf 7046832167) (lf 7046832167)) (node (lf 14295801989) (lf 9371909876321398472788) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 140746616209416) (lf 7986798663) (lf 7986798663))) (node (node (lf 79174434898054) (lf 10201096216) (lf 79174434898054) (lf 79174434898054)) (node (lf 61026049777679) (lf 139648178307096) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280788394124) (lf 10403037198) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826975260727) (lf 9445804899425009385484) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108525703317) (lf 864790088998453300) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796951) (lf 7896017198347805163550) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 13959913552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 10066788374) (lf 3162371) (lf 3162371))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 954873077803057198) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 114359611818040) (lf 17114603743) (lf 17114603743)) (node (lf 3440955) (lf 108864805060676) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 135253084520516) (lf 155653)) (node (lf 10478164998020038606868) (lf 17047249022) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499741) (lf 1008922871206674478) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 130852286480440) (lf 1843297) (lf 1843297))) (node (node (lf 4899151881) (lf 3309943) (lf 9445624769733565399078) (lf 4899151881)) (node (lf 3288637449) (lf 117657408552976) (lf 3288637449) (lf 3288637449)) (node (lf 127008023060679) (lf 139653010145376) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 86871887822876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 1130494775464869902) (lf 7449747527) (lf 7449747527)) (node (lf 13798732086116386390102) (lf 7305586271203111387150) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670533) (lf 954862082686738484) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 7822284265248361283614) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272597) (lf 16846258284) (lf 6510272597) (lf 6510272597)) (node (lf 3285391) (lf 135249997512726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3293511) (lf 140753058660456) (lf 1597579)) (node (lf 122606218043535) (lf 7084252365015470014480) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 1130533262130511942) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3506559) (lf 8560172052492199690288) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 6641602569237720039448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528713) (lf 1130500272620437512) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 8560081958509419560968) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 1144000075715338268) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944592) (lf 6715425576528734748700) (lf 105564995944592) (lf 105564995944592)) (node (lf 1513262256791027728) (lf 1130538755930636302) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577896681) (lf 8781388847497343172622) (lf 16577896681) (lf 16577896681))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161174) (lf 1008900880973807660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778267) (lf 891802896575283236) (lf 778267) (lf 778267)) (node (lf 3457297) (lf 1107967979624529942) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 3557072901) (lf 7084324422609508073488) (lf 3557072901) (lf 3557072901)) (node (lf 11806492703664571351088) (lf 7896107283534492270646) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990819) (lf 6051171642093026263048) (lf 1990819) (lf 1990819))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 1153030364848504888) (lf 9731940491)) (node (lf 90673421184014633310388236) (lf 7084360455804573614104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663206) (lf 8560181037701221892104) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422724115) (lf 1144003926154002462) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 8265042150715703230492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 1130537656821645332) (lf 5704818709) (lf 5704818709)) (node (lf 1711438234393477180) (lf 675621311724306452) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 8265042159511796252716) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 107763280150566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 9003074047650059616292) (lf 10134560903)) (node (lf 100066766635142) (lf 8264952072126085890064) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 878301993096364056) (lf 8781587036667273412678) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 7822320290746845429784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415693) (lf 1130512367516958732) (lf 14027415693) (lf 14027415693)) (node (lf 7852433461) (lf 108861046964236) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 109962102112302) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9371720695450234617886) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 11811553307) (lf 7986667591) (lf 7986667591)) (node (lf 9408965512754617893054) (lf 9445525680646158417940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410057) (lf 1144030864524427348) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 954863182198259758) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130531061630828592) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 135251742343216) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 6641512492847125954576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 14362001454) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 891820488761327684) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187370119) (lf 3219847) (lf 9445777892120896274470) (lf 110511187370119)) (node (lf 7046733833) (lf 702645107840745496) (lf 7046733833) (lf 7046733833)) (node (lf 963880284776317062) (lf 1130481580922486792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 810737553593761820) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 7822194192156302082076) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449698319) (lf 137998239203342) (lf 7449698319) (lf 7449698319)) (node (lf 16577880247) (lf 9529917454) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 109961766567966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 16510050422) (lf 6510272537) (lf 6510272537)) (node (lf 3449251) (lf 7305649325995941199894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3490127) (lf 134156391448686) (lf 1089541)) (node (lf 999903581552459918) (lf 9371648630159615164432) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7896107282434980642868) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1044949473161969744) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 711647910458277904) (lf 9076689893756261417008) (lf 13624270987)) (node (lf 1053936882281627786) (lf 8264916047727113371672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1044909887320424456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316510998665) (lf 810737553727979550) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 16845537300) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999134952) (lf 792711603501269006) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 87421443301511) (lf 900825483422752832) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 7379508371979579588652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130533259848810532) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 96768029491236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 1071946878650089508) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 94567664025616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 9371900852629469298742) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 6051198663690790535176) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 13087408144) (lf 1153035862406725688) (lf 86321394720901)) (node (lf 130304007577771) (lf 9371756720948718764056) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986913395) (lf 9076842994153359736840) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864371) (lf 116558702215196) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 85222217941014) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893308969022) (lf 107762072190996) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 7896026202252887867526) (lf 1008916280780783688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 8265096202707324796972) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1071947981182058534) (lf 794717) (lf 794717)) (node (lf 3490079) (lf 130853024677926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 792724797640802342) (lf 11208351879)) (node (lf 1035927981061849222) (lf 7822239221555506102288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940559313576148996) (lf 7896161336625625464904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750407) (lf 900809545872900120) (lf 9003056051943247773766) (lf 25840603750407)) (node (lf 26941189349391) (lf 116558433779736) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906513093) (lf 1062934733606715404) (lf 15906513093) (lf 15906513093)) (node (lf 134706483601589) (lf 135249326424076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 548910) (lf 99516071190675) (lf 99516071190675)) (node (lf 846776247694688404) (lf 954849988058660894) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426780905495) (lf 2056248) (lf 65426780905495) (lf 65426780905495)) (node (lf 70927023611969) (lf 1044916484390191124) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84122707067016) (lf 14362001475) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056347) (lf 1144014369366392878) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1130534360165761072) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 13959299128) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 127557308317776) (lf 1335429)) (node (lf 8117414155484147122316) (lf 7895891089861657165840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 17046683694) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 1130531062973005892) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187435657) (lf 3441021) (lf 882802288551723056) (lf 110511187435657)) (node (lf 7046897673) (lf 7895909108658213191704) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 1130485978969063432) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 900827138327379996) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 9371720694350722990108) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879407054862) (lf 1130512367651176462) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577781975) (lf 127552879132686) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 1144013269854871604) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704851481) (lf 747687708499165220) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 8560036930209727168534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 140753998184566) (lf 4630683653)) (node (lf 352291) (lf 6715326490739862650896) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 8265105214304626065460) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 810737552788455440) (lf 891820483057057848) (lf 24740957888523)) (node (lf 59926403964965) (lf 864774695634190360) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047094345) (lf 1044920334828765192) (lf 7047094345) (lf 7047094345)) (node (lf 1639370194860933164) (lf 1152996279987929096) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 792713258540826760) (lf 900806791725080606) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717969971) (lf 8264961085922410414108) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 85222083723284) (lf 16309199059) (lf 16309199059)) (node (lf 17181868264) (lf 8781442890692871716878) (lf 17181868264) (lf 17181868264))) (node (node (lf 118207768879239) (lf 954870336271843392) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 7822239236948668891180) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 792724804284579878) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 114360215797796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8707745998485074772004) (lf 4764803079)) (node (lf 1026915284114751620) (lf 864770297587679248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441906352) (lf 139650191573046) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693637) (lf 6051207670890045292552) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537279629) (lf 711652308504789016) (lf 1153055653616320568) (lf 10537279629)) (node (lf 130304007577765) (lf 7896026202248525037592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747592) (lf 738675560435449868) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 900814488306475052) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9371909845535072895004) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1130531059885998102) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 130851816718356) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31337759301653) (lf 1144024264971190339) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 96760781733915) (lf 761885) (lf 761885)) (node (lf 3244331) (lf 11811618864) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 9445525690541763067942) (lf 13356032135)) (node (lf 7046750245) (lf 7379562399781945344016) (lf 7046750245) (lf 7046750245)) (node (lf 13490495621) (lf 123158724870216) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 129751499767816) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 954846689523949592) (lf 9445804952201567518828) (lf 87420906365063)) (node (lf 25841409253391) (lf 9371909843336049639448) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832672909) (lf 1107970729880502284) (lf 14832672909) (lf 14832672909)) (node (lf 1103514964915290292) (lf 7674593209172499939340) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 1144001175226794014) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 13288128539) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358772929) (lf 90170020102166) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10268868744) (lf 1144031966183538774) (lf 10268868744) (lf 10268868744)) (node (lf 4362575917) (lf 1008911876090232878) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 138001863180344) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 16375513144) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 140751448047696) (lf 1335431)) (node (lf 10551960982613777399830) (lf 5829873768000938803216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 100067638165556) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 936857584546742342) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3383707) (lf 1071953475719856176) (lf 900803497552822404)) (node (lf 3020251147) (lf 7084261376612771282968) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 792708304966385672) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750796) (lf 1008913529384468508) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 963856087935991836) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 1130531059349127182) (lf 6510223433) (lf 6510223433)) (node (lf 140204310323415) (lf 6125057700878335901710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832447000599) (lf 954870335600754742) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 139648580960286) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054145536024) (lf 90170355810340) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3195149) (lf 891795194289520662) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 139650057355316) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891))) (node (node (lf 9887580933094851559428) (lf 900799095143686160) (lf 1044943972181000248) (lf 9887580933094851559428)) (node (lf 59926672416781) (lf 1008889885857529880) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1130534357481406472) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 8707745983091911983112) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 963857187447791646) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308936883) (lf 105563585773596) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1044920335634071572) (lf 16309182611) (lf 16309182611)) (node (lf 8658002029) (lf 8707800029585975410702) (lf 8658002029) (lf 8658002029))) (node (node (lf 118209782145171) (lf 12885426211) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 7822284272944942678060) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 1130511269750145062) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 135250937036836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 9002902910864219226148) (lf 2617434119)) (node (lf 3691372583) (lf 9664053264) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 9371846814931498893376) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 7674521149379438624776) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988677) (lf 810731499300347928) (lf 9445624786226239815748) (lf 11610988677)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130500272888872972) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 774706000413687838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098995421161226388) (lf 16845668388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099734106334) (lf 6494001592850987663380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3825410071) (lf 1008922877850550356) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 954862082686615598) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 891809493645049904) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 127555160834096) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1140924421) (lf 3277173) (lf 1062940778772758566) (lf 1140924421)) (node (lf 3825524745) (lf 109960827043856) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871083442314) (lf 13087473688) (lf 86871083442314) (lf 86871083442314)) (node (lf 91276186993368266130636814) (lf 711654506118758428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963874826322060) (lf 16845488142) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 65428660084791) (lf 81373390077966) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516071190661) (lf 878307492533633076) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 98966650126366) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 16846028880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 963880277192015918) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 138002668585016) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 114362363281476) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 140750642741316) (lf 548869)) (node (lf 10478164998020038606860) (lf 5756068777307456864272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 14227767342) (lf 12953559221) (lf 12953559221)) (node (lf 8657838175) (lf 138004682096696) (lf 8657838175) (lf 8657838175))) (node (node (lf 79791760533807327459983364) (lf 3342711) (lf 8560226090190170095654) (lf 79791760533807327459983364)) (node (lf 7046832165) (lf 123154966773776) (lf 7046832165) (lf 7046832165)) (node (lf 118210990497927) (lf 2056219) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 774708756574732316) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943849737030778894) (lf 9371657643955939688476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 792718756098211854) (lf 5436399631) (lf 5436399631)) (node (lf 13798700558169410289718) (lf 90169483231246) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136348821) (lf 963869282075697204) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 8265006123018195828766) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839167561) (lf 15973179502) (lf 5839167561) (lf 5839167561)) (node (lf 3293443) (lf 140747555733526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3359055) (lf 130857722298476) (lf 1335443)) (node (lf 855771350710796430) (lf 7379400270195359711248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 105565196386356) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 1130534361642156102) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3539327) (lf 8560181059691454447664) (lf 11476770955)) (node (lf 11611234443) (lf 6715389545532692463640) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 85221278416904) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 882780298319167496) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 1144021518205829148) (lf 97316511015049) (lf 97316511015049)) (node (lf 12886352016) (lf 7379508363183486566428) (lf 12886352016) (lf 12886352016)) (node (lf 15101206729) (lf 1130485979774369812) (lf 15101206729) (lf 15101206729)) (node (lf 17249001705) (lf 9002749776382260445198) (lf 17249001705) (lf 17249001705))) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986125593821334) (lf 11543101484) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 1130512369127571492) (lf 680011) (lf 680011)) (node (lf 3490065) (lf 8560181045397803286550) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 891802890870915108) (lf 11074183301)) (node (lf 29140078338053) (lf 7379472327789397770256) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 109963377180726) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 6493893499862860808200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 9663963152) (lf 1044949469739221048) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 7379508360984463310872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 1153059502443986952) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935654) (lf 9002902895471056437256) (lf 16040935654) (lf 16040935654))) (node (node (lf 3422740499) (lf 1144001175226966046) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 10403102742) (lf 7852433429) (lf 7852433429)) (node (lf 1711431637323710524) (lf 91269397528596) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6715326495144419672198) (lf 1144021520621748288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 109962706092076) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 108862791794726) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 9445795905419894161444) (lf 11208302727)) (node (lf 126456052375714) (lf 98965710602256) (lf 126456052375714) (lf 126456052375714)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080514063) (lf 864780748853870616) (lf 9002947965552190685254) (lf 2080514063)) (node (lf 8707709974640019669132) (lf 109961363914776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463941) (lf 936833944040112140) (lf 15906463941) (lf 15906463941)) (node (lf 13724904574675183108148) (lf 114358605185036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980732527781374738436) (lf 109964249595950) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322573477) (lf 819741997224280094) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839052823) (lf 11812429872) (lf 5839052823) (lf 5839052823)) (node (lf 2105473) (lf 882786895388934164) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 1144030862041055299) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056371) (lf 963870381587218478) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 1062946279485440048) (lf 794719) (lf 794719)) (node (lf 3522863) (lf 140749300564016) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 130855172161606) (lf 1106053)) (node (lf 990878240020267148) (lf 6715299469142098378768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1144031961552699438) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 1130512371275055172) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 84122371432581) (lf 3375485) (lf 9003074048749571244070) (lf 84122371432581)) (node (lf 3825606665) (lf 6641530511643681980440) (lf 3825606665) (lf 3825606665)) (node (lf 1035937878814244998) (lf 698139315229851656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 747672308692598792) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 819744752848519196) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 7895981168451274506268) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449665551) (lf 882790748645785614) (lf 7449665551) (lf 7449665551)) (node (lf 17114783975) (lf 107761669537806) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309074) (lf 12080144436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839069209) (lf 16846340214) (lf 5839069209) (lf 5839069209)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 135255903092846) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 109963242962996) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1130531063778312272) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 878288798419763216) (lf 9445624775231123537968) (lf 7453250302387237781643)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 891797947497889800) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1062924286098341896) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 810734798842003486) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187603) (lf 9371756723147742019612) (lf 3557187603) (lf 3557187603)) (node (lf 123159329702032) (lf 1130493676355878932) (lf 123159329702032) (lf 123159329702032)) (node (lf 17181884660) (lf 7305703364793423233038) (lf 17181884660) (lf 17181884660))) (node (node (lf 100615985504407) (lf 954868679756480547) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 7822230229749414133804) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 11006312484) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1098968476816965668) (lf 1105927)) (node (lf 125906229502117) (lf 9371720687753653223440) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 117659958689846) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 6493920521460625080328) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 1143993478645571600) (lf 1153049056546455608) (lf 95117487743109)) (node (lf 130303739125925) (lf 7084369463003828371480) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 1130484879725854732) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852679219) (lf 9445777875628221857800) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 878301994438541356) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 9371900838335818137628) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 137998776074262) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093889002893308837950) (lf 108861583835156) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7896026205551489900678) (lf 13423108168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 116559775957036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 1130534359494672422) (lf 6510321693) (lf 6510321693)) (node (lf 3522847) (lf 134151559610406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7231916401692590342182) (lf 13355835527)) (node (lf 3288653861) (lf 8264961079325340647440) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115941660810297348) (lf 116561655005256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239495) (lf 900803493190197272) (lf 9076843028238220197958) (lf 3154239495)) (node (lf 26941189316623) (lf 9371900836136794882072) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027366541) (lf 1130533258238197772) (lf 14027366541) (lf 14027366541)) (node (lf 16443547861) (lf 140746884644876) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235091) (lf 1597486) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319574692) (lf 963857187447619614) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 13153894427) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8657838145) (lf 1071938082557067284) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268885140) (lf 14362894422) (lf 10268885140) (lf 10268885140)) (node (lf 9224227824150015983770) (lf 900825483422728238) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130537658700693552) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 15570108472) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 130855843250256) (lf 1597573)) (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 7379517383576880857140) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1130533261996294212) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 684626317392527492) (lf 3506557) (lf 891809487940681776) (lf 684626317392527492)) (node (lf 10920940896786848202788) (lf 85772107743256) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535120453701) (lf 10402988040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 954852741669879836) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 819740897712652316) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407022094) (lf 936833944174329870) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577781943) (lf 130851414065166) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1144021519816441908) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9371909846634584522782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510157849) (lf 1130494776941264932) (lf 6510157849) (lf 6510157849)) (node (lf 3260681) (lf 792716001547780118) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 1144019871287656606) (lf 117659824472116) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559941) (lf 810727102260609040) (lf 1062957271447273528) (lf 15944059559941)) (node (lf 59926403964941) (lf 900803493190025240) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416009) (lf 1130531058946473992) (lf 5436416009) (lf 5436416009)) (node (lf 15906726061) (lf 7305793433487435923464) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 954852741804097566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 137998641856532) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 1044913185855307790) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 963875879145463872) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 7896026213243641315372) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 1130500274633703462) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 127554355527716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 9002893903664964468772) (lf 1543626759)) (node (lf 1026919682161262724) (lf 900799095143514128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 6493929528659879837704) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021453) (lf 774708756306296856) (lf 7674737355146901635140) (lf 11611021453)) (node (lf 130304812916909) (lf 8264961083723387158552) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249731208) (lf 1130493675819008012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 7674485122781442850828) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 954857684640227372) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 1130534358420930582) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304358887615) (lf 134150351650836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1677910037) (lf 1144024269602144328) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 123156845821996) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 96767425577008) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 107763951239216) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 891803990382542886) (lf 7305658333200028598407)) (node (lf 3825606695) (lf 7822284257551779889168) (lf 3825606695) (lf 3825606695)) (node (lf 117111478853765) (lf 139651399532616) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 130851011411976) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 963853888912908312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049810471) (lf 123155503644696) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906414733) (lf 698139315632504846) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 1044912086343680012) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 878301994975412276) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7084360459103108497438) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 91269531746326) (lf 17248821441) (lf 17248821441))) (node (node (lf 237595) (lf 15033172003) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 12885426222) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 108862053597240) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 16509747256) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 129757942218856) (lf 1597575)) (node (lf 10551960982613777399822) (lf 702640709794234384) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7379562419573154644020) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 1130517868967493702) (lf 827459) (lf 827459))) (node (node (lf 900803498022609030) (lf 3408255) (lf 1107982273275691056) (lf 900803498022609030)) (node (lf 7181017131) (lf 7822131139562495524888) (lf 7181017131) (lf 7181017131)) (node (lf 5436416071) (lf 747682759421771784) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 7231916385199915925512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090457605750792) (lf 10940022812) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 1008892084880785436) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 1071941932995690510) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 738668407972724750) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327059) (lf 963870381587324982) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 810742494416715820) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054011318296) (lf 137999715598372) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3244301) (lf 936831191234314262) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3293529) (lf 8707610890496253411364) (lf 13221568645)) (node (lf 1466531) (lf 9371657637358869921808) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 7822284278442500816950) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315))) (node (node (lf 9887652990688889487364) (lf 954842291477438480) (lf 1062958370958917688) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 10200924184) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1098963530357309448) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735147) (lf 9002893888271801679880) (lf 8523735147) (lf 8523735147))) (node (node (lf 936845489248239752) (lf 1008913529518686238) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130531059751780372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852630109) (lf 9445795893325266255886) (lf 7852630109) (lf 7852630109))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 891803996086911014) (lf 2056403) (lf 2056403)) (node (lf 3473693) (lf 140748495257636) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 9076689887159191650340) (lf 4764917767)) (node (lf 6912598055) (lf 1143993478645399568) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 7896161332227578953792) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8559964864919107715080) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611119757) (lf 810737553325326360) (lf 8560226106682844512324) (lf 11611119757)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 85221546852364) (lf 1663115) (lf 1663115)) (node (lf 7852679253) (lf 91268860657676) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 6641602572536254922782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 11140382747) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099734106302) (lf 7305658332095684329492) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 1008905279020367918) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 129754184122416) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1677860873) (lf 3162487) (lf 1153012772662345766) (lf 1677860873)) (node (lf 7046897703) (lf 8265096187314162008080) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871083442310) (lf 1144003925751349272) (lf 86871083442310) (lf 86871083442310)) (node (lf 91277957943850287122169894) (lf 6641539521041959993372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298791052) (lf 738675560569667598) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826975162455) (lf 82472901722126) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108257235077) (lf 900818886352986164) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 7379517371482252951582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 15570526312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 114359276273686) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 1144037463741677664) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 13422362670) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 127553751547960) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 127556503011396) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 114362497499206) (lf 548871)) (node (lf 85837127663780156267462668) (lf 5829855753602429288464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 1144030862041055278) (lf 12953559213) (lf 12953559213)) (node (lf 8657838161) (lf 138005084799032) (lf 8657838161) (lf 8657838161))) (node (node (lf 84122371432583) (lf 3449251) (lf 8707800042780114944038) (lf 84122371432583)) (node (lf 3825508361) (lf 9371954874934276915216) (lf 3825508361) (lf 3825508361)) (node (lf 127008023044231) (lf 1130480481410842632) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 9002749773083725561864) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 878296495806578716) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 7449747471) (lf 1130500273023090702) (lf 7449747471) (lf 7449747471)) (node (lf 17114783987) (lf 91268994875406) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258007) (lf 105563719991326) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167513) (lf 16846274670) (lf 5839167513) (lf 5839167513)) (node (lf 3326211) (lf 6125057705276382412822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3408207) (lf 135255768875116) (lf 1597587)) (node (lf 999886538786652302) (lf 7822122127965194256400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 9371810779537410097204) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 734170311808974864) (lf 8781541988576371720240) (lf 13624254603)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 137997836550152) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 891787497708126216) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 86864505888798) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944592) (lf 7822230220953321111580) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027399313) (lf 9932333076) (lf 14027399313) (lf 14027399313)) (node (lf 17248985321) (lf 9445471634152094990350) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834835) (lf 1144014369366499382) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 6715425585324827770924) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955020955674) (lf 1044925283906158628) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522833) (lf 9076843001849941131286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 1044925280483213348) (lf 13221666949)) (node (lf 55528894341157) (lf 7822194185559232315408) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728433) (lf 7896161326730020814902) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 10939924496) (lf 1062963868517138488) (lf 10537246859)) (node (lf 90673421238059478307602444) (lf 7822230218754297856024) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 698136016963354636) (lf 114912455598217) (lf 114912455598217)) (node (lf 17047609578) (lf 9445624753240890982408) (lf 17047609578) (lf 17047609578))) (node (node (lf 10134659219) (lf 94568939110444) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 9371846795140289593372) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 96766955749396) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 954873077803057219) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 9371846803936382615596) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 114360350015526) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 9445804912619148918820) (lf 13355786375)) (node (lf 126455045701766) (lf 9371756716550672252944) (lf 126455045701766) (lf 126455045701766)) (node (lf 11953940565910847266882) (lf 123158187999296) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676901) (lf 96766150443016) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154255887) (lf 864774695835664408) (lf 9445669823322025230406) (lf 3154255887)) (node (lf 8707709976289488437388) (lf 9371846792941266337816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624713357) (lf 1044920335097200652) (lf 13624713357) (lf 13624713357)) (node (lf 16443662549) (lf 129751768203276) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 117658683621422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 864777994169073694) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 16845766704) (lf 7986667543) (lf 7986667543)) (node (lf 8658083937) (lf 891794094777892884) (lf 8658083937) (lf 8658083937))) (node (node (lf 84122774184073) (lf 1144030866671910996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1008906378532012078) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1130533260654116912) (lf 8523620447) (lf 8523620447)) (node (lf 3195187) (lf 13153894456) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 135253218738246) (lf 1138821)) (node (lf 990895282651873428) (lf 7379382255796850196496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 15033172014) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130517868833275972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110510650499205) (lf 3391869) (lf 9076870032243798425638) (lf 110510650499205)) (node (lf 7046897713) (lf 7379400274593406222360) (lf 7046897713) (lf 7046897713)) (node (lf 8486466154191170060422) (lf 1130484879457419272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 878301993364799516) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 8264916049926136627228) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879407054918) (lf 1130511268139532302) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114783959) (lf 108861181181966) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 13087703092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 9371900839435329765406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 17180917787) (lf 6510256201) (lf 6510256201)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 140753461313646) (lf 1409392645)) (node (lf 303139) (lf 711647909048991760) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1071971070926241872) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 774708755769425936) (lf 8560226095687728234544) (lf 1155085)) (node (lf 26941055131661) (lf 9371720692151699734552) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899512329) (lf 1130512367248523272) (lf 4899512329) (lf 4899512329)) (node (lf 7315742765) (lf 1098953083654176776) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559501) (lf 878301993499017246) (lf 114910844559501) (lf 114910844559501)) (node (lf 7717953587) (lf 7084369465202851627036) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 16510779624) (lf 7674638246268285353998) (lf 16510779624) (lf 16510779624))) (node (node (lf 118208171548823) (lf 954868685058244672) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 8264952087519248678956) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1130534359360454692) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 107763145932836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1153011673150717988) (lf 1006706695)) (node (lf 810742502000967812) (lf 810727101253926928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 123157516910646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 9445399573259522048008) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940485) (lf 1144021517400522768) (lf 1099008059235991608) (lf 9731940485)) (node (lf 103915728511141) (lf 7379517368183718068248) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 10403020812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443662547) (lf 9003074032256896827400) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 1130511268676403222) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002892771967038) (lf 114359142055956) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 9371900847131911159852) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 1130537658029604902) (lf 761941) (lf 761941)) (node (lf 3326245) (lf 135251071254566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 7674638259462424887334) (lf 11208417415)) (node (lf 3825524773) (lf 100065222246416) (lf 3825524773) (lf 3825524773)) (node (lf 14295834821) (lf 9371900862525073948744) (lf 14295834821) (lf 14295834821)) (node (lf 9003074085041038983332) (lf 114358336749576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 900827138058944536) (lf 8781695128555888640080) (lf 3154370575)) (node (lf 61026184060967) (lf 8265105198911463276568) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771213) (lf 1071941932861472780) (lf 14832771213) (lf 14832771213)) (node (lf 16443547829) (lf 738667308461096972) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 139646432993326) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574676) (lf 1008893184392413214) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 13154607172) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067233) (lf 1153002877057695764) (lf 17249067233) (lf 17249067233))) (node (node (lf 84122707067016) (lf 1144031964036055126) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 954868679756480558) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130538758212337712) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 15838576696) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 134154378182736) (lf 1138823)) (node (lf 10551816850382935736334) (lf 83572547584016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 7896026217641687826484) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 1130534361507938372) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 936845484885475376) (lf 7379382255801213173892)) (node (lf 1400875) (lf 711652307095502872) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 16845438984) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 9002758780282980319240) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035244958226898321416) (lf 954870333855924252) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288702993) (lf 900805692213280796) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879004368910) (lf 1130517865209397262) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577650871) (lf 135249460641806) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 900819985864613942) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 123155906297886) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145634376) (lf 792723704772952100) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 747687701855387684) (lf 9463472261)) (node (lf 1351843) (lf 7379409277394614468624) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9371909858729212428340) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1071984265065775208) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 878301992559493136) (lf 1098986069003108408) (lf 24740957921293)) (node (lf 26941055082509) (lf 954846689523777560) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 1130533257969762312) (lf 7047028745) (lf 7047028745)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 954849988058832926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 7822284264148849655836) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 891797948303196180) (lf 16309215443) (lf 16309215443)) (node (lf 2056435) (lf 1071934784022183950) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 963877535526600768) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 8264961094718503436332) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 91269867438118) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 130852890460196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 9445615761434799013924) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 954842291477266448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 675614714654539784) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 878296495538143256) (lf 8560181070686570725444) (lf 95118293049477)) (node (lf 130304007577741) (lf 100065759117336) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 747682759690207244) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 9445372553860781031436) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 963864884029186092) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864341) (lf 9371954881531346681884) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 11006148635) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310388959) (lf 135249863294996) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 31337759301641) (lf 963886874261880899) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 9371954890327439704108) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 138000520904752) (lf 1843421) (lf 1843421)) (node (lf 3375405) (lf 108863462883376) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3195253) (lf 936839987327336486) (lf 1122313)) (node (lf 3288653833) (lf 105562780467216) (lf 3288653833) (lf 3288653833)) (node (lf 15369674949) (lf 117661971955796) (lf 15369674949) (lf 15369674949)) (node (lf 7986864231) (lf 135249057988616) (lf 7986864231) (lf 7986864231))) (node (node (lf 711647915559436422) (lf 10939990040) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049810447) (lf 9371954879332323426328) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472298791108) (lf 1130485979371716622) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826975260759) (lf 8781587004781436207116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339658901) (lf 864790095440904244) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 7379508364282998194206) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 16845946950) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304291655872) (lf 96767089967126) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 532541) (lf 1144019866924613678) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 138001997414456) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 17180917816) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 130857453863016) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 6641530507245635469328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 827427) (lf 1044943975603830854) (lf 827427) (lf 827427))) (node (node (lf 900803498022609028) (lf 3441023) (lf 1153018270220484656) (lf 900803498022609028)) (node (lf 3154468875) (lf 7895918115857467949080) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 7305703361494888349704) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 10469531676) (lf 79724190736521) (lf 79724190736521)) (node (lf 12886352044) (lf 10469359644) (lf 12886352044) (lf 12886352044)) (node (lf 6510223377) (lf 1130534357884059662) (lf 6510223377) (lf 6510223377)) (node (lf 9372058511608756486326) (lf 7305649321597894688782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327047) (lf 1008913531129298998) (lf 30238650327047) (lf 30238650327047)) (node (lf 855784546461073558) (lf 864785690750468140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 1044917583901818902) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 9445480653445977653284) (lf 10000375941)) (node (lf 1351717) (lf 774698303832293392) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 8265006136212335362102) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 963859940119330832) (lf 1098987168514752568) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 1143997876691910680) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 1130537656016338952) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735143) (lf 9445615746041636225032) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 7822320292945868685340) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1130533258775068692) (lf 1744981) (lf 1744981)) (node (lf 1711438234930479164) (lf 82473304375316) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1130512369261789222) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 96768163708966) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 9445624768634053771300) (lf 4765048839)) (node (lf 30239724199943) (lf 7084360451406527102992) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9002686722688942260232) (lf 15638241477) (lf 15638241477))) (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 9003074065242245660740) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 105563317338136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 882790748511567884) (lf 15772246155) (lf 15772246155)) (node (lf 7852679221) (lf 96766418878476) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801155093) (lf 1144008871808360492) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 11141341222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445881521099733975230) (lf 792714902036152340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677893641) (lf 14227767363) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 12080021550) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 1130517867491098672) (lf 1810589) (lf 1810589)) (node (lf 3408175) (lf 130853695766576) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3211639) (lf 8560181054193896308774) (lf 40133852274697)) (node (lf 7046750217) (lf 116557896908816) (lf 7046750217) (lf 7046750217)) (node (lf 5839069255) (lf 123159664394326) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 738665109437841416) (lf 16040927463) (lf 16040927463))) (node (node (lf 86871016292486) (lf 1143997876692082712) (lf 86871016292486) (lf 86871016292486)) (node (lf 91277957880799342247591950) (lf 7084261378811794538524) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970471896088716) (lf 1130493675953225742) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 69826975031351) (lf 6493929531958414721038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 954862082686615587) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 16846225512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 127553416003606) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1144024264971190318) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 138004279394360) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 130855037943876) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fe3d88801107d498638b857c88f7117423d525f8bba083292ec62b0d89496e2dd85b50aed4966214839f07a2112292bc3810e0949564098543111620e42ce52538d3e1aca928c6370c7200a2927c4f309ce1712926c1b503e1492e35092498d86491e3838644a48b014c91d524389761a7242dc88b10b6189a43ec88910f947968f28084a4831a84362523f8f721f128f2d1e5102548f601691e0a477115c33c8563090148e621992378c0208a2919d2330d2d48d62da84f6a467212c4345231903a218a8f0c4550caa1504236457f88be12f48f0457d8afa16cc2bf518780e6461a917c5310af51b262a1846c874f117436443a5874a0f641d3522d802200340e24871801a071a244c45f09111ebe43887aea45701b424643738e1e1c440e4437186e60f441b8522983ee179c213874d2222086a913c5d5244b17dc308517180e645c2911c1af0bfe15ea910c1790bba156290fc525242121fe313870310b6222c43f521d87ee10045d4521b8b5e16a4218875e839b078c0ef8f488393073400c81c88a9f1c442a75219a432486c7da82871fd9486e14582931f5948667388e690512398a90bc2370082093a566c3bb075a0edc5665215a42a3d240ed8f3ea42b07840ea8f78a427051c0c452118baa1842907c01f018e44c2906c5250bae14023edc8730fb5482e14c8300a41319b412b454d8a9a1712903c0a301bd48160a381c6a247448c1805203828e063a900c18506dd47fe05180f8a3fb452c1f686d50685053e0fd814f0b8918663ba86178c3216a430b51fb914a1ffe1e6880f0ffd47e61c791f7913e1fce44387f2842307e410851f58bf618428f9c81f10ef222c43b51f1814603da8f7c23b054a00a28f6c01b0c8947ae22b805f090121ee438887aa3d3011c0c551e784721a2c32251e591161e4a8f1c019003e03da6a1ce0706a6350a419c8871065478601e847aa3bf191439b86d30b89477620b843aa3b70fd421e446b88aa11aa40ec889103947668ec91db1f9209b47da51db850a09e47d451d99f563f6c1398fbea3af16c42e184f8a3ab018c04b46cf8e6e1b3a8e9c4550c9a12a423551d185960fb2367c6cf0b89473e0a3818aa39b18042198760a24f10bc89351cb8bb611bc27c51c98e6a17f438e875ea38f07dc20f8197043547160fb842301de08728d4c4172351470e1fb85cb0bc64706304843f10a62154405422983f608a28dfc5f90e6a1dcc8dec42d0ec11dfe3c587c688a7319c228c7691905064e0fa8545040506360c680110325027e22983cf08a1027604f800d01391df6005877f0ef946ee39a87070ebe16cc36c51b98c121d3c8ccc89910991ed644387b48003001c0009198a36f198434e51b58472099a2a7c4310eb9152e2a5854f0b8946ce11c868504cd46c62ed84fca35f1bc439751ad866e0e828d5c047031d46a61fb843e9077007c0e347838f0620ec2cc47638e6a1d8a8d3c23904c5469622e8237009200a28d1c5310b89468625d919a8f53222c3d44d1d9a3e34742e2519f909620628cec4bf23371a0c8c847cf8a862b8a3c4c7890f9d02b60ff80aca33316648b3846ca32f21c441d448b88be122a8c8c45f0919461e22f91908f231f34304879110ad1f0e8c387c2a32b1444890c78d0f9120a68908828a3271a84361426b8e6a09ac345868f0ec54646348848c84d31a3c134518f847209aa8c6c1470389462e2928610a20717648815189881e083a8c3c89b109946160c181710051460e0b6817d0051083e2ee820ea303176c2ab517f8d1a124622f8490a2fb117c3488490a2db07e48b6517b8812113a8bcc5d70a4a13e28bbc40708991e76440879ca2d707e48b54825913620923d5c8710f5521b6440886ca2eb175c27c51739116204a8b8c69104d145be3dc884e8f1b1e3441447d991221f623c5c78b106945b62ef916b881208428b4c59922cf204c4458838a20b177c88251658fda221c3dd475d8e6a1d728b1c1fb03fe03da8b0c6a10d71457e3f68887112545761208c2ca2b709047d651598c5218ac3615157a1fe22528aac07d1ccd454e0c384790abd454644c888ca29f101c224514d81b208428a5c23b047a0fb28a4c4dd0b89451e0308099001e03da896c4152259451689c843ca2871e343d1811aa28320143dcc8910f711e9689c843a8f1f1e3c3d2414f829e08a23f5c8910fd544fe23084630b8944f60a986db0ab144ee0fa85d3040544e64478804a26f103489ac177088128de0778a36a2670c94171513184220834206818ea25f0c041e5838ea25b0cac1c7512b8ba61d02894c17f03e5449e0fd81ad04511b26334847a8d8f1b1c31986c881f703ec00b80fca24b229421d880d8f2220323f2c7910fc921662f8874e8ef71dec42c8626a24744743a7512190e6228288fc301223b22843f0c8730fc11f7644d87dca237051c014422b83f608aa88cc5310ab1223e448888ea22f018407b51159006444e44d87c2a223228c3e5c8550f95226644d8898a21f02bc171510d87a20e82885c4050891442621f91079132226c401510583f20374881c40f0421440620b83f503ea0c2c21f80b71016081487fc78f0f7d43f60fa80b7040a43ee08d87b911221e82221c5e50c11083e0fc8179041d11060fc820e877f110c1df8440a1f307d42e683f5040543de0fb85e90832086a87ac4db09ed) (ReplayFast.packedGroup 6 0x1c4245535f885211329aec7a30f914d6e0f39204a6b307842a1803322d20e72504ca0901de281a9abc66126ab00ec129485589862152921c65f2485446e034911aa6a705241a152f780d64bda934c06924d2073a9a8c5ff04514d3e18087e10fa94d360369282a69701ac42f52658c6a49929a4c44507d94d063369340a68f17fc11546d18da20d0a9a2c0450cd60da412a53438d520aaa9a0c04908f54cfe27085c4a55b011c956533d80e6468299dc07123354cbe341932ea67319642355337898a1a7299ac4db0d554cce19b83a2a66304a4190532f897e48aa996c6830d394cae03791b2a65300ec993c66b04a94c962d4857aa64718a48c853218352054298fc06523654c763308252a63716cc30853198de2156a98bd1510e9d4c563368254a627101c22483db05c54c4601e84c701314c3e3368252a61b0b44129530b83aa4c2602e85650f071e0c410527782820284017845724ee0172983c03b049d4c160328094a607019c26180989107019c4415301807a132404c52ff82ee4bf620685df08814bee43292f9a2e611aa280c7f1071d13ee27d85ad0a014b8601992e0a5ef1a2c8c75291828e4a449024f8f8aca3e3a240c42f0745017602e8480a5eb15947c452f38852112a978c7db0fa94bbe19b836aa5db1a3c8da52eb8d520294155505d8e4a185a7c5d05d1f154ba6215844ea5cf1bc42aa52e58cfe49027c3c5651f0d4b8e2ce916708d14b862a18468a5bf10c41f6514da29a3c12962d23b0ac64b1296ec3d304214b6e3248696a29b453478280671f66141c24886891f6d4b664328696a52700dc94952d78ff61eda92ad2550d914b5621992d38c0208aa968c5d709ed4b3e0b98150a3a700c48e94b7d96fa2e240cb8c4296fb066c0cc8b7ca59b0cdc1b652cb88121102964c42b04493e3e2b18f8ea58f0a3c7d552c59042465c2cd4f739ee63ec2961c33902a14b060328098a57f29bc0d08a82a57b177c10652bb8bb64ae62ab85bb09f14ade2da8610a56b019442f505d8aca159c82e52b3905e2052958c7cd0b4d4abe2fd8226a29b45347d94f738aca3dca956c553074d4aae033848a90ab019c42a52a98d0a1a72953c60104594a9626e80aca547368c6d285c4a52b45cc23451c38cb61a728c9cf05020e3b6a8a9c4b31f694436886844aa29b14147d85131988a2b941d78c2ca25b19fc34e876f22b143f605f8028913710bc448c5fb0455222e3ba809e911319fc8c948878ede185a440c5d9041921ce28285031e4521862eb861490bf1a2c8da47ab8f56002a42ec691091d2156341848e832717340c940fd80d203f2429c76d2385212e0fc913090930ffc87e426b847209aa423c06b2529210e2ed9152840707d4101421783ee085a10ec1f7043909262ef914c845f08bc124420583ea0812103c1f5040d119e22a846688d31154234480f875644b210fc1f7043d086e0fb821a843307dc10c46c9895a1b223e6c80f0f991f0640787c08f4f203c3d347f990aa1fe2415c85510a5200642a882a8f0f20043c3479790021e5a3c2c84b0f0920f6425883c9047212c41147a390e61e8a3f6c8870fd91f4644387d08fef22443fb47d391221f4a3fdc89b0ff51fbe44d87ee8f0322043c0482f910220ba19ac88b06691e6e445879a8ef322243bc462790c2189a420c85f0c4d1ff642e86268b4f21242d347fb9082169a3fcc8470b4d1fde42185a6879b1ff41e647e78ff20f323eac7fb07991f4e3fb83cc866b1f9c19a42a38faa0a8a3c0c7d30545002e3c0800a8ef31de400547858f0a002a3c3c7870015497e0fc925ea5431a24244529f8bb247d2922c4a3248948ae22f922aa41308dc90451c58be647128dec73523794a7634291b6a20707e4881415183fa054236cc7370db10aae11d82aa8eb71cd43ad475f8e6a1d7a3b0c7350ec1099611c8264841707e4105420d83f20832109c1f90425095e11b825684ab08dc12a4251846e0942129c23704a51aae39c86aa891f117c2474343847a0d0a29ec4630a79093e11b824e844f07ec113422d83f608b2112c1fb044944ae201912a8aeb1a342ba529b80d646ca8e4c4312391473639a91cca5330f841ed83a084cf00a431b826684c714c42bb40fd847203f40d68262a52f06940145295824a0262949c12b01294a460788028a51f193440c86c8a51b21943d4816685cf01948da42e185c20f4c173528b897a4642944d1e122ce1672943c06709211b2601986c8a50b019c941c68923211efe3df83cd10aa1ff2940c68b0d8548ce2d58576903348cc40c527f8c961a5a93ec6870d4219128dcc5e7237149ee04a9279801e03e293bc77d103d20fe41f81a2a41f177c90746c988aa1934364517da28210e2240c4570901211616b83268aa301cc8be454d82961712236c5510a990e7622a846c84d301bc11c839d04d112062b28480906b169c41a8887108949d605385c4a4e705040ea81a28aeb117c0388575091d49c62ed8558a4df1a0c246c45f00ce1232936c67f0d3921ae445886aa4d70aec3299252a4d3007c07f47f591361fd41e6526781ba062a3d8c8010f61499631d86c48c3711540f0861aa4c7115430d51718072025a441c45f0d06130c2464813847245c2382c7170749157e0f3809a8ab7156c2d5855e8c37150c0198599107220f4445884b1026220c236861b0e09)) (q (ReplayFast.packedGroup 6 0x3404342868319e534066b29493233e252432d8cdf236a33ce13b8dcb1b7a14346804cdf897e1a72665ccdf19c233cc66580530a861e0a8cecd65233a526ca5094931aca04cc52d8a7729470c2c52554a187ba0f54224549f85060a346cd519da33e32e4a498c890a1a4674656549787aa0f8c9b4948f008a0dba8cfc9490d42467ca4b94998cb61ae2a4bd2511af9467e928919f1af9492633f86c2a33f19fc64a89490d4216e41ee919f292e16fc33f83d507ce0b744a48667046e1a841f187270db2191433f894907aa0f9c16e86671aca07fc0fd869d0a4e03dca4c88caa33f19fc4a486a107aa0f9c16e866703fe07f48d285b107c616fc0fd87230aaa492412a836f233e1b0c0f8870f0e22073a924c67f046e0054924549d8ac627b2672c115021e3392a4dc10f199d5266084810f198d525e3af86c2a9230a446b2548b808e484a928cd65051e35a28cfc1fd03f201140c54de583fa07fc9284949929235926e3c0a1020a02f26d4c4a3096a386a6cfc6e906dd21be8cf886e99d70a046524cd999b2012401e8c9899b332a401d8d9e9293525c6ac8949292e522c1418285236a1a1465949498b62170c4a4803d09fd2526a4b8cd91b8e0f541f382e30b8607f42d881ff09fe11740148239292634744a48da9292233aa6d4c2b7057636a268ecd1d05e20bb46e54d1d8b8616e42d885bf1a020bbc68e4cd99b8e0f541f382e30b8607f42d881ff03f6379466c8de91b2e0af427f845d005208e46d9894905f203fc6824dc78b8607f42d881ff1b8e525c6cb84fd09fe117401482391b6618e43188273266e3782a4bc5c303fa16c40ff91a509fd524666b8cc719a60bb415c8948a91f07f40ff94909b8f371c0fe81ff291e0ae415d8cd3046e00a4a4ac63d0c6e1b12a49c1ff03f603faa48c253046e18bc014548f87aa0f9c17181fd03fe256c4ae8028a91b106421e5489a9121324a45d48b04da0a0c64e548b9b2609dc64c5489a9120a1413c8d92a913369c1368dc29b8f07f40ff8ceb1b8e00a411b8da9056e0f541f382e312b5371e1ea83e705c652246e3948b04da36a2a45c62f04a5467e8cf846aa913170c0fe85b103fe08e4014845d09fd25260fe81ff1292251c01447838ac61e0c91d54878d2201cc8da548588c6117c2bc54838cca198c2aa54818eda172c8a28742a8ff17fc38b81c10af551f63f98806a8f71ce435385c4a8f3177405580a30b8a0f5c10853198b9a4e320c3c187263151de0dc81bf005151d622e846109ed519e14c80e728cd51ce21785ff038208a2a38c4d5099e1a0c248546f8b9a516aa36c42f035a0892a35c5ff035e089aa34c5ff035e08a2a33c30d28cb10943609122a8c710bc0de8224a8c3147c2f2945f8b9a516ca2ed16f0c111e9e3d38856858f16ec2da857a85870b1c1e182c2a8b70ffc05b8204a8b305dc1b842c587e60c2c16254578cd6095aa2ac70f0bfa1d7aa29c17924bd507e206941e858b0a6416254518eca185aa15c71d2855513e0bc8556a89b06cc0f8544b8bb244daa24c0ef288f1b041805445a20e1d32a21c0d3041951062168773282d50fe3f787e8a23f1b0488f8750a87b1a3c132543b82ee07caa1cc6e306bd50de29c8150a86b00e404c54338eea1132a18c307111550562fa84270dfe5052a17c5d90ee6509aa16c06b234d50ae0da83a2a853109c2fa874ea84f17e430954258fda0d72a11c5fd2379508605782bea83f05dc105541d8cce094a3f2c3010fca144a9d6c1532759506e0778f32a8330c1c22751fba3f61d32369c14b0da614f2a0bc405089947de8fb8750a82b06843a89111043d1f5e3fa87d70581504ea048300a82301bc8d3540f8cce0942a06c7110ebd502e3e987f1071550263e587e2a80f096c17d540588124d7aa01c40526bd50062ea9374a7ff0f2c1ae53fd8ee2027a9fdc40908994fe63ee8300a7ef034c8b653f58bf21dbc30953f38dc6457a9f8c5f70c294fbe3c28626a7db1b6c89553eb88361d329f4c3b723b94f9e1fe86e30e814f9619583ad06bd4f8e29485d70c21033606680c100514f8619b836ea7bf16d427e53dd89ba13f49edc4f927b3199423d53d78f4a1d029eac6f5032a0e929e9c43b27a344e43a153cf8ab24f362dd84fca79747dc3a653c982fe15628afc3fd22be1d029e3c7f30f8d4f163458264a777103c9dd53c38a5218429e0c5f90c214efe29a8150a77b09c483853bb8bb24dba9cfc5f3273d4ee63338254a76f10b422653b5885a1dc48bb53b38806174c3568742a76305dc1b753af8a6215e29d6c6db06dd4eae12d838ca753034410553a78a52185a9d2d2b709f94e8e0bf836ea743018407f539f81de087a9cec42d0ee2113a9cdc42908914e662fd91268fab0cac12d87d50fc20bf29c0c6ff06564e029cbc4270e9a4e56888821ca7271a3424453918d821d3a9c7c5f3034211fc8ca821ea71b056c101515fa2be0d7a414c74f1052144a9c5c5310aa94e261ed82dea70f061422053858ff2228a9c1c69d0e614e068fd8750a6ff1764965537d8dfe1d329bdc77526e54de62ea93730b6615529bbc32b0fe94dd62fb8612a6e7175430947e58fca20b23d9c7b303c94dc63358250a6df034410847b38f721eca9b6c045049d4dae0ca86f507454da63308250a6cf17648b5536584a2093c314800d23694d8e2ec8210a6c3) (q (ReplayFast.packedGroup 6 0xb6a1bac96306ea32846758c9886eb0dd4a4f8d9686eb0a1c1418dd4805736043cb83d50056364c32d82d306ea18cc35c437585a6386c65c80412386475c2938320805700ac30d83d506ea2b4a30dc68510be0074037894904c90dd670d800d236500ae1ba868519a6124c68a83d503fa16e41ee83e30b7e07ec33d8e1b05a601140208cb9001a00ac8c791d7292e12fc39185770746071c0e88ccb15d234246908d111a1a33d433b85630c352ba602781030a1a021469b8e0b0f26150c94a467b99a634542e185b90b6216fc33d8cfd15d233f425f85071f6519ee6698d1507aa0a1c33d84bf1a12141c6fc467b87aa0a1c68a867a86eb1a141ba4ae98a1a4a8a569cdad050e380a33dcae91be90f5633d896307aa4cac64843d58cf61a141ea837586ea09921eac67b0d0a258c569826512c6330464c8195194a07f41ea81f907ba0f8c1d18723197a0db41aa8c9d0322011c6548cad8a8230ba64ec67b19a616c42df8c8d88de1552569cca503b606541ea83dd0b620f8c2df8c8d03de2b4c1d18723197a15641b7854506ae2b1a569c1950b7216fc4098cad0af21594569467b92c60f742d883e30b7e327433d8c9119ba32340ea8ca519620e7c0f7826f06fa386c65c8cd90aae150c5684cdd92c63372673c3890ace313233dc9630cf633766588cc1808a386a33dc9630cf632c465cc0491c3519ee4b18c8d195232e466e8cb11c3600343918ca5193a07f41ee83e303f60e8466081cf06fe19ec2b0861a99bb258c1ea83e319620dbc16993689973258c2498497233a32b23cbc7971b0132ce03591629913258c64a479792c61e5c6448d291b8532266528d4519651e5e4b18e1b05a60114020802b009232249988c951972013c66e8dfd19ce384469d84af03c6040c042879710364b8266ec04f096e0a4c6998cdd1be2077c364810323c9322668c800d10be34546444d199ab232cc64e827d194932266448d7d1a3237e41498e2a9afb380c1498e369a33141c65ccd1905263422658cd93193232741378ca4991332c46448507197135966d38d65196535a66b482931af935666ac8d8a9b274944143827b1b2549466db82711b35370e6fe828b1b3534a61498d289b4f49446e182711b4d494613f828b1b25362e6fe827f1b6d359664e827319313566149827b1b8535161448293193134a665982871b4d335e0da81ec95d314346844a4583ce025216dc66705b6094a4b1d41d12c6018c0fe81fb1a8a08e41348685256a29146c5918f238636146b7867706ea124c26192511aea071c9ad856303a2498c6944963a83a258c5748cd71a8b35646af4cd7a65a00e40fe83d503f20f742d883e30b7e08e40328685148a463c1d1872306da15540c84ae9a83a35146ac8d5f047201943428a452386130c0f68ae892c735646af80651aca0f9c66b89629ab335a413a826f1ab150766b48d7d05120a3c6accd59265a359266bc2db19ad4cb601d8e1aa4a316e42df84c30aed490e2dc85b10c21467632d932c95d316e42df81950af216c42ab8ae91ae938be0fe81ff0c7a18fc0144e1f8d0e1b12574cd2915d235ba70dc2d328392ba62b2854303aa2ba26e5c683248536a60968037013122be0fe81ff115d368e2fa821c9a3b003407f4d1583fe07ec03580fe9a03174c201874299cb445421e4ce1900a10e23d5c2ef17d1059e3d5816699bf13ac17149498d420f741f1865b23ce1c2c1d148738e1e15da3bec3e71aca333c082810f19f2018464a43e7a4a235f4439877d12920f9c1ea865b09961a743198de50076467a439c77d0b8616c44398239148a13e266bc03b291d334e34291c292c735641408d68928f00e40f64873a926372c6b2894910e634749728947050a34641768dc2928f364c1768cfc90e735944b183e710e60f546e582dd0efa334c31c8947056e368c94591d699a71df48eb8a4583fa07fc22e803d0051258e6e58d6519ae09b466948739af2524c52283e72926170c67083d51b960b746bc877d1aca16c427c887303fa07fc01e8de5005218fc4b186c51a39258ea44896290e707f40ff849519be00f46f280290c7e1b1468e8947056e21ca670c5c30b62117427c4cdf8a0a3432522c505198d22be11b803b00511df60ff81fb19be46743be8e1b115e38bc07f850d1a2922be4a486a124a2337c8ce8e1f0cfe1b123bec94924a2337c8ce8e1f0efa4b94656850319711df666f919d1b5246743be8ce10a0a524c663477d99be170c2d884f90efa526c22e83d507ce08fc16e8d6519be33940fe81ff148a00a409e88ae948b0f541f3823f05ba359466f8ce508e63404522549b99be49448ce8e1f1292170c1f383d50b7216c42df94a105ba4a8c32d85032935528666f8dca8efb359415b82ad19be2524928919d1c3e196c3be85031b96526e8b08dac9b97170c0fe85b103fe372a3bec2b70b8607f42d881ff1b96368a0abd1730efa055c2344e1f9c56387c0ff81fb0a0a03fc68c519da4a246746be519f85ba1ae28cec5c319be16c48d084f89b97469427c4dbd851a36da680d493026d337e9288cdf1af933ce1468dfc99bf467c6b2894907ce0f5432d919d05ba33cc6808cdf195a32e428694931911340665c81ff03fa469434286830d02379464e804505de32346608cad195216e42d885bf0aee155c2a18563180133ce6b29493233e) (ReplayFast.packedGroup 6 0x449aa7bd4f707d953e640691a8a9ef08aca7ac0a9294d53ce0b78181005153c62f991c6a9df445410b54eda28210faa75d115087d539e88a821ca9cb105c20c8b6ea4bb51dc11444ef990613bc92e876529ca1c3438894e6a9d31374a53426b84d209ac0358c98a9cf0c6c19294e6a5a709ac03592d2a9cf09943ab54e5a91e0c6c6078b9729c746a49c6c8032553444c8e25267981e2e5c6278c7f01c652c292ec54f297247341fb8c0f172e313c18980e324ce1c3c63f85ef24b9499e2a78c4f239a2e5c3ad85e124bb087488988030eb30ec421c47558c524972277cc83187213bc3aa87530eca1aec3ac926725514bde97b826b00de08b2954d49307ee52e421f88030fba2f5460782992719499ea4986bb066e0e8412c8bd5181e105c14c91a925520bf23acc7550ea61d9439a8758993b00fc933475988161aec6078313082e46a440188050fba32741928758993b0cdc1d08d9304b22d5417e81f9052e0fb2277cc9d09de3414a4986bb17aa2e5c60780e30532504a682ccdd0e222026a5c94930d762f54607829901ce0c043ef87e10f72202499b8d5916aa4bfca6c44ef89de1a6419294e5064a0c6c5cb8c0f01c603ec7958d050762538c62754e5863633743888759a78a1d5e6078c4f09e7096c1d8906a89df1ccc27986e90e621d643ab84ef172e303c07180fb19f1538e2058735066e10c41f682a70d8913ce0fd8601086633748dd873309df1c3c34386f129ae102c39a86a1054e1a9c1f6833906ca14f417285c509e613bc94354e187c20f4c1b654df82d600a20a7c229029e072aa6ec33b0db1536e1b6836f008a094aa6ccaf50766313aa6bc9fb13ee19128ddc33b0dd246ea64ec62b0c6218bc3778c9ca9ab0ce401454d38762267a337c6b7049a1a6c377866ea9a30ec484f54cf8dde1cba9b7c5db08de4dbc2aa5413a38a108ca09438385f60e0c10b54cd8802174c99b91570e85532e3dc9336a99305fc99854c782de00a23c7c78f1015531626d84dd0555530e8098fb304e63f1a782cf071e0a09cc78954c18086135298ec041263952e620b94b8a97f01b426854bda2820efaa5dc25b06223efaa5cc41517cd52de0888edea96b0f9c322802301f152ce071821ca963068410b54af87da452c1538644a95b03ec78494ab81ce03945b754a999ca471aa53c229045601a407c54a5a22a10e2a50c01f03954a1e26a92870999527e03291a6a9370c9c7f2549781ca17cc10e549386322f52a48ccdd1c3e4732a47c60108661d8aa44c1850425520618991a89b7b17746de5479854e4cd264ec7330e5a1a6c64e5467882a4512a15c80d0879507689581530db6156a9ffc5ef04394f9e1928fe4a793038411553b181c6065c10b53ad901a10fa9cbc42f07d94e3e0ca81eca61b0104986538d81ce0c02705c40d1c154e1e0d0937d8bde086a9b7c5bb09ed4d6e0bf855aa673061499853378ba6516a337c4710cdd4cc6237855aa61f0c9417052ed8e161c5432252e186024aa63ee880289030cdc24052a7881a1102951c41f271d206625b8818a52b132c95443e3895e0f8a93ec1f928f1498e1fb9480a4ab12b492a520f801e483a6d9c6f11b6534de2ee8d36889f10ac22752518ce64b6a925c3132945491e218942aa47b14c4a2752098be2519a900c5f5272d47b620693b0a3cb0fec9c651d78cbe4cda19ac23506690a8e11982a28f0308cc3c04d978bea365a6c0c4211b0132f62018cbc95d3019c57451c3806a4ce28ccc5cf27cd38de257923c9c57018c9ad4e11881e4dba705c5dd270d380e33082549bfb10ac448424983f20922368c409041d0d9e1b386d09bf30124987485d80e621726fac049241137c621691bd24fa1d7a6f0c427222622646f04de9885651a26f0c5f51b2e086c37a81950af5376e9ff82be9b8717ec3094dbd8882084405191849b670cdc9004dad8ed60fdc2e587411b4f17d4446889722262264406821d28520bc48d44d97884e1d326c9c4030ba61ee44478203275a44aa6c5c5cf02ba100c1014d818bda4df26bec5f908621d7a6acc3f3063210e26a2c5d128b534ee2fa91131132086c1c0874c9a6f0614694c6f10ab13486068941e9a2b034ca294d11885e0cdc0d68d098e220e8a2d1c8990e9e1d2c2d183850fe933f61d883be99eb08749ae811c82cf0284017816699e717bc0cc821a889f0c742274ceba3321d3266ec60108661d7a66cc5a90b66332e37893c8998306b4217839e997b174c1024ca98e1e1cb2652c04708da4f62650c5df042132763869246993310cc9534c91879610541c9843899131054185829908720f341c9c37705f50e461c983c707211b460a486d09033193440c923c95d313046d44ad3899249ba51bc063028e079c0e54a0580ca4bb24a4c6890d851f3e667810319f11e5e03480fe8cf735bc24b8d748c3728dc52a43e7803a47b21f1c1df0f9d0f561ea8a0b02ba287a1eac16302be28121bac6890d8900ae6c0802b06ea3224a488cf31bc10dd632d8375046e0b6c1f3801d07c61a049258963192a0f546f4828d1c050f564b1837505b632541f383d500e619ec035850d0c3519ee6ed828d1be9186e684828d1a090f8e1f1896306ea0b6c64a83e700de0f521f1c3e312c6325434283d487c7258c64a83dd07c60e8c13283d587aa36f46d943d584ee09ec6ea42db8082)))) (q (q (ReplayFast.packedGroup 6 0x1d943b895631811391618894ab1c8a3cac1498f309b6b018c0e24d699bae36d413d8ca2915f13bc457840b0892319a659d5611d3122beaaa95912b325414205844d066e102c3ab88af07461a3c3858725236a01941f38b571ad23252457c3370472102c080806f236646d407d88af2b0e486416494ab196522be31b83370816069c457921904960b4416480291bca566a457c40b03ce0dac12582d1059222bc014959b87da17040565555ab32541408083372aaa0e8c11295738d1e01ac8da555583f60cdc20581ad037a55548d9921905920fb464b8d6b052635faa82d599285a55cc1328685293e5414a558e4105263c4a659ccb319f60fb2ab9d5732b335644ace95990816113419b83a10e2e0e7c20587250e42566c1b78e2b1a3147fe03091fea45b48b40318094ab071074a558b971b46560c3e44c0997ce30246088b6f1ccb17bc2138d8103425402731ce63050e09ec7d44e639cca09bc731559fab3e09f413d8e70ab3f3f241498e64ab3b07ecacc959b88160cdc5ab83a10eae1c5438594d6ab3356446278c0f04b6505c3b886c71f961b0464155978e763aba3d9c4030f6644eaacac36307d9564e3f787b6a4f7018493d559182020c92aaac40b00c6555404a558f82a607baac6d07d1d320a1c81f558b85123ea2ac4d0ff1979561e20593052aab092caaa55859b262272659ccb319f1560e3f0955cab030cdcabfc711074155f603181ca9667100c599557b80de217aabcd3c5287a1d72abbc42b089153de30094f6aaeb01948c75573a34e50b40378224aae34444a1444ef886e13ba9f3c71119b945562a090b889df13bc3b4831b0e8e1ddc08093e689df0c6c080826b068a13bc04e832522aa2bd2ab7c31b1fa55576360955caadb1c5c0e083a2aad7065c1c75569832a08a2ab3c3f70836559aa44c5dd2911559e3b4843f100622649c855658bea471aab1d43d1026469c037857caac33a241398eccaabf147408e555d81ce0c0aaadc415076610f29e7c5db279d55662ed9118aaaf0bec1e5838aaaab00e41b552d38c0210cc96955538672051c1b5512f8c02473466e822904561aec37a819501c244baaa8c3f70e81553e38e8762aa9b17c43a6554b878610e2aa4c1af03d9551e378817f06e1551691f9496aa874e3421c5505820254129c8c5f127215506030806903d554fe8899516aa7b50ac452553b836612142be5539863254de21f9535900654868899496aa2f1064a4b5501a222086a9b5cd9726d6086aa68c5ab0b7613faa5cc7b906324f7e402843ea5ef08f4a6a52678836499a89ad157197932260ca83a28e9716a49ef426b820209ac3bb84530636526c3a58c0e9667223c3dc840b0ba6364c65e874307c24bda3a5c26b08a60c6c1fb8c89083610fc402888f08161ddc3a5941f226a3f9416885c72a0251623a5cc89083609ac229831b07ee10fc402877702021d2ca5c840b1b262ccc19294d0a9730fdc20d843f100a223c3dc840b07c22d542e98cbd25ee1d0a644c26b19052d5e39c82a707d91d5e205824d0dde0db23a5c4170626102c19b83f7087e200c40291131132364c5ab874b0eae32223a5c337085e06b43a583a2870707dc88987dd07061fd2a59c5f5296550862d182fca52f10e43c7c78f0239499e44688971a7650aa644cda316012d0e0d592969013018404c474b8dea1b043a5426b863609ac4048b430eca303c5ea87110a9e0a6466e86bb172e52aca094b43866e10c418d873507ee53eca72843f1006201488987d9111e2d0c0fc840d02ee47b41f6836b0db60a5c11f87410b8e167c10980af172e0afc10e80e317452d0e40287b92a192026080826b06460c6c1fb94b91012303c6278b9717aa52ac0fb8299168654340bb8c890f8a1f7c933870f2a2d322620687d90fa60ca4a104b4387ee1edc3dc90ff0fba2014644480984d62d0c3b2880923992d0e97f810104d60c8c1a2874709de2d0aa86cbd5266e2d525a1d4b906360fdc21f88050f722d0c080852d0a3a3f62135c10104d65434a55810106365434a728337248e10c4a9087650a9e303c5cb8c7f0e221aeca8783a10f9209643f08302aa43539420583f7087e200c4029113111e364c5a7817723da5484a804b4f969e2c7206ec0dd04154bde05786ad22651d5e58080e3163909ae080826b068a1d1c277810101f652ac2968f110a3a31ca135c26b0866180497b875684d7523c219860104d61d5e080831b064a1d5a6cfc33b1b3d54ce12686ef06e1543620583372a1954c636d91eca8430dac2ef823f2842084a8a1d1430f9154be2f981a117872f0c23f85a50ad92f4628e884896bf2d7c5a7950f266e2f425afcb5f266e2c02a96cba3266e2c72a95c1a5277d2f0e28e847f0a212d0e5a19337178554a607d8f08aa4f445410d54efa9de10e25a7cb012a1e2d3aa92c1f303da018c04c55238a624882a90c5c701ba084aa8fc3290fe954762778c66aa37108c10e5519911e1d0aa8bc41d01c6085c17d838906fa4272a8ac5d30806541c101551385f60f2c1ca5511849605ec1b84f2b9e5650b4835550f81c6108c9ff550d88621cd40fd8cc1035a0fb464c82a500d603e2a85cf0b285a3f02a84c25b1f81541e8ab912a858b02dc99b82c50fb61ef2a82c0fb29563c2aa81d4ff283d540636d8740a9ff08ac05194a6a9fb01bc8da54fb8c02) (q (ReplayFast.packedGroup 6 0x4432b02c4032c09586e29a853306850d1e3db87bd0fea1f6c1a356198742096417e434787960d1c15f5259835a4962b0bc4210dfe47e46c0478782aa05843c355afa8da06b4ad78cc0ac2b109ca4b56138cce5832020c0411c05584699b87bd0fb61edc88980b708065842b07c0e52c1e2f52b08c2bf0792525c5cb560fa66e1edc8898da31905583601d825486071aec2a742ff86060f2417f560b8e2e06d438294870af95826ae385bb2395581e36d872cac0b1ee4447913b2c070d5c8955601a8fa203aa1cc163287151f6a3e8438abff0d6489555fd8dda1ccaafdc3fb0ba2058c10155f98ba6058c9f955f7882a10f29c3c41f270d57d60d28342abe71a0438f55f187fa57c499b42c3816e0b0c99b531580924c52af8c15b06b71eec3f6835aa78f06842f7838f278e086a61fc06101f1308e6118c19076e30fa611c3ad0762308aaf7d16506bd57b689585d3112a43fc8f255eb8022006404a55e9822e30e2af3c6ed0c8954b62e984032a5a32f2ad0d5a11fd957962da84f8abc7118c22e8554abc316d411555df8dea0e3aaeec4ed1fcd576e0858e66abb300340c555d786de01141b655d58046005406f55d38bea109c10d4d3b884e34eaae8c0372581368e2138da28abb176c27f85bb0ab9573eade803b06d5470e24991c2a9b310f488a956495bb536461f83b515b93a6613e8e98ab9b32fc39d8cb6ab97120c26955c98a62571e2379180ab8b1ddc84f55c38cc61ae2ae0d53d0e9d56fe9e3838aa72b50a421385f5272956f61b5950704a556ee03091f0ab6f199c35c55b58dfe1d42ad9c531191b176c64655b1837a06dc014556d883e525aa8fc4210bea365c1c3821aa98f00fc0208370a98b0c5c5ea51a38bb6468aa56c43329fd511e00680f8a68702a49a14bd78a721712277c3f3087d045ea638735022e10340fc84ef0c0210cc8a59587288e0922277c10109de2f5c1918c0f2b6252b2124ce0b081a07e42ef92ff0492483ca624bd7a98e1dc45eb54c797ae1d9460795b52412320aa62d4c7254d524e217956ca88f07e42ef913ea6d71bc42ee94c49a0b17d4213911311324daa5ebcbd7288e13bc5de949302020c8ca8e8d052399547608094aca81b10c4a06550786d619ac1b75493a88e319a9cbc337272d2f5e2779447177a04045eb4bbda9262ef45f954c5830a4462a23c09f020213bc19043cd8f960f3288fc5f1223d50864518750a7df53141f64bbd86260c345de4fe1883610fa162c259074108fe21287dd2841045e5aa823f181e040421b84ef2926045c2e983231fc256d4162873b22014ef620d8769087d08fe11f8c6684bf098412f93ee97a301a40e2423f981e101408b84ef17a20cdc1b6836f047e054cad8840322761ef43ed8bd5016e4ec614c82be98af1dc49f34bd1981e101408b95b5053202dc1ff84ef2b6207d499b87b70f7a1f6c15f823f189e0db420e951e963b17fc1164383885a09ae3b89416822f2d541c184ef020209ac08b8323181e56c47e98b1d1e122f5405b8edf240e00fc01b8f471cce077457a4b5fa27210fa58ec0e101c64b545cb411787061b6c2778b5f163a2f4408b4bd786461ddc2298fe4822f320c05b83ff266e109414c830d0f6e1ef43ee87a30fb60bec08b8271057d2f4627786db0706039c58ecbf3163a1da46084b5f977a2e8c5eb83f52926105c3b4843f169f44e4895426b89de0d14080826b17e62ef42e99337061a1edc3ee8b4f2a3a315c0738bd0969f2ef45f9830d0532109407394468897176c27b438396aa0e0c21595b509de101436d81012a0e1d94190844a961f17fc0e0822c87070e0c20286db277a56cc216844d0eca2e5c5a7842301c613bc5558b0f2256223444a911321fe4ec410b8b5f176e065438e9332ab6756cc9dec4050db613bc58e8765277a11321c1c405070610ac22695b50eca56daadcd0ff114556de36d8b4faa0e2d521c1cc0f2b6610b4ada8b97181e56cc21180e3053213bcad88383066e491cadb8b4f0f921f84ac0825905f556de99b87b72226543c63f438389de56c45aa84010846038c14c93370f6e0e0c62755b589de2f52ad9c4ef17aa2e645cb8b55266e1edc88994b3190556c61868bd4aa0f541c99b43938f8a1f243e987e107254ef621493bcab2310ac885552d8f82564258ecb1d2a0e54b2ad7d57307452e662118425173156b67468e7b05123a4a9decbe716de4ef4a9655ab8b7a16bc2ab42c38f7a1f6c16155a38fb60afaacfd59f1cd23f0413f8fecaa8b450421e411b81ce046a9dec41f2a89410e2e895a2a06b0c6c6334e7d9cfa410c9de8ea29cfb39f413f828b206920a62f88828ab53107c67a486790da219aad3c5031fd156962e883f52b47057410155a184e63f029c4d389089539f673e82731d155676215844c98130a34148827720f122be07d8efc89df13bc4578c09085a319aac1c6c11e2930262778c0918cd52ee201913a981322bc21494bb2b0610aca4f8c09013d1ba629b87090dd25372a5dc8af0852313cac194bb181d560e4578429189e22bc21583071906303c12d9582aa03109c2fa95012851566e7e8837f1fed566619b839eab1302bcac45591912e1d12ac3c22900d208aaab0c5b3045155567df8f0905f23f7aa82c03701293cc67228ca7051e32d2722cca31bae0a4c6f14c0984b20994a1686851c8a) (ReplayFast.packedGroup 6 0x3902aedcf092bb63f62ad6c41929cd4b7e01d8808a0f31cd419b92dea077079c1144e839d06411c81d8273051656b2823ce83052609f4ad6503b9cfe09fc81b4e839d0640ec13782872b5940ee83c82711d553a0e823903b04f63a0ab47d68f1dca043c737568f8226045471f54b79fb252dc7335071ad1e41ac83882931d155a3eb478ea304fa3a6ab47c27f04f64262b46c33902d60542b45c1af0af1290e1378faa947f28fc52154d5a29653541f6568985e20bb47e54b9f90561822521ca43173e0c5c5294a3f863628fa5afc3f716be5542b43d68906365a1ab44ca2f061e28d2b43c31116cd5a160698ca096b75a145ad831314595a161858319145d5a0e2f484192d0318243e1821cacff0ec45b2567d99ca08729d5c41d2755528e2d58150947f528c18a8a3eacf73a6c0ef8f5e94f3164453c54a1802e5282521c3110612290ab3cc5dd1c2159deafd923f270d59d600c800d0321547621181f72a39579e37395e6ace70f3c3af566b861259aab38c2e3008a4ee2b35c29905f959666fc940f2c23485c27d5601a30607caab5c3bb15e9547688987ef0fea085c179838aa76f45443a150358656598a56ecadd057e40d2994c41f2ad548f62ee923c81eb596407a8644a5d301a40e34b8580de463a56ecb8515ba547212bcdf504ae199c27b4bd187320fb25c2c2bf02020c8c8828b84977b478c5e842bf970a0afc20493b695bb0afc39a8b850c0227ec219822925aa07e456e8bbd081a05dca0f914b01462d0c01b81f2977b2e1415f873519ba47342198601177a4ba411483992c020fbc9f381950dea40d4994560183f20fb43548e1e95bb0afc9f38b85177a4ba481a8add1fa5543614c934e977b04045de8324a957035c0ba820aa3fb10cc9f3945503950e661cc91fca653313c6338c3918471054b004bbdacc22e16a55950d2c222ef481a8117057e04047e98c230e22153c9948b851f56198412a800f001a036c01d80f72bd33b7c73381031e112e1681a826f1f7e4d2c7848b85076e57a2994cfd30e563f6c14982891cce4ca47d55611857e52ac9f38117184640d4a868fd2a88f003ca2355f180760252ad1c26f1f6503d61f3802301e95436080832529570afc5de8407276d47f60a686d4977b2f54a868bbd23fa2d5408b9611048230e28fec2bf239a3374a8694ab022e10cc30081fb0e6a4b5489382292686069420891fc8dab1b541a153c7883e4f1aa86c101298b0c8404f54ab822e2bd461c83bb298a2d5457a8c3917aa54343ed84032be202dc3de83cb2b454bc68d3949f00de07a2580c1f503ee2c0292ec5df02ea59aa892d1251b0144e61fb83ab233244e48ee511da23a0bfa89dc6f127451cfe0d9806103e111462ff925c868f07d41a392f1040d0afe15f8c8281bb103c06e42bf822e30e415f91050e7e40d4228811718ce2d5420d83f1087e0edc2e99157100a31ec3dc888f227632f43a187412bfe054c05786ad0db6157423c847704aa413a228c4512955583e1398ec8ab6b1084ada550b81c633d2a59c42529655426203935ea9571cfc633549b875a5422a12c5ff245d1cfe15f8407181e4d7c62783ad04b61134a85842b29550afe15f94c50e7e040421b949a9bb74dc4a0792171bea4db42ae473f88a20afe15f95e886c309047de42bf857e1cfc1b08c668fb709045ea436197aa045c1208361015e45b239fc2bf022e2d545ea80b704820d8677692171f790afe08b82bf18710b0e38b81c6857f0afc6339405189e0cac080832125d21cfa15fd4c5022e2d5461c8bd507f6090415f950d189e0b0c3dd832b075a1ceca1242bf822e30e45ea824116aa02dc1fd94c52a1a0b0c3de87bb0e761f6c3f682bf1bb60f2c1dd836115ea054c0f681ad2c1e2e5ab37c32b2bdd59b602282dcacd703641065669835a07b2b33c3f70e85599638485370aed0ba6174838aa3bf1a348ef54e98b6a53a2ab5c7c70fe655aab31c29907f21f4a974c40925d155ae19583af2ad52e661fe87448e7f045c5ea8c0f295630e45cb83f905322e646d181f707990d3e447873f05831f643e9834f05810b163e287c90fa61f8419482c505f55986204959ca97b0ee4a5e91e4acbf0eaca52565da4e216ecb27565b9f5a57feaff913aac030eacb00564f8bb613fcb2784fcabdf0fecaf795faacb3008400d80f4acaf007c00c80f8acab11e402556538e1e48bab28c7110ec5593e237852cac9b0ebc1c75377883a4dda1adc3fb02b60d6c8f2564b8e3a48ba8b2c3fb2bf64594a1c46d78dae14e41a15649a2265852a6cc42729b1591e19f83a086bb0cac1ae55c188365702b22c4c1012d14ee29d86d8a3f31084ada86ff033647e28fbc42123ee0e52b21d6370e9d5906296901aac7f58145aa563d8c7218fc361563b8dc6173c0af915eab6b17b4ada561da27644ac0a9961ca2af57ec8ab9198ac6f100cb1b5639877255148f25637913a2294b1ad605285558ce8d98730ac6310ac8bb561987960ca4b0c562fac5e320aaf7c1632bdd58be3608c0eac5b10ac8a7562b8336585ab14c88d0f6e0fec89d83512255589e37a83a08fcf50943f34b8581ca2e12a94c3232a51553e218954eac4b1a0c322562387a20e8a587c42f161d4bc61a9834925e20afa1a3c3f9068d0d361a682beac4310c4388961f8ee21d7ab0ec6db2231443621487710e22))) (q (ReplayFast.packedGroup 6 0x1a6c330865b0cbe39cc0418e5f20f60afcb7386e318590afe39286810e4618b4315869b0cc2196c32f80832dce30b4b7482bf0b06414463890d30e2e0eb46224e5f9ee233ac2a08ebd1cbe415482890dea0ab41a414390d29cbf4c0c757826f1d2e09a472f81db03e22b92828c5830ece5b9275ec541092e12bc76293031d5e09bc8c38e9699d733ac39d8ebd20aa0a1c85b4f71a11a14fc9fb92c11ee231cc5ea85932de207c4b7385751872414412093029ee3163c2c18b452dca1d9cb7391571859020e739865f0cb6198434d862b0c5a1c8c34087250dea3dc404190cf18da4b0463d85890b2a31dc575870f03e237a463e8195171a1d9c91450cfadc6027a675d0cf1d7d020e675855b207a054c04195470da24de415f85cb2b2e30b45a283fd04061eec3dc87ed109e5b849f286090bce178cb72cc750e1e31c29f2c3fd0e761d9c63a871127ca3112b70c5190895565e04181f10aea4144b708e60a0a312bc25190b3050e4142730ce61260609bcacb8eb2a6073a2439d8e869cc3398439d958d1d7e217424b8ec69cc33af474b849710ba3b12041d6e101065b947308af10b124c0a730ce610e763a1c757826f03b63a5c1348e5eadcb2b94638858b26074de415f4083a606020c03e8a7aa607285c0408ae499d731b437a96e9057e162463b87170e1e33aa7b8c65f0cb618ac31686810e4a3dc483d90dfadd20afa7b8c65f0cb61c947b8907badda5bba81ec5bb0b5a15527b8c69b00ee1c94831907b1ee240f283dcc0514fe0c44b7a5063ab3a3dc604f8e85880e0c82739c65f0cb6198434d862b0c5a1c8c34087251ce6027c183907b080e3a1403b959d207a5b9415f8f712de940f634d809d0cbe18b439186810e4a156c0be81e726065bcc9d785310b5215527b8ce850e4a1c8c34d86610cb6197c739903d20c63dc486f56f598da301453f8b8d0a42108c07185e919e95bce226935f085a1c7a81ec7250e461984b7386e3207955ae61d86e318f93a1639286610cb641ec2038e8526be50f2a62c5f7275d33ae6368a7f0a42172c63e8c490bce10843b38ceaa86b59d4a1a42bf857e2a1283dc7250e461a6c330865b0cbe39cca62503d8d3630b42c78c389d2b55ac61c4e73813e39cc74a96ed025613ea74ac1f104d23a167f78e851d5a09bc74a4fef9fde0a1c13d903c9fdf4124138907a9ce7027cb7192c12de23fbcb768e729fdf13ec0958e739ce6078c7f756f195d62bd42c78ae4addf13ec095809ea107417c841826f21855b8e2ed85550b76112c09784fea713176c2aa52c18a525b8a867d057050e42e2846c31d27113dc62a08543211a3dc401c92c0a11b433c137908caddb04c404f56eb90ba1c5c40952898a824a224a3c94725815ba6b7296e8abb30064aec56e9adc614a4190888aadcb175c20396e92dca11329c4c40727115b9621496e4add31b148df4e619cc2078c25790b89cc33afc759849703b63b1c2ba8e60adcf5adca0b56e5a6ea1c7ab71c5d7246a183ab70c5db2715417e82f849720ad11462158450adbf175488c56dd801e00340489600adb752ecb6cd23f04355b5e8f2923f19e558ae195962aa7470cdc9d156d5875610eab69c68309112886a398a20ada3173451456cf87f6080ab66c427043d57461278251001a18a48c7552b901a0efaa27c5dd289d4ce63789338a41f07e490754b1883e52c29c8c12b2ba14e060b6952aa63310949c84db3881a36ca948c5d51b85113e203844e8a770fec98c4341868214ea0abc45502ad1f5620e87d48b4710842d1527788424e0202cc05924ed36b6034929098ab10946d64ad9ad9a31542c88ad8ad9b16542c78adaad470fd4b5156cb8e2e15da6d3c4171b4d2fae20d8417082a2faab64c65f097611eab63c4010e815b161ff8204ad8706d493056afab7243e2a8cc3f72a31099e11c8266ad475514102506f82d641bab49c65f2d5d57a620c8cf2abb701bc902510f9b2632f41f0910ea3b710648ed551b81c6546a21ac43507d94c864278608891f01c42474ed3ad261822720c6910c8904362f487b70f72444c427821d021a182271fd5e91c7e39040878ed294f34c8453c4115abb65a8c72081151e214216145827121095b062f391c0ad7f0fd48e056bd8c52123ab5dc5bb0b5a1562b5cc575044d2e7e5cf88a299d733ac30456b787b20f3c1b6414b8296062a798c41b237139167988e44815302a41f656b580220ce40b995bca9131034a4452cf8a6a4b3a9cbc1fb272d5ace9a082d109f529e653c8a0ead6307142bc4f319e620a341488dfea9e753cc22050718f22368a604cc0920e15abe021847aad5b02bcb55c3f504094ef61fb93bca64316542c78a10a0df14e49904ea19d4209ec837568f8cbe11ea9e5c42127960e52a5bc41b16bd3aae503859114713a4eb4794b6981330247498279051e3a32749cc091d2609d475556a9881a4bdc1b7836d046e53cab53c5e90f220862067c0cf00514b3e19c92cea6430ce499056a5883210fab51d5db0212043473755a1ab423eb2b50d48f086615d411454af881652bab4fc1a903d95a761e78762a9bf00fca6f569b9f5a0af47f756998072537c04d4e3f8212041471f5553aaa60542b48cf0b1fd6041c7704ee5ad225a6477281031cdd5a66083810b1c7d5a5e033969580760262b49c7c304355a467888ed30222) (q (ReplayFast.packedGroup 6 0x82a826c41907e20cac21c951d100541262fa8425238a1b043e594209fdf10642f491c09f43039428f96829ee320147b4c7b9111e064c895426b886609aa763c42d2c3d21de2fd842b0451188698485650c421664372887710713af62058b570d89157e03180390abd3aee75d8ebd1d8d15ce2b993929d9f124c762c0351d7f1a0434e4e4f83c607847274e89ab1a09ec1378e889d7b12bc86d4ebb892e128c75f4eaf81a613ea756c4db09f93a5e03080969ce71c5c0e24e6185a237e2675c1d90aca16625cfc2d1263920d641a856c928f1074a86486f89961a723f4c67d23d51ece3928ff68f1300c4437926a8b2f0d647b442439f5a3f041388e68845f10cc1144187a9da43e2041c41b0bda51149de40358106198434d87230dea090c1b88153006a061c62c83bd07622b9462294590e2e1c445a28c7118ea1da420d85ed0e9a1cf444e4187806a090c39287230cc2197c041822f0fd2061c1de83b10f66251c2c4859715d64de457a45978e4a1c8c32d865f0cc2020c11782430fd200d43c48187077a0ec43d989470b120dc4aa381e70b2e31ea4a3cc772a8e2bc23d9c585189a1c443d98c80830f437c0c347e98e4a1c8c330865f01061a6c32d8243006a08bc3c494e106e218c431787170e1e1fa40c3858f0b26319c56f85f703ce184c30b85ab0b5a15e4033932f15d202b4b4c47e98762314c3d9c76920091e266759053050e3aea117c0350cc21c8c12183710e4a1a6c32d865f045e129c24b84af0a821e247628ecf1d0e3984137871710263a5a3c4c78900ca019c840826f20b51e2601c80992336416c8728281026242a239ec7b92975191e2eb93f48b2f1c8c33096b70cbe196c34d862d0d021c942eb92c127ea4dd44a395990e3d15d62eb9374845f129c24b84af0cc2020c1218035030e0ec42ba8c492a8e08ba2bac7250e461a6c3308083048600d40c383bd06e21c5c388833706da15d42cb876918fa551c57c45978cbe198482f90e721063b1c1408065007255ac856422f877a2b5a0c3cc5f2a8e2b7c1da8c410e2e16346324035830e1c94391865f0d36020c62c803518da08bc8288c73045e1da463a838d8bf20d7e2eb8612845f455486941878e461c9434d865f0d02061c85a907a830f42e424b84af20a900d632f8243030e1c8c3308371030a551c29f87250d36054c1a2864706be42dc82690d30ed200d424b84af217e165c7574035806a0fdc5a2839d18ea206c38894bb0f1231143dc822f082a201418a843886bf197c12181870e4619841b881852a8e1c9432d869b02a61a047b8835f0e761da485a96e5071a2b945a28711188a066c7d087b304d23fba1afc3f706e2054c39e8b4506be57dc8a094ba86bf0d7c622871718e11cf624b84af21863acc2cbc06701350d7e1af838d0e2231142c68ad6871b31d42c68af886bf158431686f50e8e106c2f6871f27d60cdc452875706da20342ba843b21860c5424b8bc484871c94391865f0106090c612838d0e7a165c1af473d8ab6054c37a83bd07622b2460d81790e2e1c445958c3518761da42f693eb113a1ee487c93791871165e391865f071a40f434d8243185a1c9432d8f71216a129c24b84af2196430c7598ae90bb613fa1c6c24301063094392869b0cb6197c6178597071a15047b8438d985e0e3461645978d36090c6168083184a0d7c1c6c3b118361c5c2c28c3486bf1a6c121908d1859090e39287230d36198432d865f0106191c37a83fd1d5a31641db824318da1b8c85b904d21a6150c3b48c752dca1c443878c45082a0cac1af87e90fde203c1c6856504e242fc42a8e7284870edc1fe86f50a7e156c0a98597216e413486982430eda1da41ce8c752dca205c3889197188a1674195819b06be50fc4074597a07a14fc1db905720921cf439d96e1209e090c8f08817232e3af437a96e50b2e179c5cf93ea9d7b156c0a98ebd0b16178c5728179168a517487c5049876e43443b68ebda6f231ca756c7250e461a6c330865b0cbe020c75e855b20d24c0c82b906527ca41242538497095e090486390bd1d5a2efc0338ae90072433aab5c1310131419639286610cb6197c34d90570d021cec83287250e46020c1d6835518821c5c82f50579ee20d5482b873b20a54c0e98193e5875a310438b8c650b124de46335303a07a42dc24b84af0bb6112c85f8eaf15d213fa834c7230cbe0edc83d87250cb61a6c32f83b70d0242d483450cf813204c417050b58cb61a6c32f86810e7642d424b84af217a12347565069a1724344832c497095e41a282fc65f0cb6198482b905f20ca12bc42a9302a11b197c391907ba16e125c257907a9d7b1c94391869b0cb6197c04186811d7a423462f86e3219e0eb4620871721bf161463250cf892e12bc85f848d1ce5423639287230cb6197c041869b1d7a1a041db8497095e41ec83490d1217a3ab43b488550e1e55aa83dc7230d361a0485f848d1d5d41a639d90559d6612348614ebd9d7a317c1db90b71ee342e439d90b49d7b1b8c85b8585076e0eb4632871718813a963b58c3a8fb71f6c61c4575879e0f442ba885d073d39ce75285411d5d251e134894703e1397e1378e90857f14b486540838cbe196c330869b0c5618b439186810e4a39cc0418e5f20f60afc39286810c5a18ac32d865f0106163c86f42bf8e4a1a04391862d0c56) (ReplayFast.packedGroup 6 0x38ec6a9826921a50a4633a80fd00ae2064655827f052236ec6ec89d9211a385c70a925110c62074922805d1c3209a46a74819992619d402680fd1031333665b82911bcd20667228ca7211a333440c8e06999b17042d78ccc992719d402680fd00ae17042d7829304fa391464f908d19263336335930d09fd324e6558cbf0a82331464982690e5d03f60268057007633a4335934504a635fc07e864d1a0634d413e828f1a5e34c484692b505a234fc6a08ccd24a200c497d40fd80ae013401d8ce90cd635fc33a82531be6337c13e86ad1b7604b495a93051c2e4944431881d00ba14346a780fd1a1d340e02b804d1afe19d49474ce9809a35fc6748cf79ac209f46b540018ac600043c14ce9940a01343974cdf9be6385414790d0998b076c9844c8f8d1e322e13d8dc494a357ac0c747898f1233a24ecc7390e6a4a023d5ce01052632da310c131013915ae501876729ad01362b5804d0cc21ce439b82370d3219142db847d0b7a1bd42bb949c809b29442b5804d0cc2015c39c8737046e1a6432280151c0618846ec828d1be518861a2807713b21c8c31082690f5635a2310cc8b051a37b46a481e30caa15043104c8b9c0e353432a854103b218824eccdef051a38222b5c04d0ad6294402b929d17fa01dc53d83111ad115ae2b5812913b20132635c6c118e927666b3929b0f5709dc6b0456b8cc249b42c0404d8cc215ac265926d009a049c2c0cd870a1a33ea026c56b0076132c026456b8ad6423439c87350b02149c92486610e721cdc11b8cbb0a1a322c34c94b48b03328c330805724da4a7465d90ad193d15ae2b587ab196d15ae01d84cb26ae04b4026d2df013a0264026806303a216dc23e866124da015c2de8ec5253a14b42c08a510c0615ac9628dee825b0fa41eb812c8f5732ac32987ab13b2330c39295cd1989276665f8cab0cc211f402b87390e6e16dc2d785bd046e1bd42aa85770a82158c63589d90d3219123d5ccab00ae4d146478723194e330c2b1935880af015c3d58d770946325a528c5c10b5e42345cf84fe871317042d784f905b613da126c5af0b7a34a202bc7ab0076015c7019315049a416c710412d825a04c4171424d8f56015c98a803b1c06093424c8d7e849b416c70940578f56015c12680610e6a1b1c1c48e1d1a26141c71243898e6a1b1c1c48d170753140c68f43898e6a1b1c28685051c6109363d5849307d20f5c126809d025a04c46bb8389093235c466f8df887131eac02b806100ca018c1268493013a04b40988d7707d200741eb83891aa64d5c17184eb092e353a1c4cd770e721cdc11b83891b8a340c33086450cfe14346e643899aee0f7c39c87370b6e0f942de82370712346c68386610c8a1a0433f83a90b02348c6fd8d1e871335dc39c8737046e35fc33086450cfe14346c3424d87be015c03085b700c608b4032801d0f561ce439b83e5046e021c1268d131b7e35446aa8e210cc233dc3228ddd0d020bb41d48e29071229440728b649aab015c3d580651b7e09f46aa424d894209326aac7ab20d109361268cf780ae021c24983d707be14b4a198324849b015c03085b700c601943d585bd049a35fc340867f0b0215ac6f5850d1a0d15ae1ef83e5075215ac6aa850d19ed15ae2b58d0304ea342a2b5cda91b7237446e6856b07020bc45f24da98a1a09d4702424d87be015c043801d0e721cdc11b86450cc209346f1910b147d015e3d5849300ae1174317863720b61a7471084971c25015e249803b01320fa42e080571c1e36a409380ac80af00ec249809b03a202643d583e907ae0f942de8237005204fc7168e0f1b52049c71983452d3205440d395cf05c64bc427590e71b7e338c6898e0d1a7208c402b8455217d439e24b8dbb1bb209d46f94e0f892600ec04d87ab0b5e16f47079315219f332c9a04e2d8b8216bc8734e0f9c1e129c24b8e1c9c1f383424e8e0e8f57124c2e085af1c5a433cb4b87ab21cf4cb4098812b09f91eae2498e2d219e00ec033809b2d2e117c1f485c1046e1eac5748127015a00a4719906f255538ce1f483d7049e095433382e28f57439471990e508be1ce42e083eb0b6e16bc11b866d20ae39048ef868909661eaa872d0bd1afd437e85e82370cda39046e282771bc5436e2e085af1972398427e4e2d896e42f47168e13046e19b472090d39b8a09ec6ff50d1a11a3762867ce2d195608dc3368e41193e42f465a90cb84fa329a716c4ad1c59431e22f83e90b820f5c11b969715d2026c09880ad05c600a4837824e9c5b42f424984af196a019c99190bd095e32d4249806700765a5c22f82371c8209546e290c3094e38b2861c231068a026c0e8845507d21704093812d1a3633a4056805700525a6409f8d3d217f150c0b350bd846e198485c4e418e721cdc22f8e40a1731ce439b845f2c4942de018846aa16b09f46e450ad85de2ff2846c739211942a639c87351291423616995b6a1071da40414dfb871215ac6fd50818712353283dd07b1956128c706507b892e12bc6575069894237da719c4ad0966383a6fdc2ef17c937063bb872a8f570f7c1f283a11c66377c6e08dfb1c620dfc3d550658e2615da82fc0fb0159416e25084ad1c1916660f0859880bf37dc02f8db8a0af1ce439b823708ba19b432244678a82119a82ac5252681414e0329694a0a31dac9f5504f8812))))) (q (q (q (ReplayFast.packedGroup 6 0x431414090ae80a7132432f926c809b03f46bd805309d60132029c12d00a6017c0268df9055a19b422e80570e721cdc3d5829304fa192464f91e7021e32ea096c04d262a37e42d785bd098e13ac09690cf0139014e0268053268213146bf4053809a4c54378805280bf0134029934520ae015c69a824d194e07bc0ef8dff217a1a0434284c513b2382402f93410a7e1e0a126c04d20ae19c46fc804900ae131c275812d013a5a5c04c934103a237dc031853f261235320f7c04d262a014c0f78df709721bc49a041ef809a329c336845d00ae1ce439b81ef1c124914411886904fe13ac6dc87ab23ce494470241ef809a0ea482b4053809a415c0299341098e13140f78dff196a093464541ef809a014c9a084c5098e415c0f78ca704fa327c126c68f0e5d07be026905700a64d04262829307521cba029c04d20ae4c541a280570a7e07bc26384c5097209e46538dff1c0e37dc3258053049a0ea47044279809a07bc26284c720ae09e43478d7f0526204213cc04d03de13143c441ef809a4c541eb83e506de05fc82b8df907d213ac27682e30c4209e40f7857f235e01346fc84eb07d20f5c27682e30c420a4c02690570d1e204613e8c9e8aff0f5c1f2836f02fe18840f78ca7235e0ea6347827f1b7109e6026931507ae0f941b7817f1bf213ac1f484ed05c6188429f90570ce2015c85e867f0d021a1413c8ca71bee38047028e091b72115c34f92450462207c70386510d96216a13cc3e507be1a0434283a104f216dc2de8577193e330c657837f0ac6310a13cc6850d02276413d80531ba2078c3c141ef9bfe32d464791ae82a3219c92840fd81fa0544026905704f21a3c1d48cb903dd09e613c80fd0d2a1e2402644678806451468043a99b9209f47004291897a4aaa13cc04d0cda0a4407e851921b61ce422e873723ce09e46f5828f1c0909e6026866d04f215fc07e851921b6140c4088ddc871337742b18dee8523013428c90db03de03f2126c6cb247647cc37240fd84f2013407e84c91afd03f613c90e5009a415c98a804900ae0f7c1f2934101fa38846fb86810d0a38a41d08dbf06fe311207ec24d02fe026c03080fd075109e6148804d0cda08dc1c48467195e42f413c446787120a44026846721be37741468df688cf20641c4c29102a2013433682371972388c70090bd1c8242d471a42918a32013486d804d20ae0a443428e448523013482b82910712378c33f82668713013482b829108ce1cd436382770711119e65a867f15d10e262818dcc85231a5414890cb193d0546026866d046e0e242338c8702a209e452a8cae84f3328c65a8e4104f129562338389190e054465a8ca314aa09e613c8c9e94ab0e240a8804d0cda117439c873723ce2ba20a8c0fd009a37e435683e907ae119c1718a550752013498a804908ba0f942de823702a129560268df90d5a0fa41eb846705c6324c52a8e24992701346fc84bd01aa5a5a52ac4670d5a01346fc83e907ae0b8c0268a55097a4c54024845d07ca16f411b85071a260546030811f014647c404a91a51686537c0a84a55809a37e406a969714a9321e0268df90d5a0fa41eb846705c60e2482b9315217a19fc64384c92682035404e817f04990ea628283a8990f32bc574c50319751e268d7931487cf56e498c438980ee146402690570712119c86f83e70cfe1a143c48ae904ee140c6ee4ae98a0636fa3c4cdeb04ee3732233c04d0a32436a1f3c04d21b639121c4c695009a0e247308290871316bc2e085190d5a13f2148c0771c89099e2818dea809b013428c8388821f49444339252809b013402b8d7b021e1ab4148826707ce38847098cb50ca6324c5748789190d0f9e33090bd195e132c9ab926d025a29547124267852201342338e21009a333434c804d1bee08dc39b87390cc2191400a802700460f9c026827b04ce36fa666d1b713b337dc342827b1b7d119e85e8d7f05230a446bd846713b129160318a4493b301346668e251bee09f44ec4ccd990e42a465d4c8789824a146c3446788ce321a4ecc9d91b7d321e02682931bed119e14890a905263812148cd7b0d2a0a446668e451af60a446668673021e119c643917319be0a4c6f98e070d924d1469a4cdf9af6043c1488673199a119c6439173052638dc6f94c878ce6192402b92d888cf043c324805725b232ac087864900ae45cc85b8c87261a19ac2338cbe999b043c324804d00ae324c706925110ca45cc3648d39268a119c7134a558076015c2db83df20a6202404c8dbf1a26018c17c8a55045a03945b44c9387c6359a148cd7b021e1ab41488c930076019c2609697024e04b486396bd04a5324e18388198d2a3912148c04d1aed043e02682911c4642346ee810f1c4220461478df6821f42346ee82db19c6199c39c8737046e2044657810f04ee36fc342929d0c8a205e29388ca9023377402b84cb252a49b46df90ad1c490a4611b845f217a0a447098e350cce42347208de31b8a09dc65a803b00ce1304b4b90c304a90a46148908d0f560f8e26081312d2d0a4611b81ef1c82199c8c384c1199907be6b382791ac103f639a86c6809b0e24026847d00ae03f426882911c2632d40298811268a56ac69e83e303be150c0f787831bfe38ec13d82691b89204602682911c2603f465a80571c72150471b8811102e20748cb924519d6) (ReplayFast.packedGroup 6 0x205c08080b72baa3b6a483c771085a4fec49048ad8c5e00541a282550a8e3ef412089068ad722b42b58767102115ae03d89250ad6151a456c62f116e0d1422f864108ba118ca2786f3115a279c37185831fe627cc1d696c3135122b645b846308ba513c03d856b0bce243c48c88b708c61174a2785cb07fa1d0444a882b188618246f493f71159246637189e0921f310c21385e708be243c88988990436365c0ca86f50af9243e446919913c122de45b854712424bfc4c748e39cc6090a45bc86700f61d9447187671382263c45b8a029207147c46548e38eca26e44c3856b116f10b4a0b486780f618f431b862f0c8222dc4818866916f263c03d863d0c6e18bc32088e3120622da471c07b0c7a18dc317864111c6240e3b694d691c70fdc2a388e3076e57dc21e948d121e106c48194fb1249245e4479198916f0fdc43388e3122e22dc22e8463289e310a48bc07b130e0edcafb843d291a267c20d893d29f627f2471c86700f611742318805111e20444718987289e46644ed48e39022201444788b708c6172caa886db2442310a433c8b70a8e01ec22e92ff123624642e58867100a223caa886db0b064d6c48b486787ee219c458c3b12bed219e2a389a510ce4ef44908337068a10dc03d8015081a05dc8f695bd2cd21b6c69088e32d0e315418d88b090cf324c31b801d10ce27548da892e90cf151c433809328762482433c4370c6e00748da892f10ce25c2497c4312b0122de1fb854708be1574b618995121e26a420d892f1a3610fc1db8315063625d44a68d21116d24be22f96c308c61174487944f133601ec4cf8803100a24bc447919912e9265622f96c30aba0fdc2a3862f002a117423189cb0b9634c4492944f13ce0ec4afb8805111e55448cc86db1a4626524e5c3f70a8e01ec649845d08c6272c48d944f29a6276cafb8805111e46644c388e3012650ea698c3b10bce172c20a83f708be118422e84632bee498c401880b0d5a226441590510c121bd428c85770b5213da694c7770e59348e0bb945901ba094a497c8992226117cb61855d121e26a40bb85e720a2552437a892f0afa065487b4d1babee10f420d89a8990f179c82847cf81ca3c5233dd1630f9e325203dc67b00f51b0e29588868cf7175c2fc86130eca19ea03dc67b140618f431b86c30eca346c64989d10c2e14ac46584cb190e346c3018c9308be117473a8fff201a01ec03e807925124b1481587232059347e2fb85769a37324c4e8845f08ba14942664d0f9926274266fc5f70af133362159346998717643094c9399be330c68d8ccd08be324c6874ccd88ba125c6664d1b8c6e18bc4374d178b521102689c9c10ed6280a687c45f08ba3fe2681c5fd0b8915ae31e86370c5e19042b54ce98ece280a2aec5fd0ab9330e22e8cc30946338e24b8e6a9987117c736845d08be12bc7fc4ae98bd2107c76949d988be118cb6548118a8e248233dc5470cf61764490467b95d2151c30b867b1022330c4ec8ce90c7a18dc22f845d0c2247d426686c30bee1c946718d031a0f140c8164ce38c7a18dc361845f201a141c7878ce31241340e28285031e2a338c2b1891899d3117c22e90070c2213342fb8725293a4062671c45d08be13342678027003a005401180f70126047c42587272bc52ba65748cc38cf62742574c5470cf6204431e8637124217644ec8a030d862ba46c38c878d8225b2574c63d0c6e2764361852b08be007423084630046330c2e29011205e17ec28680f71e3120460fc89130a4a490a33dc45f08ba2044643867b15d1321e22f8d770932321c6bf4ae995d2330c66fc45f190e07ba661c46108c6182c30685c495d3204422f849720212046408845f08ba2ba22a3c54708be11746438cc31ff233362508ffc9987151c24b854708be321c649c4ad2011321e24986370c5e1a72574c49d1ff1233e11982350fa5219e46794811389151e2a38867190d21ce7a781e11fd5219e43389d08f570cdc6c9455d88be118c43945478f56174c2218ae908ba213c3dc888f0a8e52ec65e912b1a02054c05786db0d5a15744f04ae98f5620442e9845d19262ba44278443190d324e4f08c930f5620444e885d322ae149c47185e50c12213c65ac7b9111e323ea5d854522552046647881108ba182c3068d711ade44fa657c1532975324e3d58c8f88ba3fea433c52510cd1eae3d589d09917106c21e47ab8f56146464388678bae219a643c63d0c6e18bc32094d691c7230c08b89868f57179428c88e30f56310e4f6858313c1238e28c845f08c6238c43385a90aee1c3c50148e38a32238c3d589e095d31ee4447941d2975238e28c845d08be133c2c88ae911c6024c47d4ae988063da2471c45f08c6227457486f51b2e1d3421088ad0bfe5214b4581c111c522b628f88ac95d3146422f84630aee16a443345478f72223ca5d85472255295636d81532a29276639a85f9227d219e230845d28ea13e4356885b815e206689a8d009023117480247ab88c2117423185db0aaa112c27c86db0d5a02bca964789806e53023c1cf110c0e3c622bfc57f1ef6159c807457f8aca158c7c143a987523d2c2a08f54875315142a1900084f3141478b405f850a017a126c0d51bf107be0f790130942401a0f7c4b3093a4022096c0fd021f3f6c1448fd281fb0a141408fec80bf015c144909680af)) (q (ReplayFast.packedGroup 6 0x15546568caa8713013464d8ca704de327a15bc04d1ab60a1c6b542679afe0adc6c883890e4e16bc2de82670cbe15544888ded1382328c6ec8541095e30a2488c04d1222329c1408c9a84cf099c31c869c84cf005439b873924da42e4322868504ce13d4a4c8d6909ea1a144b68911809a0a0c1468d9c84cf0fa493683890e4e013439c83d70e6a41ec48886b905ba13c413389211c0a0a046d7491187d201341eb82df185a27044b2895d12210e2602683d707ca0e2215bcd7f1b2201341eb83e5056e0e26393836c856f36446bf82b700c61c9c1eb85af0b7a0e2432f803d08f627442ac438980c61c9c4db85bd0b5e15546b88d890a8230a424b919b1aed0ade6c88727136e0f7c1eb84490b6e16bc39a85bd0e4a15ec3bb8611056e15541c48c1d1842161460f438990aa30d41c4804d0e720fa41eb852913aa196c278919e93ab01341f483d705be492c527831917390ade27684f509d60adc5d849c9876653624dbc3450e4e26dc01c83d70e4a272403189d183ce484cb42809693931c9c1ef83e5074626cc02689c9138a356a4e4c5bd0b6e15ec1f283df074635346dc8ce71c1127161aa8d88938301346eb8d9906aa37b2133c2671bb926de02689b71b3a36c41ab8d2c936f350c1aa83591a690ade02682b71b32336c15e8de693671a14aba49a9acc620124bdc065108e049493c42b7809a0adc4bd8daa856f0ae415b8cec89eb01341f483d705ba13d46a8498f809a356a4bdc2bb19a925b60268c9f193632ec65b82ef05722e924aec95d0b7a16bc2aa804d1b2a359c1778bf892cb16f42d785551782359c4aec26d0506327a492cc0b0d823202490cc6b17f9099e1338dde922301346d782b91c79242601c806303ce025a481c51f088523ee20c83f50b9a08143dc810d27bd23a61dc8d389173520488a94b290e30f841e9836a902300d434e40cf802a030c0674641802a032c87e463d802221c200ec3b7062a0efa00ac015003918be98c91112389157618d83be8a8f0c64277445d8a3e470203dc6092c92213200ec01d08ba01ec4e089fa88bb27242a3892108ba34fc698445d8db623ec2ae862f0b96315444a88971056203445b845d0bc2179c4f989d91351117622e89030c1118be2a3801d11d224442c585910aba26dc4d989c526d634fc2f3897b0db60ff42e58741112a20ac304845d003a22e22b5c8992631118e1f883b908791176649845d139111862fc875a88bb11844e8845d0b52118c4f644618ad616a44e8845d8c7a18bc230845d0a4e13dc27c80d50d7115ae0fd855d0c06525440889d512ca19043608d87227e17742b548118aba0074689895d109a22644848811124925762ae801d1a26179430185cb0c121ddc6f549098a4e263a480c3f5191507767f581dd1e9d23be2d785b70c292366218876091af0c74abb48a981c222a2408d3191211117e18e914e803b01ec4fd845f003a441440848cb88524cca454d6892aa9205e06882dc8c83205c4fd401d80f627ec00e845f0a8d007600e89208ad7324c477401da7ee01ec00a801d13f6157422f88a913c227ea22fc55d19d10aae2138cf2804f32cc138828b2115008e2b58fbc803b382c9fb8409004e1904465935f0686117c20481f9003a18f4011842b05560fb222fc07b13f6113422f842d19d1232e9fb876500f627ec2ae895d1196280c904896c9153235c48088a9241223626f7cee91f6e0af481246379dc63ec415e900a88bf18dc31e86410c5e03d4a4a845f205e40442868f1893e7179c2f189f28ebb10b43ae4deba92a117c8088503205d368628f86088b0310249cd401d803a16bc31e862f0d7251d200ec45f292a00742c08d76803b18f431786b90b5e0074230845d004613fc09180f89053109436080e71051359e0268da10a8236c240bcd67102d35461f48d509bc7141c8064dc981aa13e26e2d037208209dc73f4dbf824a45324e4c07b13f523be4e4859111dd36a63b58f309adf10848dc4d678ece27526aad3b72851263e230845d131d354e20b843e9aa3013416f4d4f87fe0aec10249258a8e24926a4d1430439350680385651ef9263e2ef898e9a7f1774af14d3d8812112269cd5e9222a52322aec0150aba27b24e0c76d138127b64f688fa9a6323ec4f0c59113c127b62c589ec9a471db47d04d1b8b9a0fd47f74d0f8b960fdc7f74d09885a3422484c547121134263b893fa845f47f41174c558eda554202fc43328a9015e02f80569887173442449fd88621c44b1192f29173147c45c49e7876a0904195835a93b7108ca8549cb885e06b499949b98de24d6a4d2c6c52399267e8af8897078e50aa4cdc30b132b0a640779412931f034c27c4987a47e57ea4bac1971e7d118e22f8027003a118c4ec96b092e3177c0698212929b10149f0493d886651a248dc5df2885246619b84311a11126e24d8e70922710cca53490f87ee4f5a3d2c3fd0f4a4662483c09303e5230e8a08202916f0fdcaad48ad866e219e214839e902f151c489456b9cf209c47e8401590ce270445b834500f618dc317801d002a190422e84631a1e09542b588170eca151c48d944f13b61bcc3718ff31f7209bc8da8fcc902f01ec22f845d15ba230c0498527099d15ae2b5842d0ee21134203895d116e343c2b58771085a4fec2268407115a241c3178015068a095412086071f66) (q (ReplayFast.packedGroup 6 0x18044894d47a20a351c0698a6e9a8f2ee46898c4106320fcc20c95371a8711946278d131a7f1db4620446589ae314c2328a6f1a26310465d8be89917065410b4c6b86164772232c5d908ca4fd462944658bb2119456b8d131882322c69f8c4d18d62dfc294929e9a7f176469f4c8b8c2617ec2fb8c8a88cb11943b28d1318820b643b48c5288cb119468a8c4889af1dbc16c44658bb211949e185fb16fd11962ec944b1836466469f8c4d0a5e224c419888d0dc6173c0fb85f30ff6135c294891b01a6054c27c84650a9134fe2fb93c29a6b17243e1d6150f86240a689cd1327ee29ba689cd35189e147c6898b7f1a6a313c2f48d3f1a162134889951b17d134d63ba8d34922324448cc4d3f8eca34d620493f7089a29bc6898b7f085a314c5f480e30d8e03ecac14d2d81e20052689c9a11732344c6274b99881217649b18b990881344e6898ad7085610244d08d2d189234c42ff858b189934c6115958712b934b6689859115ad344e204820f1bd231242c18c4c9a17172c304471b8a7206e42bd47198e361c6409f4b9990ee2e746fe42c185822e6267fc3f727a210fa67bc3f5016e52e4b624ced8ed6118a674c5f90ee610b43af48c387ea230c4804ce78f72223cb0e473d82a61cf2671c55929161552653c5dd194d336e387873099ab1b048dc4cbfa9f2229265dc3132acd15ae2b5880291731da445c4cab86324ef248bc3f1077210f448b8804994f10dc2988cab15ae05e4a91923d0e42488c5bf8ca70eee22042769224994f14c42fe876f194e15ec627888d032a32de88990f699574dac60d83b90eca32ac6298ca7112e2034656c463082e2fa2655c53103f20fdc21b876513421d1c20d8777087a17dc4018de116fe4a7c6b585c519561c84507857b00e2137427084890aad32ae0fc85f70a6235ac2e284e10aa9329e29881f913421cd42fe876f0e1e17142bd8577189e01c42e58c550db6446426e8488994711bc6224c9f8bfa1d6a645cb7f15ae31340cc8c8a9937106c1f885d30ed258e2649c5fb112200541144c8b8bea109c10d87c50f72322c62485872b4a313459a85f71985322e2fa842704361f2c451911310061da41fb8d97087a1bd41dc872d0de2306a635c7750eca31041fb8c1d877a34e260cc7b9111e52ec89e874085b31764a1342cd859a0b641f64c178bf21b1a60ac091011600a25e0c03107392e76051803f00292d0e11587ad879e0842367c7111af91a86036848a8a971a84344813e866b1b3c2a586f28217406478b810b1ced05160a28379066a1eb40d14a4f8e221cc20b3d4bb02ce32f2507c5f704c5280e2eb89fb8a5218524f9c1a70362033a00ac0152235114600a845093db0054b6e49e1802a53ca4ecc0152d51275600a94ae93a3005497b49c5802a58024e0c01529a926de00a969892f70054af3496d802a56c24b2c0151685092600a824892bb00546de46eb802a4bb2322c0151be1157e00a947689cb00548c14489802a4612066c01501990fa600a8dac83df00548f7413f802a1912014c015005104462fe870f0eb5014e9a0931500a644a409f848900a639b40f784e71dc613848038111096a283c2af813525363f120f7c1e31fd104fe0298965290e567a029c01509b6137427084e509ce16ec9a0853f262a0d14024866d046e014c1f4809b00525a640e8813f259e41bc93893610dd63b8c80581ef20123d34322802f0ce24a3496d43e980ca0fa40338fc504fa4022029c5bb2682176c024931512ba2b4c270900700c23c3c283805320192596736900905263fa22afc25909c216ec0249341262a19b42af89652b3e1224736827b1fd1122600a84db262a19b411b86830c8a1ba424449658bb625740338061200e4024787926d1bc52576665809a8abf005412c84dd046e1a5413e959f07d2026c01492cf20de4d847f443e980ce3fa21f2c12710110e26033928a85170a2c6718e6c851712bc2518ff884cf00542af83e9071208e413386950e721cdc145872f0d1e09a4b75864507ca199433a896512ba35347028e0100ba48c492849658e6a4562145c01504721ce439b86691c82479c14583e5809a0f946fb428b809a25746ce8e05050a0a2c6eb8ca712f61434685495d809a0a2414782931b5e366464d897b0a1a33fa488c56b1119157e1f482671222263c6b8864f051237dc33a828b194e1a5c33a886510c645cc40e86c900ba34d42af8d4c9223461c1c443e984ce0e241f4918720d10fa6250804d230e0f961448da4871333dc13342b7875657da133cd911afe1c9c133898f138a35aa133cd7f04ce364415b87270e4a0e2402683e507ae0db42e085b70b5e16f4488865f007a372c23d85770ab2157c4b283e909fa2574095880922990fa602683e907ae04c427682e5064125762db83df0b7a15dc1f283a10b5e18444ae49658b6e0f7c2d787270b7a197c01e847b0ab2157c3928dcb0aee0f941c483a1009a0f5c1b687390e6a1ae427586110eee0c74404914d12bb257460c8c150b12305a4aec95d1b724204704495d84de37441c08d4692230f946bf8d9104ce0adc3938389009a0f5c1b685af0b7a15546178d6712221504703826f1b9d24466f9826f1b750e262e085af0d0a4e44669869d0cbe13fa15bcd7f1b2201341eb85af07ca16f415b8ca719361c9c1b68cbf06aa0e24342869d0cbe) (ReplayFast.packedGroup 6 0x6c04b86390922262c47e8ebb117e23aa271c5d926ea07e44a18013004a190c9b98615031e212c29e844107ae138c2e2494b928623dc323891d1316252c4de48f1804a250c00981890c62190c37988d111e20ea4292847a91e326bc49c898091a3250c46888f093c718fc31c89e2845f006c01285fb045d278e362875a92c323f44de4943928625843b289e30c2d27be11c823711c5250e4a1896113c7040429286390c6208e4009801b046e026434e8e829287185c3b7861913c625844de891d253e0c6c1fb8943087e200c889893f1286525a4f1c9e30ede27fc4b089e30eea26f41fa831b083610fc40287b9111e32f468089ef015e1ab4660c5d7274927be4b087b9020252ec0a981f30026006c292809893c7185c31c8631047208dc7de8fd104e609c4811886f1cf123967de8ff706a623924c8c7b9111e5814b2d497792b627fc904896892c3231c4b086390c6208e411b899101261a748ec813112ed264631c8631047208dc741869d0a5625de30c89bc92c325844bb893f273226443b7898b134225a44ff830f07560fdc4d2c56b23b926469cc85fb19864a444c5891d1342277419583ab2bf125de31f86390eca23f44d2893e92cf4eec4ad496192c20fdc4bb8967291925de3b288fd10ce1b3c4c585f913424dcc19583ab22ca27724b0c96112cf0edc4c54961900a1ee44b0876511fa219c4c585f92bf64dcc4ee4961846e3eb4402888f0f72200c88983f71fee1dbc4c589ff233257fcae989dd123a06540bc81ec91bf17549fa48678eca23f416c891c858708e400d8025047a10a416188668317062c46f494f918e038c4b44867847208f44334939922a326c4f1492b8bee006c01293af1ce6283a45fc92b127227bc45f88b912cd24ae1f888e9127d22ce45989771256264445c89609287106420d89429297326c4ff490d86564592485c41b0ed2245a47ec76913fd23961aa951491a3237446888e50dc6455c6c487650ed2237c36788fc8b473e3c7c542f3836a1c120c5c90d047608dc0c5894f1982242c6958977082a0bcc8a587351b3a26443b485d308ce5a8c35680af057a0b944a542f39a4a33040c58d2b12ee105448583f511ba253c0128013031208e4219896113223f0490a82211e160bb417982f90872200c3b485a29a4b062c66088dd129e009400d8d249a57062c66088dd129e0094486823b003608f46b583ed085634960e2892b032e3de2660ccc1123933863e98ce0998323dc0ad80250026062c0c4894f1e9125ce1fd963892c717f4b29494f804a062c486801b12c60714660842b229634944b9894e9a4b009400981891a55330666083af07562392660c8dd076625da4b1c0250026062c0c4890d047208ec11e896319820fb44b988dd076625dc215897512553306697837d1a49258e4b18973875e23da4b1c18b129f078446e490d83f2062c4a78025003607ec0e2801303f206244b188df121a25cc1dd815b1a65258e0fd896311ba24ac1da81971a95258e11c82371962258c012801303f2062411d801b075a36dc6cd8d3304da090446a8dd525260b924a7c3dd03f6253a0c5c013004a08f411b836d06d61bc40c54c978a4a185a4a7c2390036009411e8da4920b149494f48d5929623540ad8904848704041218dbb002600846dc80df129e35ac6d68cc1064d253e009802101be177c11c801b046e398c64b9505129e4bfc1db894a998307e46604c9783f208e4009823d046e10a420492cb073e452c5228d5b050e325a6ddc243020208e4009823d046e008418b8db901be07e42ef8a43064e10a420492cb073e452c5228e631ad5290e5218dac9b7308e411b8edb1dba09bc7704db1ac4e1d326d2c39f05870b0c1d04d9983b63942121cda50485330621484092295090e0808d990472004c00d823d046e090c66080949b5b08e411b8dab9f5a3f041368fd29b4b040411c8013003608f411b8e63012a33040808013003608dc11c8e63013202bc0108da50202004c00d82370472398c04c802104de0a247e484cb1f8e041c07b8f06948708e411b8a431f7d36967d4827d1f6a132c7d980f72325366605781010472004c00d8237004256841218099099603dcb484d9591a202dc46a4d91865659326c4c3ab2cdd361e28d8a7a9aff14b426284fe9afb147c50b47a7823a1e9c3044ce599ca086a6bbc5d508de45e42dd85569ae3173c3fb4d6988320c4ca75951a9acf31043b68647189d351e2f5851d1a8711fc28a4d138ede17e45014ca7a5521eda651c41907ea227445188a50f721f2c40682051b46041421f44659a2631042328c4f1a86328c5378ca716fe342e2e58fa0995b172c4814ca797d211946278ca314de147c6898c41082e0c4c6534ca39a86351c6518ad7283e306ca298c492332225c40688951056119462785cb1a2631041f885e50c12160c2c78519189a31140499685027a0f3c1839469087e10645bf4ca39a86351c6898c411ace3124a448c1b195a119462785cb1a2631046a185e51a8e2014405888f1056599c68586ad0a32146c65184fa9acf11942c88c4e9aa31034b424ca788ca313c2e58d1318820fdc6a18853238231342f38c530866329ca348ad6994f11946278d13188216446248ca728a9351e5f48d4716fe11946278d131882034c88280c70646492c4898c530ed635363bb8fe49227)))) (q (q (ReplayFast.packedGroup 6 0x40b2509cf5703be049c03b819503d6014c7dd8a131c6309c47e74a139e2e1a1403991d7201e09b6282901880a7003403b8f17173e3bac081805300ea15f42bf86851426475c09a4053973e386c23e86830976475c9a080532361049e093806100d639dc7188fce824f09b47dd91b31f9e049c73b8e3184f63fd2404c2771f9d049e02484c910122b4c80784c90cbe049c936902c84db09b494d8fce84db09b47f18e2904e239da716d1a1201d38a603081252601389e01e8e26824f140c2869019024e3c5a713c067097a0262712c1df1ead218e1498e76903b3fd41448fbb265a409c24992b5205a0b9c6fc9251055a21944358e0085cf1a54249900305ce403c26686750262388c7e792b5205a3fd41448fbb265a409c928886510c645cc40e86c900ba3d5c5228f8285cf0b9c7e78e2384fa3fd2173c69105cd0cfe385833f0745388601a95fc9c3b07e42fe8531249e48f270cc72d1d9e1cca225c52508951eb611382250b521eb270bc011001a072a70ac41b0bce590a709c0571f65383e04981f09bf717f46fd4e0d8db62234aa84e0987ea200c40291130f7243dc0ea82029887147c62142cd809a0b32474c3f111d1381e202959c93fb1dc44fe4e018c92494a6ffc3af2c5537ee0da964a9bef17549f84a458072291238dc5ff0e3537ce21491ac9be317d4b664b3588ca2cd2367c76f0d9d37be330960c9bdb1ad4a3c4daf809a36ba6f5c41d225d0d1e1ff83469bcf100cb0e425f8462097a1c9c41d0725053eac3814e878f0f1cb0c4bc38bd62f0a648c41d2a250f061e08c9082af00cc0ab4de38bda49da4f0c40d13c1377e16996b29bbb1da4a5b4c2387e2308a6ecc4032871375e212955c9b4f1da46d34dd5884a447a6e8c6012d411b6619f86d89b9f200c2314dc587e654e2696c42d0ee25152416d2371a5a4b523f2d4ff28a5167e20b859f0b42144c3f2882d07864eb26dec30d1a5d36eeaa38df9137136e611d823d0e6a10b41f64db7aa32201240bc40f102d36b66d182f128513696360902e9b2b365411b8fb704723f2c1378ff085df22a4aaa8f1505de3c1a521c239046e36b4521828104ea3ea2141cdc504da0a0c7464d9d8482262a6cdc4192cbe4e1a083c3f5083217a468d843f020e539a6afcd5f19f20be46c24d6187ea061a08dc51f0235310e18680e71885356e48e946f12b5253e4a7893e9a67106c3b596c09a5f2354071914293d303dc4de4943847208ec11e8d5f1fa235849a448fd88061db41d8843c91e308e411e957e8ec31c44396473d8db6250a07bc761123a10dc07b85f713d210dc47e840b11e21cf247ec8fd1a5d1cf611b873d13fd27a63b7870f13c51d86699876f0bf224746ad89e90ec2365631f86390d8927a621b80f70ede17e4a0683cf13d13626098861693d308dc11e836b02a652ec3db9113134224fc9c389e89ab734cc31c876f239a18fc362473d8ed2174ca5b93bd0db6201439e83709a6727fc699891c9a9714a46604d338ed210dc07b82371a5e102c69986db06e2054ca5d87b9100a23c49de4d33886e03dc3b48d2f0816174c47894b69a5f08f411b836d14aa0daa695c5d723e934962fd93e298ab24ac21f4b7d8f7214ea5a7c5cb1255245e48b83c72c7526be2f491c69333172c62a4981861610e24bbcb4f087925d61fa95452b49259e2f485cd087a5a8c401880b015e444c415821d0c12038428c81369287054cb6f49398bce1d3a49ac5cb16bd24ae40589159056240a478c96912b60c2c4de48eb8e4e476246ec6c101de505246ac5e92a35234644e9318916714ac90848a7876a065c12d8f9089c7371474d827120d50b0e31f86390c62190ca6b402581ee0094145c775274d08be2958618804b03dc3ba8025031717ec1af402581ee250c161822f0026008407b818b0812037c01289430312006c11b81c5242a23744538d951db63b641a98ee0831703dc3ba8943002608ec00d8025047a4d7c145818909c616bc2d883ed0856071490a818a89c708bc00980210516037c0128943031218fc31886b901ee1dd49af86390036190c11b937527ea072c38f84912c7a219c7a98def11a90a2e07b87750c2e4d7c4a186390026006c01286430bb24d9c27182d926ea13b42fd871f0396325c248963d012e219c1458f8116fa23aa433c57f124908be07b8775080e4d7c31c86430bae325c9ba93f50e3e18e4318938281ef26f411780f71286219c47b422f928618c400980250c86062445986f311a2262c117815f02b62452117c01b004a3d5437189390ede1b3c11781c5133225d449a48b38baa4fd44a188f7123a27fc64d898a90cf262c1dc83f10bb24fd410088c712ce219c4ff89690616269207bc8b30bf607ec07b87650c72006c2eb861112ee099c4c0919111e214c499f892a91e303dc3b78101116617ec2eb86111286004c0128021031e23c422083cf294d26064a188b30bf6040400d8025004226024bbc977116526064c081cb085e529a4c0c01b004203e495749778bae252e2fd918a92574e2c3908a0e917f149491248b3937a250c07b87650ede23dc0808639003622cc2eb92250a4a464449588f1220a25da459c8bf116503de0808943003600844a584e30bf603dc4c091030646325c08080130036025c71f49819296138c2fd85f90bb24dd44a186170202325c27689bd0026) (q (ReplayFast.packedGroup 6 0x17a46b44025804a100c200891d220a256a012c02b13ee00944de80f7220a0c8c012c02b13ee037c202802481bf18fc31c86310c86037c0fd83dd01ea253c09340df805627dc6dc89ff2866231c183863f0c7218c411c8643085210ac6ca89a101ea24fc4a7896903ee52cc7838f0b05ea0e4a015c8c70c7e18c411c8221137a00ac0fc8409220a08c435c824312b627fc4d087670bce250c06f914b088a10ac7fb959b127e0df491440df8842263c6428d83056635ac1bf837723f500ae11089bd0b96231c1838239047608f411b891d04ca037c4b48279015e0b94356802b1b7227fc3b385e7084a250c3a1825b111a268444c84291b6109e665e87bd0f46046a06fc91d118e004c01080df12b602dc6678cd11b72452c4ff84450ece3bb2132c91d03ea08844de88c70c7e18c411c8013046e0084202840713161ae406f824312b6356c4d080b70f6e0cac7738edb1dc23b74159837b0fe908c60fc84091b7108862e588c7060e1db462a841712d1072e522836a82af149430c412799f233ec8a5410b9b5e38141378dcc82134e3421f41038b961db467f40bba2262264ae993d51b2d02a64bd80858bba122488c406ba78a50f43ad405d8496274202cc39b072e0fb2029c14100aa1de2027cd17045100b6016902100d6013c029802d204201647e7827f05ce39da02cc04f005a40847fa881d10c5013e0169021009e21ac73b404f805a408402782311f75013e02e900f00b23f3c0169021009e01ae4048fe2809f414c01d8847009d01761108059805a388c810404f82620f8a016c02d1f9e013c7dd826f1fe9013e0278e771106403c9ab823700b200b47e78053200601747ab934500d640c42b0857d0caa15043f48063028e291440f80cd22e6040a02ec05d0cfe40b40278e771106403c01d80a9010a132c1f288648153017433f902d009e39dc441900f00b2014c8018543005a3f3c33e930b1f063fd4031815326ae37bc205803b20620dbc32a8339066e27449ac85610152073c286809901e23c5a02ed1b700ba013c73b8883201e4d5c11b8059005a3f3c02990031fea02a42b0857d0fd2207c4109173232e02ec7ab9345028e291481880cd0caa1504081cbc11dd502ee2a1859881533fd402e804f1cee132c80c802d1f9e220c807867d26ae37bc205805900a6400c0358f570066150c0f08cc51f060214818855b06de4a2419c83370396024c28f8a7e810b3fd40f0901900a6400c2a1803300b24b8c3038727206501ae7fa802d1f9e013c73b8883201e19f49ab8def0816016402990031b1a4d148188541198a3e0c51b8e2b25324e5a02ec04f1cee132c80c8883201e018413c4059809e39dc02990030926125c937900e809f013c7fa405180d202a45de404f942600b698f8e77005a049c7dd402d805a4c7c73b804f1fc6042494d8f16809f00b498f8e7725362e7c78b81031dd500b602c8051263e39dc0299003005a3d5c019868525363c5c027805d0f2a465c7fa82871f7646dc24984bf201e150c675850d1f0655ec816405d80a6400c257808480b34c7c7fa8e771c6200b47ab805320064c7c73b9019095601647fa82871f760144019929b173e3c5c775804f014202143c991730f3611ac05d861f02ad016694d810a80a34c7c73b8e25005b00b498f8e76805b016480c8053200601dc01684ab26563e0c02881271f7646cc9a28ff500d640c40eb810b0caa01740424127850e3fd202ed2f90f25016602c8685024e12fc02e412780b2158442e868500bb53f42bf405980b2521c8074059a63e39dc7fa868508fa4a6c8d994fd04ca3c5c7c1946303ae07c42be8ab901de2a7a029c0531cee0164810805d263e3f3a02ec0592042014c73b805d1fc638a4716405d84ea3fd202cc649024e403c5698fbb00b2208c434864f092619d434b405995a63eec0298e770c92131c80c8493024e403c33a805900ba14147c18f17148a04941428fe295a70164569934520612b4e3248493024e403c33a8ad31f060174411886924fd2b4e0298e770c92131c80c8127201e018c7118fcf236a1a2c683412780a639dc56984bd024d09b603891a080a721ac8108ff500a63e0c9958a1280a721ac810826d1f763fd40f18077032a07c413d8fcf236601ac0298e31851a3f8a509c27b1f9d09b6435902104da403c99e8e3084db21ac81082711f9e4a6c136486b85263fd2432c50d1e2d192634a812780b24ab439740599fea049c810805910c50f8e13c901880b301647dd8127204208c61448ff48443461c7e7405984423f8c093902100b21284259900f07c6406202cc2211fc6016480783e3097a08c202cc2211fc64cb4813866d007a094c15681272042016480c8ff50cea192434b886510d6494c282902d1e2e4d2c13e8fce846308847f1932d007a19b412a930d2682176c27e86f12d75016609390210cea19b41108fe3261a3bac01e8f57098e04c41f2905301323c5c7e78063046201647c14221824e202481040a981f208840544809851e3fd2093ca131fc6049c8078ad31cee4cf44044127824e09b61368f169427049c78b865f142639dc56984c924da38d2716cf1715a6403c32f84c91c65284e0938a131e2e197c71684c524da372c71ad02d0a1a403a716cf17203214147164a13824e3c5c5098f8300e2403c136c26d0cbe1314719d26d0a1a) (ReplayFast.packedGroup 6 0x11642f991950439001629280050c2d1ea60fb845b08b2169c3e6821a800b17cc3ba80050ede1ea448f89bf07ee1d940fb845b08b2218c6b8886510d621740cc8165104e11bc2da88c101a645e2435c5d9117a14acb429225081a275c474898290cb07dc4df886308b2116c6b8841910ca2794882949712aa444c4018caa90cb26fc20c83f70eca21740ed9535106d217620c876519ca0ee442e486388321d943e288050436076c41b485da672263241bc3f729191ea63b281f708b611642e984030ff61fdc3db8803111a1f14a5d904323ca1d048e381530db61ea441b819903a652344d896df136920deae9821b0832270a3d4c15303aa574c4c9894d134d18762ec861081071da42b38082800b149430c89bf000a325a0b2c5d7231500163b284930c061dbc00285610bee166c41b887d0be628041fb81f708b611640b28d71243e277a0b2c4190c4a188c44e87c5100a365c10d9257291900163b78765108e27ac24986030012001442e85cf0b3a20e441e87a910d2059430e88f913be05e448f461d89261154311861d08ae3d347a584bb0d2e3d4242ec5ef083207dc22d84590fee22743e2821b032a159c9f588ff1c1e525c4664847883207dc22d84590ba627ac2f787fb0fee1edc44e87c52976086c0a981950ace07b49f588fe905b054c0f948278bb222fa411c6db2b6520862f980ef08ae11644138511103f146430b481d8bfe4eba2cfc0e701ca2dc21e1c0e7082e147c2f2859f2382240c1e193f9109920263278ab28fd3106c14c83f319c11ef68668ecd04f6422a3cdd113113236b23cac4e10a9a46aa3c9c64f0b4220a23bcd1e52b2636423adc45908b61fda38cc5db2a2a44ac0a988952b124ae2375c3f728ce5542351d6b72b3119f61f492dd015919d62fd82c30451198e2f385e9171d0f261e482b5056253b4102402b8eda00aa327c4250a3e3352324c41706264702322c3f31a65190e2b385631f3501160228e028c83103c108463f875a18e619593f28c6f1dc43ae46318ede118230fcf9b0ac63e8a0afc61f02be2a3c0b18ae282bf056c0af8b3e8c3f2c94562815d185102a633186a3027d004e00980a8810b004c04245c3802620b22ccc0131739157e0098c148a97004c4f944e58026152a255c0130e3112260098c9288a3004c698444780262e621f4c0130c81033e00980ce802b004c00a43e5802611421f1c01313d90e2600989e086f7004c4e24377802626da173c01312f50b0e009896c857b004c4b242498026092213cc01312b9099600986ea8487004c322423d8026157a11dc01309c908e60098488819b004c066423780260fa209fc013027d00a600980288463175c30885b51a2a034c9ed8d4a8027004c5214221841608341e785a90451061e3608994821709d41408e7a81ef07540ef8e5481eb1c3ca4740df884a448a012c52923e90086293813c80375adc81d83708027006c009824301ed004e00d801312d218fc31c86c501ea08c411e86c10eba27fa00dc02500260c74318863f0d72256c4b486390d8a03d411b8131024a04ac00d802101be042c28390f3057a419a06fc025025604c4009831d0c6218fc35c8447088a03dc06f85c309f9042e79e82bd1e4d03de00989690c7e18e43628239088e11146dc914b13fe1b040854021804a04ac092801301ea008476b8cc9198e111c222914a804318fc31c802500261b144b4831d12b618c435c8131024a04ac00d80f501de141c49f8ef919e233bc21584472295006e11c82371f66006c15e8ed51dee0be4779401ba1e2421c17c8f3a802726f41fb80f5004a0c1c31c86310026006c01080f7058627dc2e581870d3a1c9c11089d913160edc1df8805111e1d0c8cc86ad13ba11bcb714221923a18c431c81870d3a0b0c4fb85cb04420b9c4de83f701ea009418392d513de24fc049841911ee382421f4187858627dc07b822105ce26f407a8025060e08e411b823b123a099409894c325aa146c49f89cd0832061a132c5cb0bca0fdc11c823704ca411c1df880510163dc43dc882b13ba080c30481530a364cc44e6423b858627dc11082e7137a0094183863f0c6208e411b92d5220a27bc782893f0d72256c098812b024e3abc28282790c6d03de17389bd01ea009431f86390c62190c11d869d06ee535c07b85f90bb214ac30a4377937a0b9c31c863101ea08ec1bb869d07ee009418385e50b96040c8e086ad0a32061c48e80d30bbe3abc27e84c90b6a08f44f143778826105447889a0830f172c1fb843f16be061c7b886db02a60dda173c9bd07ee03d418386390c6227fc20d82c313ee1ddc2e582e7123a061c21f823b16be054c7b8869d0db60dde99889dc85cf441418f42c3937a009407b93bb063d08860128239046e049447140f584421d9401286390c6208e411b896101ea08bc34e8d891d050ace1f88d9a84431d94012863f0c72006c11b802104420c7436291bd239a256c2dc85fd01fe36e420289ef026236748a642218eca088416c89e881eb03d416142218c7e18e431886430442535a13cc6390711099611c82370e4e3a0a121c239046e32c211dc239046e08ea11ec2370472009e0138e890f6508ee7de902304e63f42118c239046e424483382711da1009e0138cb3207e09fc83042218eda26f2093c76d1a1d03d63b389fe81bf16bc2d8914a8057))) (q (ReplayFast.packedGroup 6 0x10cc2e1400784420d4c1e2876d000e279488292ff12be00244c9400786a6277c1a983c50eda160c003910525fe255c4c28009a332225c406801c800f0d4c1e2876d0b06163c2e586250c4624f4387802d0e0622143d885e507ee074422a845b08ae1164003893325fe24b48cc888d0ff635cc6b684bd1059001e004800708b611640fb84190ff61ea440181a3070210f21e2c3c5116a24f42a485e91a5a24c22a4c93d0bfa172c22a845b08b234b44d889310bbe441497f81f712a225e43fd870f08021b8c418888d0a921d040a987652ce6110245ac3c5138627942ef925d22da163c96580c713a605a4455c55f289a00a21e2c8b51a1227c42c189e486a71b444df81790b960d4c2f48419271e1ea21a9c20f079e0d4ca34894312890d4e2f2876d02f2172c1a9820f079e514c92e80c708de0f1449d89f10c020af411443c58b12273a1a9c45508b611646b6855b0ff63832110c22106a50d66107945307a20f3c06580bf13a10d4e4f585890b06162c4558353132e263447c435393d6162c2c18589115623cc4a791050ece172c22a841b078a35b41ac846f06a623b21acc4551ada37d46ab89550482260a1a9d10508aa35b46fa8d5702f211bc69388bb12a625f41a983590632243a1e2c3c5119122ae2e585e70ece27ac47885890b16115449b89291266034c23788ab1ada0f12478c45b08b207dc9c288f0932f45b495e89b102f2239a4c6c0c701b2177c15e898d138e22d496581690abe07c24c6c6d1041e05e44d583cf2ac2571a479d685079e034c49188f311da237c29395e12395248e48d80d30bbe248a49bc92928a6234a491d25d02d2248a478c42711e124a649d8583126d22d64da858313610f163b385e70b96116c22c87fb109a32b2110c3c50ece179c2e5845b08b2088410794532a460f3c1f786db28d21d0444688950ff620ac0fb80d3195a22aa110c3c50ece179c4ef8929035e51a4a358221079e104c4f0898d00da03e405182110b56488c37a874d113a228c447882b233232b445a498d8ece179c22d845708b215f437a874d113a35cc6b8492992524bfc3b385e70b962634426888d0c1246644f649298b1e20cc494498d88b611644c649298ece172c22a8457125207dc6b98d6d105a12f449949298ece179c2e5845b08b21fec494483382ee41bca0f83e90366021c0f5482d88aa116c0fb892d23321b8c4498833105a15224c6c7fb03ee2502494c88d23322632110c22128d605d40b489cc9053146c30443c591f216542c883c513bd1fde2c889de878b1d9c2f385cb08b611641e281f7084e1fec3fb884d113a1f144c78608878b0f142108425125251cc0538996878b0f144148940878b14c42ee87670bce172c22d845913ee200c40288990ff6223c3a683c50e821bd436d8559030627fcad9893293ff14c42ff942507be49f411e49f79c1627dc053897d19da26aa053c5ff1c1614c42ee81f913fe44642208557041a1bb41e783d708ea0cd411480a7047927fe2ff853102e2060c1ef927d047a00a4242881c87bf17fc29885dd03f2089c1158b43047a0f7c93a49f7925a33b4498498f931e1d3a4f9c29901bd27be20793a8844306bca34946b04420f641e780f30882528c1f449ed8a3e22d24f4c23d2849278e2cc8228810b06fc34482e709ba02124f0c1af02ee07b2414c5ff1051277629c81b902de4b0a4ecc82b1959275e0d381b107d127469c089cd057a08923d6c9cd0f59248e10883cf139a08945a181ab12460af24e6c0f301e200a24b7c179041e49744b749c5aa4221324dec319083254d4277496fa8a60f440639381057a00a41e79541044919f64b4842f0bba089411581b70b6a0fa433e895c92d303cca3143c187820e3a4b2c6011051258646f92d492bb08e492f493f8eee2b72491c5b50cf9237e079893e905310242158450904f1dac21e4821800a27e21c8c19524710b6612d8390800b209c4ae8969000a0e344f84005904e257400282d9071a274a16cc58505b220a441389c311be26c216cc82705b2277c4b0892303ea17543ba937b1b8617844a285d30eb620844b749618bf24dea16cc82712c20b64a1789e485b31dd4368800505b223fc2c689d292c3209c4b4942f13e1209e4de89610c321dd44a084270a32209c4b249bd92c226de3ba818a8a1f448428749a1a852263e2838da292d320a44b489be93171dd466149698bee25a43b2835e92f7136c09f49698eea25a24b6d4bb0ba64b5a4b4c5f708aa401430984e90c2d25969d388c892c320a44df495d90521dd44df49438e6a250a4add2d5269a37424a7d2ff1c1623ca4a1ce1d28a524fe078823912351cf644787b929761cf4895491d8d761bd423048f78bee48ba423c23b005211e42ab48299052001447b8847046314a492e8230908f344c2eb85290c2e1d9491291f5123e0744423894091ef20a447c85d70a52489400289cf0b1a27aa478c7a9119b159c6cb48c784ce1712414c8c9118e25042fd85d708b24fd48fa8613140214643b28828918f00144e784190a3a209a460c68d245522fe09281f0917b488c2bc87132455209e072882690fb0fd41dc917d23c920a6414896a800b1494002486b8336308a002c0051a562502432c3372925216e19b92468e3311bc38c86db26de40f4356885b2395218e36d874310bb1ab49b7482788ae) (q (ReplayFast.packedGroup 6 0x3648b6498393060d0a3c2d1512331189e3c2862685471e14151464f8f72443a0a8c1511c01046e327811a8ffb4c5427f47818f021ff24c9c25b05fe324435d86f50eb9263e91f946e85270a4c74c464f8c9e31fa4c6c6ad2c9d193e541864f0ee2418a167c2c9059e0fb24c2c72706e1260e31a863b12671b14a4743c18782085c37a87c9222611843f088030d7624ca1e0c4190766065c10b87c90f8e444c3f087f310060f0203ac07515e125f62f895c090f71944420c6e510f621024bcc41b08322e524b6d49717251ace359886d90da1ff24b5d31916a5257e03f955e80eb01d43248c0b12be014c5419481100622644b2d3191901257e5418313082e0fdc4aa86cf18e23134073807f0a3a0ecc94b4943881644ca029c76919010016002805282cf00140b34787800a1e1a12fc00504bd002e002800a8ffb00143fe4627800a189a420c00510811dee002877a8f0b00143c2487f800a21fa43bc419082e2db203acaf1128601d46324373a2261fe203acb5100ea192207cd1c5181501d654180f900ea03ec36389251726039479b83730f8a18563dc81e129750dce6d191c5181901d654180f90eea175c2fc91bf19d258844aa83730d0e387c9c992410d521a9c03a895f197901d607d8a83015e02dc05684ff17a658842168735080e0b94035809d262a012403a8e2f138103e63ba85d7150617ec6fe88771c0e509c03493730c2a03e43638925031a14940078f53012e057c03f8e7492bf1edc8898b930be6546c8e38be492b747145f8495782ba5b6a4aac5d70a4a4f024a8d0fb1979250e4a18c6512a219224a9c1d91f092546a178a830f9f2e4c07d86c7124a1f3a4a7cda326ba04624a2c4cd0d1a4a1a33ac40d0ce9250e324844718c925062e991e48c93192463f493ba9024ef460648e7882a2f92324ca830a3e239c3b683f71506172c60585e50c91239e4738c64926f10746c84933aa960c02498c313082e0a649708d588c8b0c64322492d909e215cb02952a925345bc656491f8eda319247dc92b2901239e4738c7e91f310ac69e48e791ce23ec47c48ff815e593a47dc8d315e2180476386f518ae302c626826b11f630d43db832b075e1fbc9d548fb986a14ec5a848f99506193e47a85cb1816193c64048f58ece3202479c51f0f25239e541811b11ce2bbc6318b91022e10646198add0eca23c6a9a846291cf2a0c2e58b931a46239a476c3b32951239e08d8c6490c7218c3a0407b8b9601ea470c76d169e5202015c3f70055041e47d8107020a044cb41411b98fe2a0c4708b9311ce302c8828a8311aa1f243d18bd3061a046c8b648e7981623545a887c50f7251bc9da8bd291c32e4c640876711c1046e057811a91c318bc60548d7832a4b22469c7712cc1232ea1691a700de4b22448c8cb2bb637ca33ac5d926c6110401f842f0cea028c44848c981c25192174c7c50f8e1f4c3f982e891770c2c0c348b5a652471a442c41b07e64c64185910890bb1b6c42e48358616538a418d6292cc520b621381f722262264a8f87f49043101440ec3371b26169a3fcc5d30f6e22346a78d008fef05c4ae347cda2261f0644c898e8f530f3c68245a78f8a22746cb95d30dea065446544ab8eea4d7a22dc7ef0fba1054187825b2aad11662399470872b176c067847925710e4625589e8800b1ea41c88005104217340fa845b08b2100c1ca85a68f5320842f2800508060e4441085cd03ea116c22c87fb0f521edc426888d02a632f4304912b0e8602bc3d8c5190db61ab49e745a78b4e1fe43e088952256064c4ef4637832a258a312c7171195143e37895b288af101c46b44558de225321c8c8210ece0e4450043958bca20821c7c38f04fa0e521c8c7cd0f6220844df8d2d13d6178c28786f508aa25041c8862488ab20842f1845b08ae1152287c8210f6226fc69689eb0bc61f343b2845708b2337431b89410d764e1c303850e8f9b1d9400288210b9a07d422d8459134650349f385e10b4e1f344a091c512d51ec63b688208e131c4c384813e8f5300140fa845b08b225b23bfc3f5034217bc672475b8a6218042bd4703835e258a312c0050ba607d422d845708b220d2311c42b0bfe278c6664605836203622e1c5272c110826104818307be166413c806d103908b62ff823d0459001e6db8462800b001400389f88a931bc4a64445583424e1c1a9c77f0ad9001e003891e844312ac1ba8c9e81b3031c06c8028834711bc293903d09f1001e110800703461fdc47c41a38b96068c3b2876d0c0a26fc204935f11f2116c22c85950b160d4c2a48d2d127611544ce454988b611644a289a708ab07dc95891c68347382c2e5845b08b2068c20484550b2a162c1a98549128a264c4e989f103ee17a41fe87fb111a208c3a045499a5a1dc449d8d8f26be17a43ad899d0f8a471a22ac40911fe34b43b888f51b1e59849af85e30eb6234c47087c5270d0d4e4b283528347068c47c85950b160d4c4f58601014e1c3c29883c592b615da1a9c9d3014e27c20d1ce0b0b96116c22c81a3128a23fc4e1899303ee17a420c87fb1b9d068e70581a30b96116c22c83c503ee17a43fd875b10061f141a988e711ea43dc9c3856711c21c4401643c591a6162c49d43538b1626d44c283b9106d068e2e58963032a17944a087a9083226fa00ec76d07ee172c4cf89988013) (ReplayFast.packedGroup 6 0x1cd438189630e1e4b54219948f0aee1a2402894ff24820f844a144d9883610545c043c38786041e26c85cd020e0fd428988db16e1144e26c85cd12550f0e26c85cd1206215c40683f502be21941e18beb063610fa1e1c5cd1206215c406884f0f72213441285e50a3e0fd43878513291e1aec2ae95a5190a10fc1e1841515611576540843f078610545f144d9a20a172c4818857101a520458f415f82be157433c910509b228a22aed10509b21574514915714fd157653284d982be1364480897f0b9a240c42787b92d9e054cae444d99202136488287810bca147c3c985cd120621344279113104a1ee4afd8b75193e0394ab68c612d4e30f42fe81950ab91e4e2f2851f166e2bfc2e480e50f86240c65596a7167a213420f81950bfa20942ae8b2e8f03441426c89010bca147c156860312fe07d42e683fb1206213442788250f72223cb6795fb0a7608144d68adb0162144c45e87930e821b6c36f86e106a21e0461e87171a511e062108d6f0fea1af435f878092ff441426c8b3a9203136461248db8626354a2aec71d1202553a26cc51f0aba136233cd5b314aa57222aec5cb0bca182442b880d076e157226cd10509b219e42e6810716f519e66858afc89b328742e68903109a20942f2815f09b2144c2e6890310ae203433c8c3a8a274b540708a0689b31734481884f0f72215c406888f109a20941fa85e52aa2599c36d86510cf256cc46d84d90a2519e618d93bc8a2730c48218aca89b315843a3870f25aa523c01680e10d761b2c289851509b219e443f48db92fe410c46d4a1da20a2caa503c1af0e1e523c480c57d0d7611f428a415fa20a057cb68890114e6297c511851b0bca182442787b92bf629d41fd85db19cd24060af8d87220a057c48096d10bd21824426911321ee215c406884f0f725a0c50389b501de2872503c195143e0fd487c948d02a6074c0f68a0a920344140af8a6514425b442f28609109e215c3dc880d21f214ec15b81531202281c66b8a3292030adc3dc95fb186614c4a3f8a0d0e0658144808a7098670f5453581af18664982510d6d1143e286c2f2860910ae203415b8a2096eb2e0c5ba95fb15fd057e28f815e993f1f0c5c1415f82be180c29680fb193d32ce26e823d15d35094559c713156522f66308c272bf62cf21e2c1af0bfe22f20afc51f0c0614b42ff815f078a406a56cc93d15b12a061898c0482bf147c301852d220a057c3bb901a82bf51cc49e8cb3031a3d3c0af858f0b2a2baa534c18d07aa3d62533c84f10ae20344da4a2b8f8a444c40189b4896312c454043c58a621ddc38783c4896328ac8ab8a66894b17a43048ae9109a32dc534449b894a12c424c849a896340242588e6c894b3fe47fe84a51cd52f5e0fe8bd699931c3c3bb490d87562432663caa1153f16445c64a31943628c48ab8a3894232a7c064802887ab0f545138a1102b62982662d34127b20b92659c521185a31b48988c59122e2b92658c30f29c50a9e15382e284ef3aa483b8277212d32ae2f49680994b147c64fc59f1e21324e2cf8f2e990b0c4c55e4c638d321cba62ad6c31867461c1794c298836213442b8d3b101a209a611c62f14ad305628c8608978328642c88a80977b2294406841b07ee10f45cfc3bd142d2e762d5932497331adc35a813e953f2a7c01447fda7721ff25cac41b19d90a4e14987bc972314b427c8ca509f92cfe390836e93ab1d5c4ea4b25809a5652571c1bf047a07bc0564ad38d321a6c09f4555a62a4c9c2aa4ac5a8f637b2559c53105ce1c2423b9388953f07bc9524a518b5a02b2521c3ab16690ade1f882b693cb06cc4f24247818a091a51bc0672c89284e63e858f18e927162f489c50c1128061fb8d3293ff0f6cac381ee93f3096c1c549f78a62176c66549f184b6375a4f6c13f13d71b1c6f649e983e2019c2be49e5835200a24f1c7671735278624284ce93bf06a40b481ec9223244454449d383de0fb24e8c7671511273e3b38af8938f244457546418d7603d2104c40f0bba1904104844093871b0488e93188f2317a43c888d4831f0064006818e938300e452849bf95e2164463b49b18a4231c23fbc52508de133a3d7c5cd1f410d363ec83f1082e0a641a69662848f035c0144245848a091c313400b8f5e002a082c5350fed014e0828053060e222c4d8410d8ba61da46518d96820b2a0c029810518160c345e9410598fe04144d8840700a60c1c9ce88f4820b44144d88053150626fc203830716a22e4c082939d190104162f485cb084e043465e8113020a41c24dfc3072c5926d61fb96052919013e0d28169009d26c60298a8318160c4c632499f84b60bfa4cec3fb0409231e2eb860b0a4a231a4b6c063039d259601e81f28f9f1cb4762873280eb1ab4a68405380ea1f3c03a85d71276014a3e7c5d715064fd43e7493b8eea370a473c3cf29fd014e4738c6500a62a0c49d88031132259460548e780ea2a0c4b6876518ca1b3c47385d712aa4f046e18c710a322e4c2cf85f3010233d24b6c07518ca0fdc541876f0d9e239c21f88032226175c6e1896c8237014c6324075823631fc6328075133a2a0c4d8899f150526c63b68b4f127526ae23984fa933f1804893899f11cf105c47349a7881e52aa4ceca8307ee1db443b899c9347146427e486d90da494a4cfc76d07ee26765a7843e932f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c2658a2e8cd70b4c168866b0cc22b4c25f84c50e12599492d85a909fd19ae398866b0e651e0e28980fb00821e0a404c8091f651e0e2cf878290132024754827120ed20261438e5e8ffb56843dec7bd04fa562a3decfb504de3f22149c7bd05263acc13f907c8e0b56cc6f682e68cf7039c6ea466f9c9e25fc759451380a210ac020917687cb4cec2bb41bb87fa2caa020c04100a206ec03080fb288e37a404a43418a6e1d3a0e6d0131fd609f47e341bb80a201041f28d2d0d8e03eca2394732ac637b4acf88e30d362b4c37482548233073472481e11cd101061f280510eca34b40dd86c7008237b42898de92c16022c0489563142214e483781a902321c9c392834115a5046603b91d927724c542e5851f0cde13042bc85a90b6a17843fe8609015e21443d1859f023119be27d80af19260c442cf8b71129e304a289c0511a5a1b1c6f6804103760f943b28407273657acab1867b1b6a2954af880670afa1c843848ab30cde11c42e5818f0752147c90a8513156d1b5e4048b708083014469686c71bda06ec1f284072736558c71f8c0911c601043748ad28cf7333402841c3acf6078c0f08e4c83770f9402881bb2c16558c0e1808b012228440fe81a903da29540a48662838706ecb05956300a2111420381f103e606ccacf88e305920b44022867b164906ee02883e5080e288438b81bb03864c14a43865b00ca00e401d92610e5e46d41cb86350c520dac36b41c380a234b43b28ccd080e0f9451081bb0d8e1c5c22287052532591c0318a452a0a57c404a8a3305ca00f40e187270ab6147c1d48a2283871a4c5cc41bb94421c5c028844507ca34b43638a5f290e196c930921909a206ec0e180491421297eb23959f1bda2b4a510c051199a34b4ab18a212bd61b1c6da8a5505a60b44af8806714be53442bc85a90b6a13fa52fc57d0cda37b43844a5580a233341f28a330afa1c945174a33898628be2cf8f049447172c2898c049443558c1f286032b3e238c39282d305a23b9426284bf29a2496c2bb85a91afd26b628c8caa8daf572437945bf8b7e1b5a4c3c62d0c6a1a721f2c051130e26b41f24a1f9ed21f1250ecfeb1cde09ec7e343e58c0614b41f249e983b639521f2c9e9013a261c0288e9301b603241f280fa93d3261c3b282670c06147c29689e8940f53442bb49ed8b2231b24f4c09d00a23fac6bc8e6f13d214c42ed80fb288e17fc8a483e493d3377c4f449878c0614b402889871bd232924c3c603013a261c301852d013a3b94168851f1fd639bc4f4c2871f6526b66f480fa930f14b408a497f83be3dba4a1cab70b1e2ad213ac2751d2119ae33587088ccf0b8c33382dc8daf16f436b83ec848f00a412380ac901323cc5cd4663809a101c16493488cb7521c34294fd24c1157640987250d0a2e142be45138cc61824426911311aa2e321b2cca72bf5088625b84ad1d6d0146028822105bf1db453b422180a20884083c76d020d088602887650bfa1c3ca2a83cf07b60f741b285310bb62b142bb82df04410d96387860300a21d9402f91050eda147c289852d0aba0d94495455d98be15ec612898716750b7e37687290cb6198419282de8a2701443b2805f0ab9041e3b38c6880a3041c53b851300a115ee5fa88d5170d14de201880880a3041c0288a7682bf03bc65540518c06057c083805112fe172c3638ded0af614dc4a1457b8af61e4e2c88c5e8a6f1e4c29b497f80be250e07d89011e3124ae62f88bd8b222b7a404cf69113915ee4048ae08abb03ec495405180a2041c53b40518c06057c3bb8cc9020e144c028836512fe15721b2c93d20de54ec07d83648abb180c45e851382be144c2ae40518a3e180c0af89430eee172c2fe873519921ba4083805101f615ec0ca89012d4e2e0c2c88a9a80a3180c0af87770bfa1cd466480509287041c4a1897f8a4231624a1c603117b1ddc45e810701f614b4495cf11120303940738b66917b041c56c4703899a00f4269415189260ab48178ded15a60544811461babae473a252c1c3037628420b9c6031b0e5902083c60302e6041c3bb8ff7064a582cab18fe504ea3f42083c17302be041c3018777094a03ec78c8a090b22165430d850f1782308c75544a58d8e37b43748513117a29e4569873082e7057c387817320de24f407d8365036627a21b2c40b1422092c06d817b10e20c9416e417382be1c3c2fe873508160d9429885130de2258c1e19271108605cc38143658e1e17f439a815f0dd24414083840b12020d9407d857b032a5b4475583f721ee12943e283371b2628a22bdcb9d058e15f42bd8bd7090a120c5088b9901b611cca6844a58832179467284a5077a35f21b2c15f0e1e17f439a8051881607eca3992d5086648e4a47805129fe0c941f0840b05ba0b8c1b292e50e5d24060838a78894b18242528857145e5a1ca7c48bd8dea1c3c5e08bbd190d1e4e66487090dde00d43994537a44614dc0d7857d0eee1cb439886ef0d0627b23c0ca7b0b1e29fa1e1c5310aee01c491741078786041a2aec15f0de214c4205860313ee56cc93888430aba099c0b98cc90eee17f44b1857700e21c0e0f78029231a07fc02c892e8a2717fc0fd86f10a6256cc93885db2712210c133846d158a32ca1e1c15f0786180c28987770abb057c37886032b66147cb20451390ca17fc0fd85310816) (ReplayFast.packedGroup 6 0xa26bcd40924150d461a89662878b0f14a354235a71a08d26b9c6c11bc5335e21795ae9403335c8e247ada24e51b42f08a0083df03444e687ad035607ba6b7c41b22492326893946d0bc223226b6c6c71b4935aea29817913ae07b23acc8050eb1357e21896509ab7021c0144d59a6da4c1c0f94763886246b4999957b0ec5355e0ca81f09917038464581ea9aa705ac0bd802896df0654ac746df88060cac0aa86df06ae1b843e9838b0542097a11ad48d087a105c5b74233846608d43fa4d3b81ce039454b4d3387fa100c5464d31814603fa695c76526e9349e14c830b28c9348e14c830b16d317d45b447058e0a2b7a68bc5f505322da63608b689a1f17ec9bd4ac187620edc5604759882e0c3c3ac4c1988063062685c41b0f6e1ee43cd93de9a0f0d443fa49a9882e0eac19589a91301340e3cd88028fd30c2c1d5832b0fd133eea9e93ea99f343742578ec899eb135434184ce99e3096c5524ce7888e50bc6734cef8282059a228c40f08a133b6387863091ef065447b4ceb8ed22b7a673caa115f218bc55e42d987660c3ca3e82d887d31d949f34181a47225a496a81b707d206044e64cb38ee2153c3548cb299cb1c44a47892f0d160cdc0fd84311d7921ee34f887a99c31d947034cd7a22a26061f98417130133462a7892f2af62462667cc4d135e2e4a664c76716b119f61958870858710b4388962326bd09e618493b0819725a433e80f104f2257411c83d101960fa416193be93f3103c06889f89967387c362868b1be53296300843329ea4b5249bc19b126d27e691c92d51c2e08dc1054871883a27e2164c2c910e1327e203831d0ee24bca649c313182531ae37a8c3387ee581c3a049f9876a27e2611d31914b52fe60ed8ff0977b360498c8b14970b1bf442043c988362e0c1fb9267105a0f246804b8390061fe427748ed883223b202fc76500be114a5c0c76717b129e61fa8b8114f252343db81db196d2e0687c83f514f20784a464b75883a096cb354b6981de037a5a1cbd700512cde3b38c12902f0f6c40b4b2f832a5b6a3dfc1f50f7e516a40bc40901a2205cb38904e85b30ed416c4b25884a40d257fc40715c70c749cd4ad99cea078c7f84ac58d82146c8dc466b890619aa558c6c117352a6e54b859516d106ee20181ba9287250c2ca859117f127b630196f10b2a27b232dcaf90abb164463e4277963e1b045ac414984ee0522123c65b0ab907be0f78246918f1d94463445b8762116a413c41b104d1dfe20f877e8347176c0d149358eda24d253cc5cd1c11245e1dc891685f30c6c17c4a698a3e361a225c46f0895114e083845289b3106426c4a5d8082014a528c4331bd526462018990866b19a419a4a338806339a518c3ab209925de1fa8976945f10646724001892e000250ec4031ee123f620a88fc9403038406f49dd882e106c20c8b7293a7105c20c8b708d270ecc34949c182b65b6a3c0c713109d1d6e1dc83f12b81057e211815e8e27102c028470586162ab2374c417061613ba349c3f52bed193e3608c688b2f0fcc63541238bfe14c41ef927d01e6048c4ae43df8bba17fc1ef80cb168512962ff89dd094a032c05f89cd047a089a252c5ff13ba06043d6823d139a092a222c9cd15c50606206818104150f562e58a0085f32fd41868bbe849708ac1ed8a51168507361fe921c82e7100c102415183821c743ad414994ba03bc51e4051911e092a020c9c100a2101c0a8814926be37a402080fb0d8e296c4e88f19205e0be4ab18fd082930524020805102a237a407d8603039627dc54d8d870a5a28745198def03990526020805102a237a43b289c10d8e03ec4f581cb220a1c4c52d8d5f0f0205ccacf87fd011602443318a1102925a7a0b9cad30dd205ca0e5d60b2ac505ce258862f146105460a881cb0082014469684a5088905460e5804100a2101c696935f0d8e2744ab1804102e60f548828a690dd22e640a844a5a90e558c930871700de58ca125d3b30c9d072e02080511a5a072c298824b0b2e521cab1871728e6196c930857701f612942d4846f144213422cbc04100a234b40e5844584961b1c38283d589061a64349424b8d8e180c04e8d870a5a40547378921094612dc25790072026372c7fd41cb80a234b420381cb2736558c55880410e25072e4e98051080e0f54a4395630e2e51cc32d92610e5e03eca7e8397145e18d431484730de6134412581ca87ab014469686c70082274c6f69105088a0f5493d8ccd14b6357c2cb87fd09861c94569857d2c8e48b22cbc04100a2101caf8859700c6485450b43d5ab3e2b4c37483d5031a3d247a2827b1c91274e0208a788dab1b544e94ab1889210ac07d49c19a5a0142389c6c705de296a349c7130d25165e1648b25268a56cc4e0435586aa165a54dd5c902fa05b44558017142129ce39a8d0294e316a491a4a5f9812521c2694a558b5616a42bc42a7a4820a9a522c5fd2a9d28ce7e395a31fd528bea439563094a15f2511c5311442144c04b40ad854a02b2510c03d0072155a153c2a70d89144e0318067275d010602880410a26027a4bfca95129f16445a5427781ca039c5b9422d803e0044b2b822c84eb09dc750828d04e91e0e3b38c7482a3054481447098ece31f2335c5ab0b524192289c51301f6014469686c70082101c3018ded0f0614b4335935f2ac6)) (q (ReplayFast.packedGroup 6 0xe141308437018a035c16f8a290ae6339453783f7081610dc19280510eb115ce21b840b00822974301877703d214062c18a7e83d31bc489d93a30e661cb419d95f281af0e142808a5c818b05dca0f92a701ae03142d482bd044e30fc0f44501882e0c4c27fc51f10a50e164708a6511c20fdc20b8261086e0b7c51f843f0b962d7c36d92ff145217948e08a1d1b0e532453f434f8de25562175c8f31875098613083f70eda172c30182eb1592285c55e8865190a520420b864910a6201428c8521111e2b942c1886315d50bae13082eb070a2f7a175c60305d60d3c53242eb882e1db430183132902200c44c87dd0b160bac3248a5d10ca2c3c2ff8bb1187603846af86bb24150e16301834f90ca162c32443478d3e21b2130c261142e238455e42618eda172c1308a6f166a2fa48808bb90543162c52e42618eda172c21b8603116e162c405864914ba20ac1918a3f068e1d1c969870f04c2240c52d42618eda22dc20a83b324c6172c37586510b1620141fb8dd320d642744678261070a1b2c3e982a110fd0d1e21b858b14ba28fc191876d0766180cae2432f97c6143c5f042ed8bb628ca175c76d2631085e0fb819705d2085c17682eb28150cb656a8af70dfe2bba181c1f7083e4e1c3e287b90fa60abc65e427983f61cd421991cd19ba4b545e8923884bb1bfc9e5423586561074b318500825f174c43e412988464e7a090c5db108d03b62a58d9d019d009e0138c3881d3485c27f4027846a009c090962f0e564fdc18e830713ea2f543ed8c0f16aa320c1fc829903ea10942f893190faa037c44e889f11421fc407480ed0fb20d3cb3187d10fc20eec13c86af0d620cbc196825d0172189a090c235004e1cac18e830717aa303c6418d17172d009e61c872b046a0c740138a3119f24b543b891cd2696341c6d88022804f08d49fb8b550ba607d418e872b172e04bc09481250242303c21183070ee2038460787db17aa10b418186ad1b621d2c8de875f2696009a097c235172e4fdc5aa81f5063a0c1c1a38527025e1dc42b94347981e108c077823527ee2d542e98c0f063a2f5414c87db060e1f7c0579217068e3c723efc235063a1f6c69688be8e5730e411a87df0e564fdc18e83070eca58bc363842b17aa1f6c6078b5507f20a640fa87d5189e4d7c1e895af1d2a2bd4825815b26da3db23efcc390e5608d418e8765085611341f793f7239a1aec1838bd5181e2d5414c81f50faa4f9c627472b846a4fdc18e83070e5603843ef8c39160258bc5ea8b97181e320c1fc8299084637546ca87d5269e1bd43f18c4f06521f2c2148c891be11f7e61c872b024204a411a93f7063a0c1c21680e116021d945ea87db172e303c5aa83f90532174c21183030d5a1d2c8de875f0d761f543888c4e8e5708d418e83070fbe1d94b1786c717aa1f6c5cb8c0f19060a640778dd51e461bd49b893690e551f7e61c823527ee2c043b2831d060e1f7c293812f0ae714645ea8b97181e31cc1fc8299084603bc2f985730d761f549058c4f0fc647244008d4318fd15ce63987db0eba508c8de857318fe16a42da847f09fe3c7a683d2410c5245823efc23527ee2c043b2831d060e2f543ed8b97181e2d541fc8299084603bc2e983030d5a1cec6d88f251a0e1f549058c4f0fbe47243ec88bf015e09e2683cfb3063a1aec281875d28463c7c3918d9b290e3c84721827f1e350c0e14c83f905821f5c3ef832b24160c0c6274235846a319a1a7c3fd069d26960d095bf29612326195825b270e0684adf48bf9b3604d2160c3fd111e0b02339c46f0ce6472a3f5c45b100508d611a8c388ce7136c27d95c3034508d61db823487bf51b40d688be846b0f7c11a867301aa0fc41838c0f0fd6105c5aa87a50ba631eca5e93d30bb62bd435689a5190610cc300923919f2561c0d28d828fe32f546078af5189e0a64a7d88c919051fae1f88c0f082e47743d2880318f622644b09319190519ce11a83df0fd60ee4339892315e919ce5ea8c0f0ce61ba23f5c23507be0c1c1df8805111e46643f58bd5181e31ec4b0888519051fae1df8673900a223c3dc880307e22f546078b55082e0a640fa912b1a0e52ea11ac3df060e53941f8843f100a223c8cc8673046a0ee463d8d1515e919ce1f894e5087e2014b1f823487bf30e42298765076e0f7c33992391bbe33e466e93e7032a1bd4386870717aa313c5cc832b101e25ec3f88c7b0fd644146ec8b548ce70edc1f88307172e1064aa18c0e87bf0ab418f429591be0f7a12ec25d05fa19cc14a497b89f646c423b897a9c13004400681ce99f304a496a4bd1a6862f42518c12525a90886518822119f128c625384b3096a3ae241dc197146101a6034883b0f2d381679f81d91c91380676484a11d8137f603881c68eab49943aa86f29a3b003c68e4df3811e0224014423587e2303c11a8b969bdf04d4ab98e829bd7051c8f440f781ee3d040ec8e4c9bbf048496a4dd198ce373e1878c0e9b9b385c9094189801a0622681c4191a06118a6dfc1b1034e033212ad34504aa36e604681f29b6f51ac83789cc9b6b573c0f44dad913a1f146d64d7387f20a646b94db19bea58426d7c7c50692598a6cec33d02da4efa6cdd3071b7d365621294489b23146409a4d8f8a62338a6c6c52726dd13fe6fa940f09fd3626070934e9b0713ec27e847909ba) (q (ReplayFast.packedGroup 6 0x1d5a12ec25d25fe2d6497f855d1bd210aca0b8765070a442c18380530fbe28a439488a10fc2186a3efc42b02fe1bc466c91292662210cac380988c37160c6eb825b1661157621583212215097697f8b3a81bf031412e855d0c3633843f58a950fd62d6430d87eb0bca10ac2028449063a1b0498c889f11421fcc3f087df080a10ac2248307084a17fc4328ccd045203840ca80df24160f2c4388b088fd74fdc30dcd511675157612e80c50aba1d9470380c504ba041c2aec55d0c361d5e4798a768c3731a42aec4050aba2be454a82a1142e014c70591052412160c553455d880a157430d8e0b0542014c47986238b0e29fa30dc55d11e628a22aec405060a0a845ac43058b16014a150c5df2596188c108425d84ba1d94703810684bb031412e82a084b30964182425d8aba2b7c57c931911421f8444e888f0d821094202842b08920c742e6820103ea100c3a086db04ba10145568b752cd62b5c12c8337129a186c456425da632227444787410db61d0c3568425080a10ac224831d0bca0e44b5a96e3108611dc4e694db044a0ca419b81950fa60a645528cf104ba2aa2359c86315c918562e093ee8abb15746349319113a16442c582ed98be0bb4632455d8d8e157436093191fe2185444e455d8aba1d5c1c8c4050856112418e96b50de2333442189cc85430e444e88391139e310c1508b8087230e4454484250d82285c2e686030b1616448dc864914fe143c6c3439191e62be44798c4305422f62154c6510d6508f6290945e818b08f40628bde82eb11e423b8390818b031411e82a912261fac91c92d501e20af40468b2b02ea07ca3f5c23d0552244ca7d923925aa306c0ca80e10fd623f24a1c41104f124ce5948583164d07be4f78e11134e05a42d681ee922708f475284370c061ddc363823d205e1b0461d439581e603c49c0823b072a2732154c23d0552238656488bf8b1630d2154c23d159208f4154863b0ed71644617463b8c021cd40fd85312346136c38780f50d8a1a242bb42a9847a3a94154823d018a18ec3b58acb0b1630da3b5c8852632229440688bf086e16443b588e1220a032c90e955b174d23862c58b288c7718ec5968acb052a1644618463b8bce18ec442876b0b2222fe546910515451dae5939105175918ee298829507ee1b04a3f95c116460ecc54642a9847a3a9411e8c3b07ea105c360863b159108f615480c5047a1dac3a5c4330c021d2a3b5c17b0ed521fe602887d8b06302a423c8991003304c6c08be88ed71b1c3b584370c061ddc817892509061c6e2c18c04890736ec1a7c40b03d108f606282a9047a354458f423d8552031411e834f0eda11162228527157a162c2ca8bfa869f0d3c2c58591180111162228ab90e32162455a44458b16165438c8bfa869f2adc2c18ab8847b0aa4062834f0e6a17fc0fd870f01ea1f5407a870f12861c6c293823d1a0e490497280d509061c0c2be925b08890d3ea39834f0ed71dac609434f908e43e40a98beb069e054c1fa8801087a078455e4801900221b62c88c04908f1ee44028abd0d262fa2400c34f143a2ada3edc51b26411c1e21783372b5d0aa606287070c0210cc154874ba5aa48e4ac380f11aa636e415e42a985521d2c3ed9105152a44143efc58b16a11f6e0fd87350c0203d438787d50e9644144bf474b99ca1d2c3ed876d082e2b5c57883b1061e33f44bb8a1d1ac21b6c575858902a64cc457247db861e1db420b8d61126a054c0ae86db0b1631dc99887da8e97180439a81fb0e1e03d43ea874b15d60c3c3b68a1d23511d2e07a86bb03f61cd4300870f0faa0c3c3b68ce5082e35848d4815d100631243ee87ef04b60bfc17e80e1079632640ca887085531db46a882a9100219ac1fb91a9100a202c447882b12fe172c2f286090a32218c3ef874b1525200615481fb0e6a180407a870f0faa12944bf466b86162c42154c2a90bca19ac37883f50b9a105c21b88010e0a33fc6b0843f23821ab40a988050a325aec3dc96ad236120063ef87f18a4e1c623efc58b0fb71654638466b8b9a105c21b866b0e0a2d7c6b0854515d519ae2c589be8553180439a81fb0e1e03d43ea8d0713da08f607a870f0a4e1c6c3ec8c99037e033c27d8473047a137495282a909fa19ac36247d98a4e03cc4e680cf13551f568d1850f07861cae941925a8e532cd46c08b508e0f10dc083872b086e180c39487070eee0e143ac8ff68fa32ef44b5475f8816014446847598762314a394c7070e5610dc30187770d8e37b432d872915f21d5e2c58c80854b0a9495247298bfe1bc457485310a1e2acc39481bf233615da3a5c5cb0b0616245488863151d1cae3b6872b17b21c1e21b86030eee35b20bdcdb702f61c1a395c30b086e180c3bb831f1fc91c1e6db81af011a07aa31dc5e72b8224e40f096ae8a7b223c4314261861e0ec46b74103a472069496a893d0c021cd40fd85df12de244c055c0ab0b8a14f431a863b0e0e24ca06bcc431761031613080c517be1db452d80d7070a29745f4841506360fdc2e585e323822d7c08185890b06146436d86ad17fa4dbc60245738a6e30121c2c40b03f610bc19b89cb0eae2d5c13240d794b62e942e5876d25fe2c7c67b841b082a304c6888be8818b0e1452e80c514ca105c18985cb0eda214c5af81030a32148436d86ad0b0630b49b78c2e818b) (ReplayFast.packedGroup 6 0xde6483809302a62cbc0f8433b966e2e9452d85e90a3e517a18ac5830b1e2fea157c38303d1097648c9621125e32cc2dc805883d3037c1c282af04ba2fd418a833b0816180c3bb81e92c162fa218ac25d18260e1412e8bf5062a180c3bb83f724ce266436d872d0e660ec43d941e983d2301219dc33b17d2160cb058c0a867719241bc431584ba031406f8385055e2fd44ee83f70816172c4938b730bce0c545b5817f0de244ecb5d953327460f8419d8b652cfe498c37588272b821ab434f865110061aec3558899027e321c33886f910810c561fb838506f2348457d8a1d0b06209c5b6960b2cfd097606280df070a0abc5b88bf504ba3484205855d17d203141c28b7117ea1d8c18a8c0a8ec7037c0628385055e2dc45fa87630e1e17f460289b904c6372c8d7476388160974690855d0ec62fa22aec919032a43dc2ae87c48ec70974324cd21163e287447e43798b06297212eca5d0b06301466c825d17d20c561fb85e903420ec451742af81be36ec1bc80df018a0abc18a4391866e10340bb941f13ae36d218acbf5180a0e4443e8419180a0fdc4198b1f143a10fc18a8ba48723180c3bb8419147e0c8c49a83910a8a05dc7b145a78a161fea27bc5cb0f850de60628b70855f36ec5b884f7180a21f45fa883310b610641fb81f7174a2c7c5f48b83143a476c88984ef21ee0de43fa82b1055e206227bcb7117ea10641fb85cb147e049c21f8cff126a146440186ad0db6444c87b81950ec61c3c2be872f058e2e7427e84f7298e5b222c0cb211cca2c522b9d1370b5e05dc0fc840508520cdc2c082cf25dd115e10e844580aa33bc101439197ea2c7c3d78a5a865f17a43e640df97be0cbc06f8383166d0cbe06f80c5157a0e0c5b883910b16164422b832f1802111458d432f8b2216541c885730b221654202832e8ae72c84603867917fd115e2c885950b160e4420286030c92304c197c457065e169c2aec7ab163d115e2c88595135e1f1460286f10bb628ccad98b168723180c9fb858b0b2219249b58c0481bf037c1c2c76d17e9037e55e80c501be2dc45fa8a79163d09ae51f83231a99037e705886c81af1ebc54540c5818a035c06f826b17be05ec5fa842b22160c746dd887e84d7031406b80df17be2fd413a855d0fbe0e14135842b282e37a402987650ae6200213ad2ff163d037e06280d701be2f7c5fa8abd1aa22c7c70387650b2230141c8844481bf035c5ef80df01ae115c55e8b3714b61f643ff804104e91ffe58f85cd1206213c3dc946f17491f662028e0b05421d8e38d805288af0e0c06f42758b16302a06fc0d7018a2fd206bc2750c0210cc06b84572b0e48e40d280cf25aa03c415e808d01be21943b88ec7237a113c04f8d0719f21f646d88ec51bdd115e13a886501be34b4470427581be30ec06f88650e96035c22b80df01ae21949fb8b2b03ea09d4432931911421f8445286c1084a10ac06f8bb105320ffc3ff83292b5e2dd460d427590ca037c06b84570e964fdc61d827501c2333447044df8b162b2213ad3190d82228444c87e11762109490587f91655035e06f8a6501ae037c06282750eca58c4612427581ae1d8c06f80c504ea309420394fb2472069421986012b0e4b5439a81fb194a511c1f686d513050bae0fd89a7081e013c8939587295a27fc36a820b07da523c932935284eb037c17540d781be299406f827501ae1d940629661184909d64568763018a037c4898c251bd2014c30084330c061dc476391cd0d0e53fca5386c51a0e137cb27858304e9244e45680df018a342461248ad915a037c06b88d7864223e2456c0df018a309c9048ba890cb037c0628c249087162c541476381be03143b18ac90c06162c3248d2d18491d8e06f874b05d6299206bc0d716551d2e3b38c3a85275b1c8958b0684eb2c9c5d68c4314c1083e8ff92c88047008c9b4829281bf037c3b1874b01be09ac42180c501be1d8c53b840b1a224b4c28f88ad041e05fc49e80530bc61bc44dc9533064a21943b291cd19ba1ccc343869d0992131413a48658a3e2cec2e688650c1122b649e8871871e014a432cb33109d210e06f826b0ec6037c06286010866540c59d8a7718862efa3b1c0df018a0e0c56f83830ec6162c632476387061e4c300873503f603d438787d480eb32f468080af00e9120e01685631fad0976388876281bf031406f825d0906210c215910b063a37a46dd8c810b0631f2421c4250bce10ac8858707063a0c1c202844d0eca37a46dd88430e9a219445087e10b0631245e686c116e921962f384250e9a22843f08925189a096c17e82ff0796038446b91f6908710ac885831d1b761c1c42186ff0b063122421c4250bce10ac8858707063a101422687651bd224943a788a10fc231345ba8bd28907180c3bb84828fd71bfc62047a79b023102241c17b0906186e632838f8b06317a12ec0c501be097430d838f15121fac1c288cb071e10aca0b8de900a6178c3b2910b060e1014629825b0b9a180c363851f01ce240c7e387a7109e14b403b8d931bda567c19d8ad28fd70e3c6218bd8871f15741c288cb0fd610aca0b8de900a6442c18386c7084a1d9453786c126321bfc12d889f1142270c84787f30fc2038439282fd259242241e58195071d1fae21594170eca23ca30dc0c50c3631a23abcc5f0e53152462c461b820e)))) (q (q (ReplayFast.packedGroup 6 0xd1429b82a712d6020c2c184451b762d2a222c345054e160c0288537080636ec0e8844518bd020e1c1896b068a014421182a70bc61eac2c48583114e10042ae830b1fde020c67f8b5f0a322d3442e8b468abb0d142ae8050914f0d1415385830b12014421185e30a6e0744201898322561b6c222834500a214dc3178c612992316a222c6e9228211123d5c96b068a0a9c3d585890b0610141a28537066e44ec02882a7114e2d2c1a28537080a0cdc89d805108460a9c2f1882106f231ba453ca7f131e2d2a3d5c345054e160c2c4896b0a6e01446dd84230bc60d1429b88a7131e31b41bc8a7e8f531ea43d5496b868a0a9c29b858912d605fc37893311789263e4c7950e9307223444a911321fe260a222c5cb083217a45c18445196d260e10d8445a22607dc10e8233088925fe9988a6892d7160c5e6494d971a160c5c9432f8bd21734614860908320cba493c52708b11b762c18b508563024c69483e127d905161ff912b1a021b74158814492271f0c5ec48fd8f862d6247dc4d9087d238628f89c4917b204c8c7868509a50c5e18b8848915b136c56948a7969a3994598487d8a4e472a347c8132aea1a3c2be4841a3c64ba21c4c5df241e0e2240ec3450a6d1c7e2d593cc8cb70ffc2e6820289e304ec278813282eb14c40fd85db14e6136c0ba4537908214dc4e783830cb518b631686290e3d14de06280c1054e196c420838310fa14dc9fb840515422be440e8a948a6f229c29b8aa1152a16243f88ae71cca2b3a453ce0b0a6f160c29b487d87062a8443e8429066e229c3db858315d611546d9815329762a5243ecaa10bc621f488985cb109a35f430448a7a2263414a878a1890ff34ec50445378a6e2a7243ed38711aa2832432c76718a51a9635286b884bb101439a825c9083162c1534083882e0c2c37480832a4d196e15380c50b161d8c56f865b15422a543d78a170b0620ce2c487fb95d61f663f88ae48f23160c57547638eda2b7a32dc5831c162baa324d38715ad14de5688e6515d9143e0d08ad68253444c09442a7818203140c980df1726108c2f48405054e297418e850f0fb22b8c885809f07b210b43b2913b16a231346408c771b2614dc3e68dad1b2e086c1c08fd28a1f297457880d50b2231dc2ca86f1034631c2153c0c50182064c06f8b93054e108c2f4834100a62d441bc8c710b1e36ec63b42a7818a03040c980df054e1d945c98af10ece32042168cd12af207244538c4c86834fdc02942a7854e014c57889bf0b2a1fc463842a780a64fdc5a840df81be0a9c0c980c10682143c3b38765282e10b4202809f063a4d7c21180ef238a1f243f08bd90ec6314a287c0410bd24bfc69689d12a362e043e287b928de33221a0c19301be0a9c06083411a5a27dc41986490faa0dde3178b58868303040c982a701be4bfc69689f70b960d043ea8648868328a40afc51f0f21037e0c982a702be030406f8d2d139e16541a0850f0f050d063b3865a81bf4fdc69685cb0c5e47145ac87c50cb614c406f415f83260304062815e830f0c244ca415f9a5a01040af89d1170217a4a8d87c50f7251bc0c38e0b1991057e696860301f60ddc1a0850f14d214b40af8f1101c65b420c3c30d030e196a1bbd36b0683172c1a0862f17810d063c88d7d0b221922153c193018203141bb8341054d1f7e0468d5a868320cc4fb8d2d13c62ac45cd842512722c0c29b8b8c854f4bfc4fb80411a5a278c55885e5054e1fec3ef8a3d143610941a04827ab0a4c6240cc9070a4e024c010813b0fff16640f843778326030406287ff1a5a278c9fb837716051ffe69689e300821ffc3fd87df14751ffe9b58cc68ff728b44798b628fbf179428f945f11e62c123eccd2114b91f568e287cd8806287a3b1c2990612501a375c139274204f2153ca3911e62e3a0c9c0c1018a064c48f876d020e1aac3b294550e1e04442e586bb079e472462086eb1676100c65487310db619fc07791c50f8a1f243dc888f0fc232f43a280af0ec60a9c5df4763a38a1f143dc8d4f13291bae08386ab0eca044435d86eb15be20cc0208a3f132a2efa375c765020e51541ee87350e1e17f408887d50f251aae3b68b86854f0a9c183899e83270304062819318ca32c45c94145828a1fd2176cb4b0b1e2d120c9c0c50182064c65882ec8c9318bc63e42ed83260bb4581837713ee2e3450e830f23510dde2e68aa10b222e3429885db06ee30644688b9a85db4dac1768833198d0bb60c9936b171a172447d8a3a83272e1c3248b3b238a100c2e687c50f72223c17681930e8119265c3936b18be192441988bc8c934dac62f85c9084617a40fb804114ee2efca8d829908021f142c887d3111e2b7c19495310e8116063178c688ae7354c1b8455d8c5e2cf21f0c88d112a444c87f821b16de52ea1bbc5fd0e1e143c29883c30aee466c8d7433b8a362e2a157cb8706162d8213ac51f147507a61f98d6881bf176c60c40c180a22f7a010c0930041014606f80c503d20abc13a84050b962cdc60985e716e2109c19d8d21063a2c7c02887c5109e574c6d18609032a038428c81ed03e204e41bc808701820dda19dcb7118262cdc13a840514ba0cec40e8b371cca2fa219dca5d1cca10142c1833b0b022c6419b913a86771b442b98be284eb2dc413a8dbb180909d62f482750676304c213858f17fa) (q (ReplayFast.packedGroup 6 0x55405990f7043a1d342b380eb001649ca135c7c10c1105161fa82b7065e200a084c26b021205141bb8bcd07ea57ec3dc8805076e52321bbc26b021205148ab8835180905160418bb1010630bc1fa84190bd207dc0e885830b1e30b404987cd143a2e0c87b821d291a13bc02a83e102890426135864507e210643358109163d0d9e1bb8b1e84d7008c0418b7b04862e34afd87b9100a09ac5b042af855e2dc2135c6e916e1090e0118b0283fb444c44c89a0835706440fe854c81db11d42ad93710095008e0d5826b004603b430181fb0e6a180421995872472069412b85330b761dc47638e21048653fcb27426b804603b40d5860108661f941354355a9a24602135c1ab04d6020c20880ed247210cc39a81fb073253da135c0ed0356008c0418603291e1044219873503f6341c932826b06aa3264b2b94fb06850d560d695f484d70fb430a92eb2c9d095e2ed85c509ba04820d5c0ed035609ac6f4805284530cac1d596168357008c4b7826b0356449c2da85b328da06b401185db01da180c1f1822903e108ae2dd898c8453481c030964f29061ae43198321236a4962111d61b06ce46020d5c0ed0046020c301826b07c606aca2b8321119623ac83141ab91a20314076826b0856008c2e681ab045207b42d98153271211bc534822a83570314076826b085653a4301802307c623442e6856103560af423b957707ae088c237933102a6079ca388519045725a4b67422387f617342ed81fb0106180c2968a6904ae3ecc4b4822b0446028c5c88355202d11de0768320845708ac2d992712712054c23b8207015e1a924b4c5cd0bc65172135c0ed0c0609aa468c0ed163e28a45ac920916211a96b2786a525490f8e007800d02fa11e41f1837b0a5a00dc95d480182fa11e42ad464581062caa18ad23925aa03c415e808d08661804ac3837a81db03b491c92d501e20af404684330c02561c1bd802281db020c01180ed062a0e5462686451246008c0628315072a32042128925127222745e98b2503ea2d42322c023072a0c5460543959186149c1ca431591a2020c01180c501da0ff449183150c8a008c04180ed0b121fc462246458046248c04180ed018a0ff44688801062a07d42e58d81113a223c592912b0e861b6c3568d8d0c890c562b085cb062a227444787430e821ab436d8d8d11af16245a248018046248c04180ed018a0ff446888d71002172c44e888f22561d0c36d86ad1b1a249e2c48bfc91af15842e58315113a223c3a187410d5a1b6c6c68589162d2346041802301da314c0118c13018a23445ec841d065607d41fe85cb05321fd4446912b0e861b6c3568d8d0b1231d2468c92316b103b62ed912728da25a40d685b501e203b46ce80e9005208ec0469654872b51a4a3583d90729230e29883c48c8b16245e2421187e2249a011c023020608422dfd13908c9040e4918102842326fc4d58023042216fc46b88d10a3e230c2e58644937f084463e49ab842216fc53f48d197de48245dd47ab8d8e28fc191877721621e163608a5a842316fc01185df110a51aca349657079e084439fc73f01b116fe49180228a6f1e146c040238a6e008c04187ab0bc616fc02947ab804614dc46880c513561eac4df8bbb16161dc42e68ff72c0a213c6d047ab948e289c53a83f903ea53ec535832b0f5526ae29b8083135616fe2df92d4935703141f888d10046014c2f189ab148e2c2c5d085cd1387105c22ec31308b926fe01188d1135729fc4cfd46116952346468853725aa020c2dfcde908661c3c07a841124464d0ca7d85be92d7020c5d848d1804622162c180528a6f25ac29b888528c22f32461c8f31741229ea308bce910b14dc0118a7e8fa3240c53b47bf865610743df43158fa22ef458d4023862a008c4538885062a317c06294fb180a07d462489a91799229e5a58885862a221401180c52bf61ee440294fb127a160c4688c64910b0c5449e86dc8fd34d0c932834308220fb218ac315067b10bc19e43158a6e25ac3f4831512d5217604684588fd307d406287e9110a318442e8bee910b031445388c307562212461d46907b206bca3585cd1186054ca1b894703d5229e0fa8c07179e26a462547e9818a07d43f48c6117de229c5dd47e983ea267c63c8c4717921fa4600499f98fa2664442cbb3110a2f8a4cccd81220e0ada4b5cb4b0a6f03148ab8536928f02344e648d1856e2f943748bb48a6f14dc6f488d10b062c6a29bc5830a6e2ce458d8b53110a2c32493c3ab1add1eb644c855c8f5753ec53592d501c21dc404f91cd060e1aec4a38a568a6f51cc3d54023a4724b5407882bd011a53ec96980830ee2008a18ac31503ea249c63e8537179a0a6436083090f5914de63e8de90a6e0312493c315018a37a4493433da8da06b40f895af011a0cf44e649278bca249c2128583124a1e143a749278b06320229bcbcd189235cc63b43159bd210ac29b860125aa48e4ac380f1057a02346028927062914de60280c51bd2304c29b81ad1c1e0c5229bc5e50b062f944928537233123465a58b592632227444791990189217642e88d0914f31746b98c3c90bb2eec5928c3c8f572cec0628beb16b21574452880d0f5619ae3358b1e8f570fc4521843a8abb4c6458f453788424c5a041c083068a0a9c06285371b7611162b0894c81070d1429b92ff0b96) (ReplayFast.packedGroup 6 0x3b43688a2881db00fc03d8093120e07c40b6852708de19cc2678071019d01ee03d946101d904266fa807481db03b453d80c700f603b401f85e9047a04242c480528213176c2e68a33109e361c304407b801600fc3688b450b96002c07680c70bd200fc3688a290a4201ec3048b59109e223cb6386db0ee23862076c109001603b401f80831a5a1dc46ed8fbd02aa16248ae415591ca30d2084c00b007e1b440768d2d021103b6041803f018e03b40aa8c2d0482376c7d683ad18ea31144c8835d113a1f141bb8c7082ab03b406383ff0b9a17a401f80831bb605a41208fad1f7a0eb42c481b1084e073c12787271f720d5c0aa8202849f454c7da8fb3051e04c47d541b198a60d74640416987fe17342f4853f03a230ec2138589130630d42ed81fd1bcd042646b8b5081db002c01f86d1018e2d640848b1e818f002c01f86d10046031c23b8b02818f002c0b4803f0046020c0d8809301da1b443b88361018d06c60b4800b0046020c69687711ab20d841eb4169801600fc368802316061fc40118b8b001600fc3688b030b9a2e6c1a88b7081db093c90b936d01d9031e3f88afc807f00fc5e680c70b9200fc00581691a1206c44898a4a836305a49fb800a82d300fc4b591571621031e296803f89de1854258800b0b023424204803f18fa01ec2ef925d22da031c290844118da05a4455855f01b2014c0f88e650362312230ac4b100462e322c0c4b1133e13be258803f14fd12c600584b109de00fc2c1805313be49748b680c7115512c601f800b0c2a12c4a3085810962172447e44b1807e002c25886159a5a2212258c083007e160453285e90b9212c451481fd2bf51606041802316f6455c58144ef807e008c2c784ef001634242e4858117161f0c50945818b1e29ea277c00b004600fc2c7858314f613bc6968b8b1a6a284a277cb4113622e242f4945e87ab03946a343798ffe07ca149c32b166900fe00593f7007d08662778b8a839f17a40f981f102a60654b6c865a807f073c01f829301060d746248241075a3eb4ae8930726d2567a0e7c5c9007e0a4c1ae81cf120e054c8ab863f1669073e8ab82ec832317a4b6c95fa807f0de414983f90046020c0c891570b9600fc63b858918d9064636e8b4a807f024c2f481cf120e07c40a98195034e064401f82030f6e1ee4889884f043218240708d9086f3008c4a642938016008c0418b7b052617a46968b2b187630bc213858f06f230b2149c0830046002c5bd89330802172c2f481d107aa1dc4060842306f21f3c36d82931306160c61a43d5985e17a42c78583185630dc213837886bb493417996c30126461a161c7110a9e0b0c1d081b110bd073e48380932cea07c40a381ce80f717a403d425793b2225207fc4152da9002e005825701fe32b453b42578046002c12b884d222615ea12bc00b01fe29da005c00b195a095a005c2570016008c42691132a2e2d8212bc00b01fe292a005c3d5137a002c0fc85810e6a0d742fe870f0c2a258c29883c30352095a30ac3d5083203fc0418a6514fe1b8c51f893486bb0f5400580ff00a6160c53f8179147e106409389350db625fa122c35d0df209122c0c0ff0c061eac54443d58046002c07f8a3b063209d40fc85810c2a0f545cd87350bfa2e3491e8963234611e426e89e48c2b008c07f8a3b063209d402989d310a51606041802301fe28ec2e48b7b2332245444a43d389da155a07fc00b1a2a03fc2e580230bca5a141e9891b02d24974069808318be2e1c6129199111a2254889882b0c12163c28c8c590b02024c0708d57043104ce2c78c5e81ff002cb4283d307de246c0b4925d01a634542ef80230c2a17a420c85cb0266038410e8cab22261464401843f060e008409e808727ba03fa099d2a50b0200a428c808723820c1c09946158046002c68a85cb055e020c5c68b7b0dc6274c5af4581a54a356c09a454d884e108c5fb452d80462d8227cc1a71b39090e28d8b8d0b862e2a0fec7b70f7207f4990400b8016090c27c8b3b0487002c121852d01061ebc532915714fe1ebc2f485cd14ce182428c87191b0d14b60118b6108ef518451d424388ee090a27ccbbf28c229da23bcb11137a28a21e6c32b079a4e1a23ac62f17d90f8e5fb832f18b50d462128ac482130a641848b6880170d44005810916762fd41f085cd18ca0f8c23a832f18b10f8e2c08bf487c316243f88c5886a3008c5c3800b82120d4423b800b174a05145ec85cd07c22f4c23a832f17890f862c487f1178905163178ba4801704241a884770106002c1f083e3028a11d441a8c0a87c720d42e685e907c603021f0c5890fe2051641a8bfc8017176c296800b028a0f8423785270186137427c41458a5a0512005cc0b186a002c6404145906a03046058c1318aa05145f4452d8b121fc4277cc750c5e2ff223bcb1f106a2c4223ac0930a4e11bc26787350a6217f4ae483e1090a05b4208c1ff04ad0f8e533882887c3024c23785272b92133c242823a86a3008c04182af16f62d8458189d316e20fc40fa85cd087e3584402835116bd0f5e5bb858916f10cbe21180ef0a3632aa084c109065e317a1ccd11311320dde46695d2865f042459d808304d7455c6124205945647120aac7b70f72444c427826a801705141fa85cd083217a40fb86e90616342c4018d61040a444c44c823302c2))) (q (ReplayFast.packedGroup 6 0xffe3b6899517e90dee2c485830eda31641bd8c5e87c71db45df43e18eda2cea1efc42303ea086c6d796da878b108c46440eda70e06840fb83f105660eac19580ec872b03141a28942845308a49fb83778b161d8a171ce17240508a63b693f71a2a0e3a112c58b01bf031402880df044a25843c84225844a037c21986010e6a15840288adf0b062bac2ed8c57029e136c3b89490844b172c2f18051152a2af48ab822915d6146c3ec40df86ee160cb4283cf220a4fdc2f1856100a20b8c112819504022bac06580de86ef014454a858300a220ca197c1f5113a226441842e381c2237c5538adb156e349c57642dd81de59f2135c05115bd08a6304841707ad05f60288aa0826f18046af40df95e22b7c57c82291669033640e80c515310146005817d000a0c74203844907b20f6c20980d505ba0b8c06685e901be584c02885190272038410e8d930f8901460058005063a101c9fe844907b6035416e82e301be584c0288aff293e05f406684130b9a32ac36388a881bf05f4066800b000a0c74203844907b6035417184130b9a13c409e80e1135903360058005063a101c22483db01aa0b8c356841327fa55dc0be8d01111a226405d8939173502ee5588b70815309ac62f404b81aa0dea002c0a9000a012c0be8bf50faa317a054c00b01aa0dec025800502fa173405483e3024200140be83e118c902a62e6800b0bb617a4301874708ea1b1c3bb8ded015231047328829109a213c8898a3312b502a670c86db0dda0b9c8958265111a1cc434280ba80f703048ab8c04807f0edc61d4005809610640be83f50bd217340fa807b0202001403d817d0096002c066851901aa10642f480a901be024c01f813701c208743e29605196a1c4c61740df865e037a054c04b00f605f400580cd0a32035409980a9065f17341978377238a30b41b0c7130f8904ce28c871901bf146c5fe40cd88320fd42f485cd03ea0332002c3071ac210fc401880522261ee487b821d2d560284017800501790336b418d1b0c12213442791130f7243dcb5590f9014200bc6e380058f32233c00240a9812602a2025c0cd060e012c5c3817d0bca037c0be85cd2d7e105c5b8404b8016035406681fb018a0d141b083df072a4b5491c893d086633e451880f101e60af4025845902650e5630186c70eee2fd4327902e86f7024c29380a988de068c43e84fb19ea1b9c0544361819a002c062834503f603541ca92d5247224f421994fb19f228c407080f101e60dec0ca804b10ba05f41fd830706c2105c6b0843f02c6200c22d8c4886c3249c1b0439582fa033406283fb060e0cf45f58d61087e058c4018899059e05f4066830700160cf45f58d6102a6180c3bb80d5072a170c1e242cf980a4c6463e4193881644ea066c193019a2e1c2f2800b02fa2dc416780df86760ffc0be8b7b0fe2037c4a643ffa2ae1fc45c642cf8b9a1824167878116f50b3e20b82438b9a07ae1eb8608819b002c0fd80c525aa48e421994fb068a03c407981a5057a033404681eb00960084099c13318b107ae046813d0a32002c062834503f605f42e6804b004207ac20b83d7088507ae5fe858f1809064e0f58b8703d6179400580d502fa17344ee8b7115622e6c6d4874f113a1ee416790f90712064c0a9858304850b3e5b88ab1059e2e6a0f5c00b01aa05f41008603018a0d14010826703d61ddc1e2c6c7205e24842c4892483d70f14a3581eb0a72251a0f5c3c528d251ac2ff839503d616ac2dd8539079e0f6c07981ab019a59b21ebc3fb109e58d442b43918d822fd21c4c0c516f507ae0d781ea86f70af43cb437787ea108c2f491c501de1f14b02967c86c32dc449e8c0a85db0fc418793e884ab0cac1d6836082fb05f49fb800b02fa101c18e844907b20ddc203831d08920f6c06a881926260b7433382ed27720954400437782da44ec2c18b4a82fb05f4166d105001505f659d817d059a2c0c1f88b1f0b96471419787c5168a223c293837686cf0d9c581437790c646645a542cd859a4b5491c893d01e603c415e8b51011a160c1bd8b4a859b2c7c30187771ada2d620bec17d196203020bec0c51605048639a85fd0a62258c0d481b308220482025c17d08f22004025835504460b321b0c41f13490d3620c843885d3173c31c41ef83de27e2167c7691c290afe3b18af481ff0fc407f42a79c160e22152c04d059d0a862fd8450849f10642a6423d9a420e4206fc56101bd08ae20482a0839f03045ee407b855a01ea0d8c1d1103905b61a282a682d303241524051868a0142076c41d05d1031e2748794807f0fd44b3402386160d32005c03f018e073c0b48023039e05b407680c70b9a002c03d80830c062eac481851f109e58143b882be8047008c0b680c70b9a00fc03d81cf036205a623785cd1206176c42787b9111e05a20e7c0ed00f6292a0d8c7c3178d05b601f80ed018e17342ed858900a617944148a33109d0426057822a81db00fc01185e9018e173403d80830fe22ec45e280ed0fb5008e011807b16c103b62ed87b9111e30640848990818f01ec005803f0da22c4203dc0c701da173401f807b0bd20554304884f0f72223c2ed846f02d301d460c41558a321c62076c0c701da002c01f85e90da205545ac87710a3e172c304884f11c2223c20f96c7166a1b6c3b04155818e13dc076c03f0016) (q (ReplayFast.packedGroup 6 0x3a43b28079016b102404f966126be278c4328b37016a2e041ca8a5c816b0ab41904079808a1d9466480e913a22cdc03c959d080e310c5c04079808a278c2f485cd01d227443b28b372a361f143dc96cf28de2674afd8153170202bc3848a5d0b121e0c23795c706aa14cc29a80fb0d6a2e6456981690e62157c34684d0809f0c8c51f8f08808b180c022804f057e03a405a805f0609013e1a2873500f202d4300876519ba10cc9f3811103f6103cac389a7009e1b52088c04501d201e452e82df07c21db42c18c5f0a3e01145fa85cd0eca02d48e68cdd0e1a03a416f86032922490435380e72c9e02bc1888292816b011435580e900f2297416f876d0af62fd43e4878d016a0e5469f40b581d20b7c35580e314ba178c3b2854f0e22147c35d85150ac600b203cc76500f24f9c0228d3f0656473435d83e307f203a41918a3f0eda2fd420e829925aa358c6c44079808a1aac05a8d3f008a0f8c07482df0eca28fc0b0805302221aec03c838482c3107c19581f7008a4e1c15987c52cc62fd205ac0450eca153c35d86ab07c603a451f83fe8163162c50b40458eca0114074906280f3235407184231af10116684816101d2101c9ce8a5d04b20d1402284110eca10b4abc80e904b201e45b88b7f075a096c07d859f1e5101e6074840704b234b4216873514ba03ec2cf851f0b0601e46248395180901e618385e3068a254403c8be9075a09540d095a904e209fc7808f1d1e6a38247014079816202d4057853f07f617340fa83070bc60d144ed88d5084601e43e285890f725b3c0a988cf0f0e206c1ca8469188a11bc998822306aa34348e84293a1f62672022c765281a16d42a7830701d22974301804516062c7c28f8d2f015e160c5278b4b25ca593a022c59f0e221d942a78345008a1d543964045a81a1c442a78307149e1cb4972867f05ce1aa402282e5015e147c4a840458b5216cc98a80450aad059e3e294cb155905860748d2d00a609642e583fd069205845bf8b0316c2059c5b8416182c20a7c1498377163d0a7e5dc8bcd2cee2c420b0c3fd0b96167c0b08b1f174a147c5f4884906560c0a0b0c1f707fa172c2f188d508461f143e387b9111e1fcc1498bb9162206840e596db133a0a7c2c4815302c202bc36f8bc50e8a11bc3568354852723543e2842303ee263c149966286931d942a780e9149e19fc19089fd29fa4432161c063038d096668480e9147634b454187650c065b445148a5b072a29bc2a7940d0b5216d48e285830f8a29fc3dc899d149e02bc9728d7f2361072e0fb83cc82cf0a643df40eb88564d42074c0eb02ce03a40b6874a81d7059c12c93f7199203ac4e7853b0f6e444c3f781cb10ca059c161947313c60c268e28b3683970b0c0b38259135e278c21585ff166e55a433e40eb82ce0b0c1ae8b37039603aa161c0e911ea059e0b382591a5a03a440e8c3506122f4c1618c0a861303a412c8d2d27ee2d440b38af1103a30d429d87b722261d942278c9f199d0b0e07482591a5a4fdc5a8816715e214ec3db87dd0b9610b43b283bb0612279c1208c4d06b6153c38886bb078d059e12c842d1a5a03a43b29417089a302c1e881672af23134a4d8c3484b303a412c816d029d09663b6825884f31b6c65442598c0603a448f805f0d5617a4229876528aa0f3c8e48d3f0e1e17f412c8763238e16443e28c5f0f72258c1e1853b231a25c41f042598eca180c22980e9123e2fd4a2a83cf00be1aac0908c5f2d0a0d941f04187836230920a7c76d184903a60a780e90b16273a0b9cb7b030e2ec20a7c17301d2053c3b295090b161d942a786bb18ae2a8455e8aad0532265421191c501de0c1c3e4910d0fc209620a7c14f01d2207426f414f81d2053c1a4422996fe2b5c1618b34829f053c0b9842d01d208a43b2957904f220742f18b7f08222b5c161c4230332270213cc5610392096c1ca8f7503362a820a7c173085a1cd4074881d045215843b2844f0c0233748e692d304f248e4a4886f507de0654353814f05860d262c58abc8587171c161858b15ad0b0e20e834903ea1de416143499622096c6ae819085872ab40c8c30906f5059e21682c281d31d9c11480e902e61d940b3935f07a2335ca01874b13c6332459b842915fe178c5ec8241032206541cf948726ca3dca0c8c241084606441ef87090583376c7d6416781d205cc0b38765013e0c743a58dbb04a3160c384416782ce2cdc4f1839510c9059e4658b3701d7526c43240e982e610b43b2844d07a20b0c0b98765013e0c74128842d282e08a4abc841101d22fa40608377174a0eb46ed915a81d307d43b2842d089a0fbc04f831d060e505c0e883c5084603a460d898917624e1c12d82990f8a3f043dc87d307260cc42c180eb02cd03a62e680e9072a2ee2074c42303ea0a648e289950f8a1aec3dc9663058246f465e94bb06921ab42d485b501d25a6a208cb1f16562cd41ca8b0284a310b4a0b94fb089e4b4c96a9491013e0494315825111c50f163b2842d282e2dec04f8307063a11345b083d106f60b0c5bf437b84820a6420e832b075a1f5c39d87e686ef2dc45f480c12cee30120b9c37702e603541bd4395875a0f120b9c2290c06114c3b283950d560f8c0b9854f0d761db41ff830917e905ce11487650c06114c1ca86ab07c2173469f93870f8a1ee40b980af06f5) (ReplayFast.packedGroup 6 0x11404285cd14f2162ca5e8a5d16b50216002801d000e01140428a5d160617a41118228810b01144748b02803b02d400280450b9601e429d87b9109e1f42002c005003a18040fd8735008a02c406f808522ae2bac578870f01ea258c8d18679037e1caa058c0b1000a007421981fb000e0d1405a8735008a48e496a808501ae3214496810500a6297407a947303721fa2082c04522ae17342f185890c122b9428c871915d5035e0028a16810b001404240b1800a02d456f40058162035c2e68045001602d400283f114ba178c3018105020e03a4304884f0f72223cb67899d0e821d0c0a980af0db61ab4b2e4107808a01ec20b83d719590416022800b14ba160c2e685e314fe296c20b81eb01d301140aa8a6881af011405a8005001629742e583f10bc6001c51489c3163d02c605a807907fa172c02280050c0602c453b85db195a213c3dc888f18322674084874281630114002800b071e297203cc0b5000e2cea00ec04500f2014455085cb008a01e400e85e90162455c53386090a36011402887fa816301140288085800e2a5203cc01d008a172c0428a5d0016285c7d08078810b007400380b1010a2a82058c5e30b960fc402280b104ea182442787b9111e1d043a186db0d5a035cb67899d02a602bc08340d7800e2c0a058c5cb008a3e842f180450b06172c0588a670c1229a40aa8a7e8163001c5144085808a285c01580d6803b02d4022826b003901062dd88fe803b02d45c38a77016e2fd2003c045003a034c0288175068a172c0208591010a258491c8c051236480c20b804708c6001c40586ad0bca20ac60a84fa810b05d4020801d010a004c05885e50772172c02280d307e221dc231880510161654447882b0e82182436d8105034659f40778bfa8163162c0204085808216440ba8085171a01042c88175003a177c0698c770e1e0ee42e583f1008a17a420c948d145e001c40581950d5a20ac16389a30c11021602288e908890106022801d00a205d405a804112c2441407484170e0a2bac3718934808300740ba804500a22a846588abc803b4414020860102ea07e439a80b1010a0ee42c881270b160072093c04502c20942042c0410c0207e439a81270bba057c029870f0a62468c4b180f528f602142bb415f824e01040e5910502ea057c05883f1157a01142e59481082e20144298589111e146435941278082072c058804515d6095c8cc40b18082072c300817503f21cd450b83b90b2229fc058801d80a614c48d184dd003902c602081cb016101060208175008a44140938a3b00f20ee411c8251969e0efa11cc31916c1049e022800b02ea17a4111815f1afa049a111c3f1077223a4517863700a50106111804102ea08a454f80788453172c022841911c201140058a7f122e285a111c05302ea160c8828445008a002c4748aea842710c419f417582ea084c11180138e1e17f40fc87350a62468c2bb84db09ba0f0c00982390d125a744b84223816a05d43c98222842705d405a8c65016a011402882128447011413541cb886618041a28735008a0bac005417583f21cd40ba81cb0bfa1c3c29891a30786137411c895d249e46020e5c0b500a6072c109c58b15bd072e0ba8177808a46240054175816a05d40208045001624aa0bac0b510e105a602282cc82c329fc18c8bcc82bf285c18c8aac829f2cd45a885fd2c9504160698519067621f426e81051725044643e84dd020b572423781051be6278411c401d83f617f439a91a302ea40f48c081530db6007207cca5d001502d605a81d1103a03e469688be81f304449fb814f01f234b45a840f9808a02d408893f703a220740ad87711a5a03e49f392391b9a3d6207ccd2d016a14ec3db9113029e03e45c9414f8b1602d2088c0b51a5a0c1205ad3b50169041e02280510c06597422240b78b9601140af40b5816a234c07480b5018a011400580831a662ab454a80b7142e037c6968af0816f07d414c946f0f6e4ddc3b893e715ad02d63b88d2d0bca0114005808300f203a40888299016e10045789405016a2b2205bc0450016020c564804500162a5403c80e9022202dc35d8106822301140058aac820f47141b98994816f03a4696875d0a9e1bd405b40e9808a002c55e40b7808a002c54a83fb00f217945788649016a1f141e582992c0a4f1c55240b58846072c1144079808a002c5504045816a01e402280c50d5502d605a851f00f203a416f40b58eda03a405a881d00f20b7c02280b7081a44142ef817707c6084c0578106816f03a405a881d00f20f8405b83e314ba01e42c185890ead02de074807905be011405b81079b7a030205ac079008a053a03cc0790eca02d40838e0713c5041e03c8107016a03a440e876500820d3c1288a5c820f02d45c080e900f202d44e8881d008a05b4060898f25fe332205ac38300f301e4022838880f301143a58107016a030418880e30eca03a4696805311aa1f243f087c70fe601e4a8480451835041e08380b501d201143a58d2d00a63424595898f0181041e0228bb0816b01140748a6480fb1d94a0140798342264a022c045020e01e402280e90eca02d203cc045199201e44e7811113c610ac29d87bb0f6a056c2e6804501d2274403e83bb03ca181c2c5819500a6297458e8b8101c20c5a088c079008a273c664853b0f6e444c1844079808a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d651d8a5b03ee02d41fe8a77081250bc3ba935f220a2a243c280750532378c53740b5800a2e5c0028c0f000a02d43688c66816b02c40098051000a342421180e30bde2b743b29199111a444c44c821f0ace365c64140b1800a2a12054c313082e5294a874085800a303a041ca8500f7001456e87651ad101d646e8a4080a3001463d4045a20a28fc191874701f61b1c1c88f33120228d43a386c714a61e14a0d402b8532375200ec0051905004e0028c66801706b489385a922d6083c0f8400781ca29aa002c0130bce002c003801d018a011400285cd0a761ee44278609026601ea002c0b5001600149fb801d04560c12002c00b003a03140028085172a20143dc853b005601143d68802800b00ac00581d1000e00740628005008a020c5fb8c0d164217344b98beb0382164438b9425180d00ae002800b000e007402286030d8e00ac0288777205e249414a886c80a300ac002800b000e007406280450c06297451f83230eee2fd41dc909e8057162c005c02b0016001c55e400b808a002c0288a5c805702a400e80b10856011406f85e3018a180c01580750a3e53a405a85cd0c12213c3dc888f133a02bc9d9964e816b001c58f40b1808a007406f80a90026178c00380c5010a106c03a851f04862c7a03ac00714b500ae03a802a8153001c0b48abc8027001c0094085800e2fd203ac101000e011455e80f9000e1c6a015c007003a011406f858314ad001e022800711e600ac003801d018a011403a8085020a179c0229319113a228c447882b0b96011430485950a322d141fe8862810b0014015801d018a01144a7853b0f6e22642c882ce80eb007403a802b04564fdc4214075800a1b1c00380450c061ddc6d2402b800e0114479801d018a0ff42e58045000e00ac03a80850bce4c6454a889d11461ee4447882b133a5b3c3a087430c1202bc0a987b0810b01d4003801d018a01144e340758056001c212801d018a011402896d1010a0ff403a80e919a902160228051008a002c2808a5c80eb5b4421280450d824c641a891b9113a035c512402b800e0114479807527ee00aa03ac007008a00ac0289105008a4c6456f8705197d00ae0b48a16800f0074062804500ea16441fe8007020200ac2c58a5d00a6021405489290a7502a62e58005008a32b4589884f10a2039c186888f0f46257c3a08823168d02160028045114e2d32015c01d00ea00ac115858b068100ae003801d018a0ff42e58005005631a2003c0a9010a011400e80c500ea164400281d1068a31f42ed8007019a056ca8a86db0162363c07540b1800a3202003c01d008a089400340a9810a007406280750b96011400280b5082e25cc5ac4085810a001403a801d0b16001c14a8c80810b01d42c880b080eb021400e80c50b9602a41a280450016014452e85e3016e176c06680e90c12213c3dc888f1322306498a8074816f0114028800b14ba160c058c00518f902a60548177010902a600e80c5000a01140b48aed0b06466457988970456203457086e9220a2aba015c5e5082e011422e401d808a0074028802b01522a5c0588afb0b222dac3f88a9a816300ac00280a916e6179c022801d00a22a5c06093f716ce0fc41dc95c1000a02ea054c02b008a0074028881d16f602dc05880a9084a00ac0028045017624e444e8b7d160504161f3853a816f00740228051103a00ac05b8b7a81af146429e40b7816202a42f3802b008a007405b93f7170d02de360875a81630074015804502f902a60158005173500ae05880a9018217a402280d7016e173401540b7816e02a458f40b7803a02a405880d710da03042f4804527ee041408380b702120fc41dc95c1000a16544904109a7ee2fd2083d3f7018201140028bf107e20ee449295c0820b030402288e917e9035e0548045003a014455e40b1802602a6022862f008a0074028881d016202a406b80051875035e653853a816302c4066c00516b102c6022862f003a4fdc0228051103a001405880b4816f034c2938110816b001463440b1815230ec02284230bd20fc41dc82dc815301140288085800a2be2041c0050b162afa015c1fd0a7500760028045003a1b5c015407987e2236a015ca3b003b011400e84f70056004a020c041183100ae05b801d94b601143178006802700146094007951200160028045018a0074028881d16f6011400e8051103a0014003802b14f22cac2c58c3500261daa015c04500a22b2200ec005018a00740d88b7b003a06c403c401d800a03040038417018a011400e80cd0016297451d831b09fd007600280c1000e00ac00280c1000e007403c881d14ba160c2c48a7f0a9229ea03cc007000a03040158a64803b17a4022808300162a8c0f48a0a800f001405a8045000e014440e8c24800f001405a8187000e158400280b515be30942c487290c35001e00280b5008a05b452e800b15850016003801d000a01142e68973082e14ec3dc8805056e29e42c5807b16e2302c0a88be8800f001400e815b008a162c0e88007068a02d4a8a86db00f2176c632853119c6258a03cc0450151007603c801d008a00140038591169618ec1128b5080f3001c581800700f20fc400283b9008a16445a585e911d223b45178195029d007600380b5000a007421992d503f60d1439a96570b16014c52e80f528e61fa200ec01d000a) (q (ReplayFast.packedGroup 6 0x5920afc7370e7204fa0aac7b3186505461fb830f077a0d32010c00502a200fc0108b0116aa31fc5cb80051872058c627815502bd058e00280ed181d0556002802702aa00143888c39181e471410287c50eca1ee4a06854f2436293c65e94bb0b664b9405781530aae0b840248e0282bf001461c83f717aa057c627832b06060aca0afc00517aa0fdc3888431181e106407791c506160a641624155800a1c442f78419187231ec0b191572db61d942c28195149e1cb463982130d361bca010c00502a200fc63f80052472069430084332b0e009c067802118e6161418a8c7a82a3001401f80270eee114c6e78fe4824300145aa404ba0d6204c84a403f8c8e012c0908c3b055a00fc29482412cb23eb2090c04b024205443b48c35055a455c63b8241076e0b020a8c133083607d41f982ad0ed2053c6928b71055e4c6444e88a5111e598c406912b069610ea0a7cd2516f504ce2f6841b03ea174c3b48b8322262264ae98da31b2e50a42b485a682432d645a8813302422c0a099c7691a462c7a025c04b0a52349430b876502662f645cd80d50832352c01f86ad08cd04ce29486170eca34940998bb116c208145d241338a52185c3b28d2501aa352c356813316f618bc5ef413388360edc233412787ea2dec2e989831a01012e0258b5102430cf45ac8b2b166a2c7c3b4830f0421012e5a88b0316560fc429486170eca2d6458880d51a961ab458f85ef01de1b0498c8d55114216842e7878d1696145c025847f1689040e2eb8dc881b3002c02981110bee1764309876509ae020c8828a6501b2040c0b28c5509b211941d58a7f147e1e9208bd24d09825b0a088c005150a020e8828045177e020c081804502222e1a081c00b0206014a088c00b00a6036404185f702ca31542ef86130eca135c02281f7184a0fe4634842708ca0cac0728c5f13761b8c8cc888d1126444c44c87f50fda37c46cb942905360a740cf819d070219dc1224083802601160058053008a020c081d46b28d2595c1e7873f26c5020e0058053008a176491281030bee059462a91050c260fdc3b284d7022208e45bd808311f5040e29881028223011426b800b00a617dc0b28c5509b244142ec86130eca0804088953517620adc59a4111808a135c00580530bee059462a84d90bb2184c3b28dc4808b441400580530212037c3b28121008a00140058053127a2e5a022c41900890426002893e808b00140224107867e1bca022c0452a2e444c4018547175e46645e540d982f2514c4ef81ed03660362082c9e5005222ac2be81f1090e1232062c0050189040e2ec817907a6514a07fc70b0db103e62d2835281bf001456e40cd800a2f52022d53f1119002e066944b00162f7c066944b001601142238409286610a406f8b7b01d3237460d4045819a1764a25800b01be01146e191050eca29949048bb0808b441407480df019a512c00580450ed222e49048b5c81d30334a25800b14c9037e06684d72896002c61d40cd800a002c05a8117016102d60028c388157001408b40238bde35a2005c02300164e6422385d9015603346e184d7220a1d9451f80b502f22fbc06bcc0704222f8a066c0ab0016176401193991b86135c3b29199108e2232055c00b0bb2008c22393990ac202ac88280cd01ae370c3b28a3f016a05e463e82111891035e06691050046002c2ec84472732370c3b28a3f0b7d0336011800b088e033405a817918bd03360058023088e17ec2c2816518b102d62ec85fb1102239c220400b800a02d452c800b17e603345f380d718221da41088d81063222745d1888f2312466460140d78206008a066c0050046002c05a8a5929f624fa005c005016a008c368842b18063424608800b17ce4fec3b285368017002c01140b7861a0a6433d40b5800a008c05a8437016e031649f8a84816f001420b94fb24724b540ca80e101622b7418984650eca44e407f88030fba1fbc40786f5291e1aec9058c7b23122f5205ac0050046080405a80b1127e2b74368876500162cd400e8d81113a223c8cc8050816b00146848c66815748e40d2843325aa1cd42ec85fb03f253fca539453015501d62f693ea8047008c03a80b700f646245ad84d701822e6c10880b516fd02de011807500f6135c06080b716e103063b48b9a816f01d401182ed010720144479199171901ee0028b968047008c03d8075086e0ff404184d7231228fc06b8419087e200c889839902924ffa041c005181e008e1fe8075010602dc26b80cd00f601d40419189086e0c8c51f8179110202bc1fe80b709ae008a05ac179016a2202011c41903ee3d1c21f8803100a0e640118a4c810700142f783fd010501ee1fe8075018201ec05b84d7018a035e3b48c12818b0ff403a80c108320c6ca9b40b7883217bc21b80e3062602dc05791032a5101ee0428075018217bc1fe807a818301d406080cd018a296a066c76915110316060891114fd030600284d7150902de0718d69062635243b2881e816b13e430281ec80eb03045b880c100ea02d40fb85ef016e1024368942f18263014297877526be167c232941503421bfca5887c50f8e35c43c585090ad9030605a80c1018a1b445c68775192e16145c540c5970e030603a80b503ee038c21180b7081250bc3ba935f220a119419594b10f8a598c46e8bd8816f02d426b804518d1) (ReplayFast.packedGroup 6 0x69414a82930dfe1b04ada8587113e09143f98e0b126e08a20d2c17327ee014c0a78447034a1d940db81b104a906de0d2876502e644140a793f700a6111c90482111bfe161c11c8e0b036d05ce223842b27ee014c005814f00565284a538601003900ae47c92c901c248e4882814f27ee014c0058447060e05cc0df827f044a0014015829a82e705cc8829239029e111c1288255042248243b280de837f4fdc91c8053088e066c36382af1f0106de904820e836337fc0e78e0b0b0e090a0d2c44701bd05ce21592c901c248e4882814f27ee014c00584470812081414a8213052605cc0d282990dfe1d94a0c8dd4834b053c9fb80530016111c0d28e0b0b0e09120d2c205052a08a46ff8172829f053c91c93f7088e1024882935f0eca007404280cd241202c20a7c1b7037a265a093c6c7055e40ba091d1c501090436264803d08f5038e0f0829c816b141480640a7895a45a436440258aca4022011c0b500462dec0718d0f184a00946928a64804b043460d80b501c617540538c35004a2b240118b7b0bf64dcc9fa87651876360488388b6821b2f7c05a80e300462dec2fd937b184a0fdc9b987650d9e06c461d40e3814e30d461780250b0e2b22053c0b50aea02d43b78025159202d40118b7b0bf6038c59585d9088e48940868c2f014e08240918c2d14460c8c51f8a6500fe399a086c0e31656009456480b500462dec48285931859038e61d876500462dec05a9473183610840e08025159202d41d9869312ea0694402402580462dec05a80e314ca04340dd81270eca053c6128025186a24f461d8bdf036315ac46d4025816a008c5bd80e314ca043459581270eca0094617939918361dbc61d8d81196a22720a7c1b1024f02d4011818b16f504362238168804b008c5bd80b5004a4a42071c0b5029e008e0228b2b01c6309420c83f5021a1d940df8c35058230bc1628ac9024e29940118bde858b17bc0cc8956858302d408680e30ede30ec02281bf186a17bc3b28c2508322cac4c4853f004a2b240cc8cf32a021f143e5888f1146340489593eb05671a7c36586511709043605a810d0aea30d2086c2b314ca038c6129517058230ec1598a6501c630940228b2b0f8a223c2e9876918d60432160c2b314ca02d42fc82c510c21f1c3c587c90f1a02d42fc8525185a039416086bb08c2236437a952f18350b161598a6501c6545c61242c18f921e341ea42bf8ed207a2159d3a70169038e05a80e305162992002c00506590abe002962e853f00146e84027800a009a14ec00524a90a6e0028aaa852b00145364293800a296213fc005157509d600289f484d700142cd4259800a148a12bc0050b3909560028be684a300146284245800a29f2121c005180509060028c7e847300145d74229800a298a112c00515ed088e0028af4842700145244211800a2eda107c005179508160028a14839700146274173800a2a1a074c00518e5038e0028c3901c630ec3b9838c81c70114595842702e62b240e58c3501c60094a4b87c50f724cdc5d8840701d1038e6178bdf008a2cac0e58c35036252cc07187c50f921f1c3dc87e10fe635145d8840726be306c12d831103421bfc64841fd83da50d40f841cb800a30e42fb81b106bd05ce0028c390eea109c0228b2b01ca525c3e287c90f8e1ee43d1878d0f1652ec0a9815d185e4cdc65e8bb1015e101c6bb8c2d12be0c1c979877d1836065c0b98c350dfe2f0a0b9c5d50bee37dc29896df0aae13d42708334808b00140e58c390bb24dd40228c3b186a05cc0fe8769184907f60228c3b186a072c20480e882e7072c0228c3b1cca306c0b994051849072e0d88c2502e7011461d81cb000a30e42ec8e11008a30ec10a8bdf0d8205ca0f5c769139106b61d9819708320c4c07183c0808b001461c85f90ede01145018a64808b001461c942f184a011456486cf18360ecc0cb83f708322f7c18980e329dd01160d68c35000a30e40058045274d06b60028c390bb217dc309898b035903a69af80e917bd07a621385f50e7a22743e28d9704361bd447b41bf800a30e4612876f187606fc0e5ca6511722f7a0dfc005187206e62fb93e2824f01140d881be808b001461c892316f61dd40d64025808a00941ac86d1035a2dea022c0050a7e07443b28c39131229940dc8b7b008a014c2f7800b165606c4612841907ea1dbc0938c3b0ba604344c18ca30dfa1bdc895887b285106c600287751871011600281b916f630e42ea853f03a21d944c485f70a62011461287730da230ec59581bb0ba617d42138c191bc21f143db8457043501160028531187217dc0dc8b7b14ca175429f81d10eca10dc20c804516560fd43b78c3b0ba617d40d841b9800a30e40dc81c18eea30920dcc1c1118606e20e0c005187217544a541b9800a014c5328c392732306c3b78c3b0dfe0c6c8414025800a30e42ea81b9004a2dea0dfc021184906e60028c390eea001461c85d50be614fc59581d10eca3094010841907ea17dc298876f1876174c0d8c9831bc21edc6f341ad835a001461c816914c906b60028c390bb21dbc61d8c250eca38445d88d2317bd069639e8c2e83470d5c0f08ac682fb05f40c382731f3e159485d4187a0ea15947c8417da5ea4112030c061297d05de3b48c5e82eb31643b48c7482db254c73c41698bb244dc04141638bee))) (q (ReplayFast.packedGroup 6 0x54c0a882e926f629fa0a8cd2b016105060838a6f032e107c0228a77005602c42e9815b0ef25b6c37a85f519d22a22083c04514ee02c42fb802b068a10a40a08a890bea109c0a887650e2e330c398872d145219740ad96db032a48bc08341518162011453b8775016217dc015871719861cb451486db2bd905063b991c8808b02c42fb802b08320504537804508c6245c4018a7f0a6237843678a88808b1d943b48044828300ac1dc841907fa0cac52d8129842e20ea022d1c9151100ae01180b1005629dc094944b1452011401787691512050454181510e5a1ccc38689551021054605886f114fe25542c28a7a828302c4094944b145200ac53b802f0ed22a240228ced1952336c377895524d904a60158a77016204a43678a890ed218bc52d4129942e08540588a6f02822a243b78151039204a20a8c0b1142e0504544876f0e1e1cb44aa86f114f6164c53f4141805629dc1fb81ea8267444c40181508253285c5418199005629dc0588f850ed22a242fc81bf0c4500ae01580b10eea10149af944114de2a2452d812911ba2a0a094c0b10eea04cca0b83db07b2222c202821526ea16b409481f32a0e0dac01d930d20be2792094c0b1026606cca258a290ba6100c52d8195042a054c6a98141040e04a43db414181621dd49ba85ad282e0f6c057905e8267285c0ca8215028204cc54181c911221154311402b87062a2421385f501621dd40c98a17033e04cc541802b14524dfc0c2862280575b6c0a9815d14fe1bc41b8855b0e5a1ccc015866d09923afa0cfc197033229bc3128a8283270e0c54484270bea02c43ba840526be512c51481ed02a65b6c2ba92be82831bd41c18a89084e17d40ca95d30f96228c3c2875082670e0c54495d30f8a1ee421385f501621dd42fb8cc314525b6c6c5815314fe1bc4b6f4055a38a296a017c5d30806231420c8133087e2d7c67f8803100a194488988990f7232f4a5d802f03262a242fa874d2852574c6d186770d961a7c02a81410142189a0c9c419080604cc21f880322260114058819315064e1c0cec6cf14dd064e2e9827916bd04ce1878a5a808b02c4022876f151101163b285d3080602c446284270eea29dc0998a7f22ae008c0c9843f19fe200c4028045222622643dc8a6f2ba6368ca148cbd297606740cf882d0792028434f802f05ee0a8a0c9c13314fe455c0118a3f060e1c4c6d68a5a826729dc21385f50ba602c446282bf1506064c01196370e9a50a437b8133055a083c10887b710062234b67960323b508463cd8a5a841f58dc3a686770ba6377467f86e1068d04ce0998a4a832702c453b82bf150639945378045277a0c1c0c98a1705561f1488987130ff2292a0c9c337032628fa102d157086e24343b48d6718a507a62e98972839f17ec45941bf8ede4dca0d6c41929d64ffa0a2d44b0bf210ccac382a6808b0cdc40187a9100900fe0668bd3007e2d840228d25019a4e645568145177e06b433a8b110d9e2f641a2895914961da41fb841b0bda0ef418d897508ce57044bb82b3210506b60669399155a05145df8023077206b42c38bcd019606de1918a3f1fa506b60669399155a073c0114145819a1dd40028e07036e008a022c0cd007e2d842fd8045177e1dd41af4045977200fc5b08bd3019a175c21b8d2527ea2f6437f8a3f210500fe5e980cd0bde011458881ad177e0fd420c803f155a0664af481cf0f8a008c3dc95a5179a5b6c2ea86f102a615642d98145177223b40df876513f6292a0a2c0cd0d9e2f643b48144837f17bc066938703421f243e3878d0f16175c0df8bd90ede4f044aa8519178a11fc0728515123a2f0a0dfc7691cc900fe0228b11035a2efc1fa80cd037e07a45dc86cf17b200fc6dd8bcd0ed22e946d38d0b191d00fe5df80cd004600fc1db956f149507a60d68bbf0832011458883f517a603349c383b122261dfc40187650872185c18d8a4b004236ec2958bcd0b0a2f120dfc31f035b01145888bd3019a0a2c52581ad155a18644458519060e2e942f7950f13b61f1403b87b9195e07ca0d6c1ad08462e920d6c0cd008a073c0118bd30332074458887750bde0854b6d82c502a62f3422a86f103920dc43999357005501165e985ef019a06b45df8775081250bc0f4935f17b22ab45dc85870dfe2f3445a8e0b008906b65e980cd040a292c0058aad035a1dbc5ec88b9174906b606681bf17b21b3c5dc81ad174906fe0df841919e6444c4018769116e23a42328db30089081606685d917a64fd45ec82050c2e07a42958aad0b1a2f12102c765028907a60668bd3274e002a0e7cb1102b606dc0668b61039e17549fa8bd9084e17d40f48bd303325b6a0f4c5d527ea2f64a00876503d1073e58880cd036e2d840ad834503a206345e695fb0b0e164c3db87bb17a62f1488987ed039e2ee419583af1bb1073e367871717b2574c0ca92611c0a07065ce84c1244906de0668d251622073c0e085d5036d07060e08b10839f17ec588937b038306fc0299473179a2ee4371832b075e57ba0dfc587179906de9fa8bd919362efa0d8c11f06f106960a982e882e71dc400e414f91c646cc90c40b7a6ea2a0a015c02b03c60784723402b9cae077c7a14005845610ac22393f700a6002c0a7910500565284a53860102e609fc1028225000a02dc14d4173829e4fdc029844702e6) (q (ReplayFast.packedGroup 6 0x114c817400980b2002418e801300f60214111813302450166692805900de01ac05d831d026a0ef418393a70eca0efc40191132bd206e4492406b80de1aec2fc876f1abe18c4361806b0c2e04c4762959e80df344c03740b58a52040a037c6c701b201647ff815500de40540988ad880df3fc46c282ad016a39d413d8fcb282201bc1cb839b23660a9490c40b5820204ac09280b482ab03643638fff00b20ab47c08ff10202075c73a81310256049480a80b59dd23c5401880a1017a1e7440a91d3203e220c05a40d981b24f8a09ac39118d103660aa8c170bee17e406c85291a4a01649dd813515b202ec49281991ca2078c7bc4135808e00240e48deb046e484c2a9813508160cdc168836c82ab305c2fb85f901b2349402c81251c560a440aa815b97f23e020aac0bb124a066477e850d1ef505462d5931a828b4f646a540d98a52051406c812500b2175c912829102a20eec01141519fd63c2c2828fe8828b0364095852902860494056803d08160b242eb86110b6605143788cc51a9637cc16983392aa505161b882d31981036608c805981aa01641698d4a80b314a406a81411a4a036400485290bae03549dd831d00b2372c91293c10d8e185c3088cc11bda2bc439387250b660b540a28cd302a20e9431e847b259a338a0a8c1c90afd05162648ad3026a03fca6e815124d2168c0a281870c8609c4758414595822b3456140598ffa0024a4380d90a52175c06a922527821b1c6f68611198216dc2dc82cb05aa016490c8125293e45341328af1028a0a2432190c91e7214148604145828a43b42b38fa4828b158c2b28fa681b3035435b8d4a816f02dc7dc86551f5d02de32c86572001017602e82a4815f38140ef81d51ca100260048d250012051429586170eca4eec06c80b7063a0c1c0aa8b1f16e22fd460283f513a617440574155816e00240f88195028a14ac30b88870eca0c740aa8b8718d2108c2f980ef043e1b04ab84155801205142958617110e1d9418394e3235215ac5cd4151a90e4a6c2694145816e03640048d2502a1002605b831d004e004c04280090eca114c66881cb03e20ec4058c25b28223f02004c0d900a2173c18e8013010a105c1fb8027016e0c1c05881450e0e05ec48781cb04821b6c1309511003a00240f940af887e200c40291130f7202ba0a8c52901aa33040a081351a3a4f62057c4192d56080c0578153191604d20a2c0b107621c1c0e540ed97ea2e1c6328c6911ba310206cc0d902fe009c29480d902fe009c2ea93f5016e07c40bc831d244e47d430b80210eca03b46df8cc10d5a2e1c6348b3b17ea06ec36085d31aa903b693480d5026903660f980b781da02dc092812b0262021c0a180ad028a08ec0f680d91a9505160958131016e024c046814527b205020a2c0b70256352a0a1c5ad256d036616a82cb0126036413381250256023418e81450b5a16c405687df057a050a0a2c2d50596024c06c8267016e04940958131063a47d430885b50b7202b43ef8143834e053421a41418bae57949f1405980b25042076c0b70262221a06cc0b70262514205bc125063a009c05b876508a6334496a807b002602146b380ef07623c2a05bc027024a023418e830701621c1c6db92d50396004c0428241003a0fdc13040b180f6004ca71808480ab174c3bc404582aa1cca017c41b19f500ae058802f14ee00ac3b48647151100ae0178a77005628ec0228805111e0154011919914fe02dc51480d9150651cc1048a6f14b628fc1918a4b1ac626a206cc02f14ee02c40158a3b0bf60114402888f00aa008c8cc8a7f016e28a40df8a890016266450b8a6f077210bc15081b6816f02c40228805111e0154011919914fe17543dc8803113200ac51d85fb1282379c50b8a83273229bc0df8d81151101560228805111e1ee4401889900aa292c05b8a2903ea174c65e94bb2256340405c80b3056a19446a786af10062264402802f14ee0fdc0158a3b0162296c191841726321f4c54481430d9a1b3c3b792d314de097c83940b7816200ac05b8a3a80ab01144018899005628ec0588055145202de0a28c2315110156017804516662012022c02f14ee0fdc058804515121b3c4588a6e808b00bc53b83f70162106c9de843d060e011453783b3056e285c011944b1452296c3af8a3e808b00bc53b83f7083610f40158a3b01624e645cf402f805628ec4db80b0805702c401787750aea02c42eb8a830bde02c40228a17005e1dd405b8a290c324fd43098a890b66109c0158055032a5b6c0a981f30aae018c9884055805e02c43ba8045142e02dc51481ed02a652ec3db911300a900ae058802f0eea011450b93f5151202dc514861900560d1453f95fb0f6e444cae981950a4a07f205bc5d9001602da017c0d9145203b45448a770ed200ba06cca77008a285c015834501b103b653b802b016217e40768a830d9e1dbc676870f09ae515451483dd040a29fc2ea853104c651ec1ba40ed94ee02c4076802a808b00ac05880451506050453b88e90ed22a24076c6cf14de03b452d4141808a2a0c2f7802b016205045448ce90dea22d40ce4141808a2a0c0158427028228a42e996d682830114541802b081205043b2935f14de0cac1d7878523f105060588dff14de041e20484aa808b00ac05885f7008a29dc0838a6f075e050451485d926fe) (ReplayFast.packedGroup 6 0x1163dc804500ea072c020822300260ecc20a80ab0056017c252812112ea25dca5d80510db6054c29885fd0e1e258c397857704da156a022c0ab0056004c1fb80750396010411183b3003a1ddc22989c9116e01ec40284a5111e048489585d30db60112035c0ab1aa200aa02ec07503960104111819b004602ac00983b30242161c2e9841504ea22dc23389772d46200c40286510f7252ec0ac805d0df61c04372887510f21dec3ce86af017a028422d808480bb0fdc03a81cb0082088c20a82d9010900be03a81cb0082088c00983b3003a114c37f85ed005d012e03e812080830174020802b0096002418f405d80960104015802707060172020c05d01be1dc405580df0eca040403a81cb00261054011808306560eac15b81212bf2119c40285d300a21ab4b5185db0081012e0358013013e021403a81cb076213cc12d93c51e56012c286909a813f01ac14f407d80ea072c0689679081e082c0d2805080d74ff402ec085003a01ac120805d001602cc03a81cb0056037c3b28d81113a04840fa810900fa0c1c04f407d80ea072cabb9591080e01f2059c02b01be1d9403a81cb1cca01ea04fc05d0056037c3b2806b048201d40e5801d1b0222843f089f080bb0074035824100ea072c02e809f0eca031404280271c0e02ca04fc08500ba01ac120801d00ea072c04f80cd08be10ac059c8dd00f5027e03a81cb003a01ac1208d8111421f8444e888f0f7201742f68421053210049fb812103ea174c680912b0fa62c9435886af0db60ca41998331004610141b7815302fe081c02880b3057602e4297825f1ae20bec28582fc80d7021403580e128d603bc03d406b813e0c1c06282af00d503163b2818080d7031403d8de900d503169ca801c813f007415780c51bd201ec04f802b01be1d949ca409f803a17d40fb8075039610840658765013e002412d80cd2cd60a6420087e30fc24d3c3e588a11be20e1c3a840cb803a17d403a81cb285227cc45088a3019a1f843e5800905fe37c4363837d21350316157801d002604243bb845300561b1c2f88d2721620024066407d80462c94066407580ea008c09380c500f6032c009807d0056048c08881211456545a091c07d0056031403d80cb002610640938075004623c4111407d80ea008c065801307e2031403d812700fa088c09183b9032a061a03ec07d024201d4062807b0196004c09380231ad601448cc8897101a0edc41b407d818a01ec06580130832049c03a8023040207a48ab807d04460144b6182f30e2e37ec8c385f30561032e062807b024e021409b80cb00ea009c9fe41378c5e0072065c0c500f600ac06f8771003a049c0bd40c5818a315c0c28223010a049c03a80230026105c09b891703d201440658120826f004c04280750046049c0c28223082e031409b81e90d760484015808500ea008c0c282230772039c498910501990616a7d80c5810a0314090801d024e01d401186c7055e4c647f89605113903160c280050189061602e8075004e00742178127004634f457f8085055e04842f880cd084a0cbc3a7412780ea1d9406f802b004e049c1f48180824f01d43b280df0056009c0938181813e114a093c0750eca037c0158027013e1d948e4807b00ea037c01580130e22153c90d86bb00fa3844093407d802610641208023024200842e996d7044501d60558337005601f400980750eca114c1f4854f281a10c4497807b0d761a2c2dc8ebd024f03344cd808480eb02ac015807d00ea048411e8223034601ec0c08777024d01d6055802b00fa004c19b807500f610640d1819d030a067c00e85f52ba6368c6cb874f032a1bd49998085079e0bc46c98805277901d619b949304820214055802b00fa004c19b8417030a06cc37a871100ea00720d9c0ab005601f40098417085e174c24091ad037a0a7ca7e91b316be1a2c36d81371b81061644e88990309068e055802b00fa004c1fb8337083206cc090819d034600743bb95d31fee074ca5d8d0b010906ce055802b00fa004c1fb81b3183a09020d9c1b302f600720d9c40d03f20cdc21890790e3a291494c957b0745068e055802b00fa004c20c8919032a0cdc0ce85f30435067e055802b00fa004c19b822329f6216c11e807b0482048420c8919032a4df40cec7c5222606166c98b830816033203ec25d003a01f40428405066e061403d8005104e04820c2c82127ee0482091c023004e067403d8185085234f4090894102461eda0c2c19d00f6008c01380130772067c0c2876523921c4412083a50332154430f419f80260ee400e877708a6427c6818084833b067491c805c833b10bc01380231a7a0484042809f247225043b283e70039064e0ec8f78830f17cc517418587ee34e448b824112c60142091d113024505ee317808482f342542b28f94824b049404981b1027505560968fb5258e3eb20a7c1e11fd104ce9198612826304c47c481d91cfd04c60ed81e31ca504ae0958f9b03b23a9a095c1db03c63962053c543014d0496049852b0279040e7ce81d91d5103ce55e862f154103c65fe80ef1715036674386db02a60dc473f8545034501be7d990852c1e3a4202cc059096a12cc24e8ec280b3380425b84a321c1002618e805900120176157806a801300240fd8059004e4b5421980f101e6017496a80f31462053a035c6c70eee)))) (q (q (ReplayFast.packedGroup 6 0x866270846c842f01d457c41c5831205d474e41bf838a067c0df421581423f5a109c5670ac63c0a108c19f1cd5083e73681751cd5082e01b95248017002c02942098142401a103c20701a1062e0c58012840f50c400942058396011c4b2415182a2004a101ca8118bd08063a9894883fb20fc0dc41a5905e06da0b1c163002506860d09167034905960b2801283ef17dc8d141d783ae3ff20f7d2ab0d4204ea0c9c1931cd1009e01380b283d737e496882db22e907a62018401162107060e0857c8397072c80481751ff907960cf81591ff5075e092901283ab40140cf902283a7039401541cb830e067c7fc41c79e1e05d47864145828a05020e2d0a302ea42920dfc187214103060608b86837b03440154025804a3dfa0ddc4930d2d06e6249826a836f124c12c41b389260e720d2c49308d1068e249846a8343124c12b405f895e017a0cfc4ad00bd0206040805e833b12a402f419b896a017a0cbc58d00bd06462c2805e8313128c02f41878942017a0c2c49f00bd060624e805e82f7126402f4175892e017a0b9c49500bd05a625b805e82b312cc02f41418a520502010c4370041027e341809e82a304040b4410d8cbe043209bc5d9110200e44254133a9762d42097c019031104a631e9212824b129c02f4103824a004a058c0b10205049e917853107c904963b7857480130c7c00483248247164c02f41218c2e004a088c5650ac63e62084c525002503e67cb8567215503d60a381c50e2e4812078c5f7026501fe03f805e800b00142ec936701a603c407a86190a32149402f8109154217d40728ce70eca4dd402986ff08fe068495180f9296104269b380d30055041e28e805e81eb50bc57c40f1820e2b5a077cd4700bd01ce0098073230e12e4348849101d7175c91240e98bae004a06fc0130d2201cc2fb849081bb166408c40d186360c445fa40cd861e3012065c0632afa226c0e340c589164d840f895d8817b078c4f440b183c602c205cc379027902ce11084d500bd02c60ed8e5a815701349a084e12345028623f805e813f12fc8db40858c5a533a02cc4d300b2017a03ec49b00bf01f402f40838aea004a03ec0130c32175c29486471276248436380fb01e23c5203dc7750025017e02f8c5880f30a2c009405f80be01d6323801280bf017c63a406ba8a2004a02fc05f19762ff202fc02b0e8e10dc0ba874704320176692801280ab06e40094051a44a004a025c151002501163088012808317dc009402f910e004a013c095013a019c266401d8a560492009c02f004e033403a81cb0082088c022807b032e107c0fb8013075e0cac04296631ef21f140e495651a5a0072013c027002605cc02080270eca01d40e58223008a01ec0cb841f03ee00bc1d7832b2a02574c3e287c70fe60ff41c587d305ea0212013c07503960104111804500f6065c20f8013005e0d1406f802b004e17cc4e08121102e45ea022c0130096037c022802b089e0332025c04b0ee2004a022c04b0026001409081f500ea072c0208223005e0ebc66e86f5008a08d4042404b805e004c002812107f607d403a81cb00961d9406f802b089e03340c880848097007400980050242021498c889d0f7200bc02089410445004e042802f00260fc403a81cb0082088c1d7805100f6012c00e8453055e25f2028c02f07e201d40e584150082088c1d7832b0251012e02e80750396004c20a802f0082088c02883130056012c3b2805f19ba09040f786f503360154090404b80ea072c20a8041044600bc1d781e90095014602e80750396004c20a8041044600bc1d7805100d600ac02f812f009501ae009805d00a210cc0fd8735005e040406f80e7045a1d9403c88030fba03d403a81cb082a00bc1a2804104461aec932830106860a5c1f6840f00d5014601783f100ea072c20a80410446090403e802b01be1d9403c886b100620144038825111e1ed409781210082088c01780df0eca161c02886f5291e1aec03a81cb03360ebc06e81530ac607942f580e70a2a145c03f85190b42218c074407d80ea072c20a802f0082088c0f7806b825e048202ec0750396004c20a802f068a010411180cd061620ec03d805d00d61d9406f802b00be04bc090923912362584171406b802601d40e5802f0082088c066830b107601ec02e84330c0210541d7859710061f743f7807d048224dc37a948f0d7601aa03ec8030fba004c03a81cb005e010411180cd061620ec03d805d0866180420a864100d74f24905405d802601d40e5802f0082088c185829907e20ebc00e84530b2e200c157823e805f00bc020822300ea072c1da80451ef2021403a80b103950116020822300ea072c0ca8197033601ec0758240805f008c0228241005e01ac02e402f80260fdc0228241005e01d40e580410446066c3b2807d0652020c06680750396010411183b3082a02144c08a01100601ec3f795df19b9020e3b2807d015600ac00483d900260fdc0228241005e0214009807503960a7cabc84f280fb1d9400983f7008a0904017873500ea072c02082230766021403e880322261f743f795e900f607ec21991cd19ba46ec34389d5019a0c2c528407d80ea072c020822300260fdc1d9841500f9011600983f700ea072c020822307661054022807d853e10e2022c075039601041118803100a444c02294f100f5) (q (ReplayFast.packedGroup 6 0x3a40b2826b00021d942988a2105820aa4133809280030004001847d0106006c00b40018106006c020825d001e06bc0f3800308fa072c39383a9171a1c940168c55136606a4020825d03a2041488b803b038e02dc0038001022e3f9a032cded266a0584356808714e9006e0cf80e900820144270826b0eca099c5eb803d021a006c0148065268200248ec401b807a4d041d380e900a213b4270804104d61d94133819f0366024c0f680e90082097400d81b10355006e020825d0036538407d92a4812701044f28571012506ce01e81b2836f01040dac07b04d506ce08683a70e5d06c60a8802a833f01ec04140a78b3e00aa02dc143056d000e02d800301d5016e0d8804100c6019c04582bf0b5609ac00bc0170395000e0d881d10006024401c805b014e3d9c7b28883033e3daa053c5610366029c7f341b384463fb202dc0030122315401d805b1026220c3fe4117841a3f0a02dc03b1f62024462a805b136609bc7e2405b81220812001c04104ba026426084cb000640240d88ff903a215840d881e700b606d4020825d0132193405381b9107a21a413e8f5d2aea19c40dd405ba16642ec0538f66800706c4020825d0132132c26081d103da06dc9a2805b022e000c7f441178082097408b809880b7016c86b865521d5016e326864b21b1000e2b08fc504fa435c7d290eb00b60df42a081b903fa20e40019173036506de020825d0132130426581b703d242ec137811720fd07a62608117051209cc83a41b78982132c82c904504fa40e408bc1170d1d06c6020825d03620a542899310836306c415180ea8363010412e8e271f6206c4020825d1c4e3fa20d8c10d0082097471382892011051602085bb0b5a0b1c35385790402099200bc7250af9003e00780170131041e0db92b3238503b6083802a812703a40ff9148811b0fd4b524087967653345df408580f20c9a010c0930462097413a8079028a008414d8134804303b4043825d008216cc0108085019e5a342a59410810b024c076808704ba010424581b103960934010827104ea023466c847b074e08e404241b184ba05140d88079053609d409a41b184ba0104076822b0242021c2da80210e4e035406181eb0ae50516076822b02420974020827104ea16d403c81450536024c14c87650e4e06c404380930916035406181eb229a07a42b9802083d301e40f48b3b170e2efc6348c650ba6355405082b9214d0516115808701260974020848b054e08a2076c1450456021c049825d0082122c13a85a90b660a9c076822904fe332c0108134845308a40ac818721c508a6874818121dd03b60a28079045604e4090825d008209c413a85a90b660a6c39287272536332c938802103ce0e940764145812602340a240138452004a162d05d002500fe01f8012803b0074009417382e6004a160d4c5002507060e0801283d707ac00942bf99be004a0fbc1f70025055e0ab8012826f04dc00940cb8196004a15dd17500250ade9688012828b051400940f181e2004a15ac61d002505060a0801281d703ac00941438286004a0e7c1cf002502d605a8012856724ec00942b192aa004a157d3c100250ab62258012846308c400942ab9982004a117c22f00250aa65078012854f305c00942a5992e004a151d05500250a869ba8012853f4e64009429b9116004a14cd12d00250a5e94f8012852b489c0094293a41a004a145d1f500250a0e908801284ff1864009427ba2f2004a13cc5d5002509d62fc801284e317ec009426d8ede004a135c61300250996307801284c7183400942618c16004a12fc5d9002509769f18012824b049480381751ff504960c081251ff1096e12d900702b2402212dc181030e404a12cc169033e3a7212bc0130bae19fc97290f50d89095600985d50aa9094668f801284974fd40094245802617041f585bd0b6e16bc46386128487004c133876511dd018603091f084833de42b28fe880fb134403e423f83c608b211ec17d051209bc7c9423b8fee004a0e2c23d038a4282085c10b1f5608ec271410b85060a34085423d838a017c74f423b84de0a1c745423986e238ac3514043ad1e01e401e8042846f003c006803712b908d60b490a4845b39440ed819283c701dc0f181928223066c0c081251d69010e021813c81f3044407c404789c2011c236968e845714a4009422981d64aaa112c0790279083e107805f03123fe2106c37f005905c60b88eb7031243520b8c05f02ea3b0200ecd51003a0a2c63284d7190205c463b890b004505c62ec8e1117a6135c640828b18ca034c1068171030608945c988bb181508969b183cf0bb208342fd89cd0496122200ecaf100f20074118422391063fa2110c071240a046210fd5d900e202ba0a7c14f1e990846675821683cb549c47d407980f200220ebd30726ae02149aa41d598be161c632403fa44a00fa0cec1871cd906161088e7081bb047c06e417383aa18340f281d6817702ec0c28ffd02e640220c2c19d030a3fe210dd5ad23b505ee2b18fe882cf137437540bba00e3fec0bd9012800b085c0028adf017600ac65d8abc81e744ac6809337055102ee02e800501e6085a002c0130eea085c0098005152a062c55093a7005602ec0b396148177175c03a937500a6086c20386c701f621fc9af81c91e2a22bc28780ba84372be4079cceb01e5) (ReplayFast.packedGroup 6 0x22c8c38d6503ee11ec0819158809b01348c3808b1d05013603784e101220134151866d0092094c6f6813f0d1a026c02081f70786379204dc0530012003c0cb800480df024405f806f0cda4c34155406f8116461c03780eb013502fe0459187197203b403740a5822600aa04dd39326c2029402940918116461c604408d8cca1392045c067010f389c25e803d0126026a041c4cf010500be0ec8f76804b04240594013804a1464043808b00260034048802f091606fa045c03d0027021c014812b012600a4a928093000e009428c8121021e004a012c0870052022c08380870052022c0e880248117022c2638fd88117021c00392ab017d021e0498087000e014a043c0870ac2215410a40878996158442a81210e4a120a019c0b3099a11f4014800300663d7c7b0827d0aa23d6a019c0b30052074401280b3099a074404390a30066150c0d0408788fa000c071827d0aa241b2014c1e7002500968499099053a3d7a010c1f10027004c0458025000e45fc0108053021200a46a0406187ea02347f08b9a804b008400981c100a615fc26080608027004c23e80032555004e010800700a6021c0b58021000e014c2bf81ed010e0084009800700a6098c130876504ce072c012811109c2171410c86d282d71c942bf410da02215947c2408782e2043400781ed024200240298087140a05ac399934523b105ae2658ec4821b000c150847d14a9021e0868730801f003c13f403581d20112007c29b010e0084742807b010e003c26584c701164d7c8d380350e664d143fe4035810e567401080fb014e07447898efb053a3c32007c0e90566003c043802101f6067c95580a71e1e061c789400f8536021c0cf8855006a003c437408780f6055c0b5819f010d05ae0ba816b00f61cb40f98157255a083a0b5c72302ae05aa0bac175097e09fa0bac683033e123c0f8416b80f61f3a083c1071e8d04ae7a38fd3020f3f6c0718fd48197152406540bf9fae061c7ed40b7816e02fa065c9b902fe0192049c0791032010a01ccf790482159c4418291012500760c9801902c6059408485b5003a11bc01c80531ef209042b388830127251401640398212472c156846f02c6040408f82db229a3fac0838fe6803b00640b2827104ea178408482a502c600e47bc8feb003a161c0cc8b8c803b1d9400e807b01262d44632897912e9024e00e8b8d18f22d2462e821b0a0e04aa01cc27100a6161c5c681991ef1006607481970326010c0e880cb008201140499215007245c451b80192bb23fa442581752bb9032e0218052806b197401a807b0e59025e1388e97012e089c00c80ca82b305dc63e412d832e014a08dc0d100be46740e240d781ae027e08d820f230e027c471411b800e188206bc1cb01e211f4001862080d708ac03540b18162094205dc3bb077a30842c38c1e817319a40748cb9261a13f2043c7310e664e4c043807c814b066c05c81590ace3972032c04303e600f4a9240638302066c7538e8f04de3a02017c0b3017611f400140298ac21464014811b02420184074828b0eca09fc0178143009609ec15b84cd2b76222416d8845058a1c9c4d982ef0afe4e240f383710752317c015820301ae2f6a030c1650286130c25e80df04f60adc16d87fc80531464074828b02ca02440458561028600a426184bd01be12444a2827b056e18a431983a500c21ae40d38a1080531464074828b0122022c2b0800b02421d9413f802f0286012c09681e7034e018c8c0802904f60adc26680a50192222416d94990e4e26140e683a9171a019462f81d3035904b62b0851904fe15fc162894508e215fc38a870b027e00bc363857f058a050c6f681eb064e04b47b9411b899212f426380530242043c01281ed048203a4145808b005e00f41448f73262a075c0b5811a821f03a40b2828b0bc2018c4b6814d03ce065403d805304da1d9425e84c900560344087802d04d21ff4136931503ae102c59f410f830a043c0bd41858fd631a2087c4d90eb21bfc59a8b7f07ea0792031c0e90516018c03d84c9007a069c015810f023703ec508410f828607ac19382f9021e3eaa009c04301d2014402980130412010c07640c18182046a0b9c01d00a503061088199018105a605b8e70813314c413c80411442144c04c414b8082099205cc15903363b2a021c04300aa4aac05c822b04b504ae1fa95c0817302e4092c22b01d20abc363410d90aa15fa05cc0430042001411580e9055e017402a80b91c562154090872502c102e60928043021a09742d9927104561c9c09040b18a62052a021c22b00f204ec092822b044a03a40b480590086012c09080790e4e02e493880050b3204ac0c080b0824b08ac092808301d205a2092c22b024a220c11580bb024205a43b2817282e308ac090414781d246045108147005105a61158079008a01040f7416190ce056a07bc1c5267603da08bc117031208d208bce9f030e3a8a088c1871ae902fe73881892011007e00f80bf026d041631e91d480bf0964851805f1d4503c60c2816900be3ff205bc1690339024e02082791445020e088817080370024007c08300f61a04078800f00f2062c8a3801b2a12014c04980631c120262049c0a70425020e107807b01061f3c043d2ad03e5020e03c803d2a4a4ab43e7401b80f20c82007c6810059001e001847d0082))) (q (ReplayFast.packedGroup 6 0x6e0498005003608ac7be8077045601e409d813d0b32077200dc1d90023024c0024009801e0012003c011006e04da001c1f909da328495e840d0432031a000c02900120004001810900b20094569800713d6020c0428df90215001e00180070202006c0b180528037000400180090212016434c94fd00020094001800902120164041800715a600a44f5808505f237e400d400780060024000810900b2012c003810901d2091c0a5400780a2012c00480010006042404180590cbe00ac34c803b1bf2001c002805d00f208ec02b811900b21eccaed816d0afe1c9c0b9818d2bb25adc99988bc80af017caed80570179017e0e1866f051a0a0439380d91c95015e140813080a301ac015404b8012000400181090106016432f802b0d3200ec6fc8079021500ee06a806e80530ac4001c03b000e0014021812d0006009400480e900a213ac06b811a800700240018ec50002012c01480828097000400480031d8a09442de8041004a020464a804b010a0be40e280470385012e000800900063b1412885390552010401280070086012c5038c9d01ae034407b404b9d8a0aa427682a3261d000e02180250012001c000805900fa13ac2768003007602040028c95032e014c02080ab261d000e0218085000500ee021802a80530aa412896930e3d00960ab80e9036e001c00fc005008604b2006c12d00090026031800700520034000805f004a1334237800900ae007c032806900f204e406a803b0096453200fc07901a6007c3754065800200a4003800d00be0094266846f000a002403c805700ca03e437a8587171a3014158904918f90196237806480af00a4003800d0002017c01284cd08de0014004805700e705cc032cb5118ee2e4c605815d238a1f143dc813280af1334237822f03aa161c0664009800e0014014800d0002017c01284cd08de1c0caf5927b260a00ac05382c30012015c18880530b0e3012004c4cd001201ec0a1873300a602e401940579dfe3cb42b28052809701e402b8f090a0a3f5a024c07902ce0aea012c007001a001c024805f004a001c024805f00520004074804500960484538872505b6019404480050186033c8d98073039238ac0a3814d0e4e01e41b883a1085202ec6d54073800e0004014804900be095c09080e9008a09d4392816100090196af58053058615fa014c041000e00a2031c00700be03a4145405f8456042404e404989920032014c165001b010c04e40078002001c02d8109001a133402f8ad2801b016c0848001001a00a402c400d800e19b46fc805b001a042434c806e801b016c158805b02120004003866d261a024c00781bd0026016402486c70d32003202dc00700b64c54065934080b70004049800f001206f400981c4800f001c014c093001e016c0de8012804b050c15d401b9f5605e41438e9f0aca3952003c01b0242001c0008725004a1a64471805b0126003c12381bd29fa03e40294025800e000400d80830cbe1a7434280631011006e00380010212083c084865f0d3a1a1400d810a800f0004012800700b213b403e4007804a024c00780e9000e00a41058109051656ec8a680fd0012004a019c17d00660a2413e8f87207100ce019823d04de159483f4033a0b215947c640258066000408480250126016c0098e1300ca01cc14080a51de101ce04980a51de90196049828f050a00ac0898eee80b7003c0044033800200940148065039500960498059021200ac0408168800706f408b4001800200cc001802500b6022c03986911d0501ce0398093001e000402d84710116000c0128033021201bc04680eb0aa101ce000805b08e211bc0458003004a00cc084807300de02440b2822501be0232048d16d02ca0104248821f000901ce0008003004a016c045869100663a0a02dc001000604240a1827a804b12ec456827a8007000401280330006016c039408d810a28fc73e4073810a059406f91d880b7055c00040258002042413f8001000600cc042802501be0592012c8830215000e000807300061a0c5cc805a800701cc06a80330002042423e802500ce5414001855123b20b5c5388164804b01cc012800080e7022c0198001097603a408480db019211c427380730aa23a0a039c0412b9612140af8b4280df03a409f8b991d5900ce000806f0065016e084805a80bf03a402f406f821203a434184bb0cc204fc02fc4db21ea0b6c15d40338002042401980790076035452f84bd028100ee0a181ea8067017c000810908fa01cc03384bd007657c400184910c52094c03781bd006501ce0008109016601cc238847318124c3470d82aa80bf017c000406f85a60b44149405f801e04241528165028616e406f800503d6017c0598c0902324c541b1866280bf04240f58067097a02d4af8404d81d206d2006c13f1bda094a000c04300020134006969701e10006026918700024aac741400180860134006800100be035c059405f80860004020804d001a03a40da805e8003027404c800080bf010c0de805e809b00348c396d311061a0c34e8661009a027c085404d801a467402d400d9b96010c048804d0d120234006806f013603a427e928300e20514950409b8116090c27391871aca4a8402080e900961712037c66d26824c344bd400da54201040459187001a3464055400da1521384941800d2542) (q (ReplayFast.packedGroup 6 0x49c625402d8022074404e402981d2092c014400f801e081c00a4025800203a413581650e4a009446096b8804b004400080e9008a05940fd80b70396138401e85c51d2e025c2b88226801f0004005802502ca0054000802d03f600bc00e803100ee01fc0748045001e00cc01181f3004e08641074033802a01fc002400f800a0044011800f0322014a018c02d005e002401980150062004400a811d0f3e2264002829f00461e9c0294033802a004401781d1006604743d087b92976054c04e811880670054004803181ce2fd2016c1f508360fd47f08803100a226411987b9111e55340168858804b00540128cbb163d00be0008519006900960048b3a80170094005874706cd002e012802f002a00240058b86805f00540fa84272c2a039420187c5272a480446787b9111e00b635f86bd002a44ac36580f2804b0094015c07516b100960048075002a31a45cd8419292e26f48898bd9100600941838060804f0004013401b800203a4022801b016e03c42b7933e8053324c00a4019802a004403f8e6912120062013c6a126c2089a011c1af0041001e11b8006801f003c62f401d848a35ea00dc24504850036007815080130134000c0110082014c0008009032e042413f8001802200ac1388001170e09d45cd800b99762dc2000c011000209d41278041001a002c0298271014e4ffc88987cb1006228c00d855d272a04d40308307004a28fa00dc0110082014c13a824f04e2029c9ff87c70f161f243c68015003a0006008802b002209d413881490082003400586c701f6000413b8f1480030004008827504e2052436380fb00350006008802704e2010413a824f0bc2052410e87c50f72014c1fa8c13015252ec0a983b70046102c6cf8000804f00441388275029203ec0274025a226200c3e289b506c2008a00ec011001a1d9409085190082014c2f082a5014203bc28887490b4a15b40ca8020803704d478a400d8022007400d800d008216a42d9802525560a442608a21004d00960068005008209c4110823e803b003400280410d06220c2488071047d006e006801b004a007400d8029001a00140208119018a5764248917f18c500a60068005008209c497e816f1bfa08fc012c0410049006e00e800d000a0104138801b25fa05bc6fe823f00ce092200dc011003a0034002804100a609c4014863d239e006a014c23f01be010495588830982485401c83690f790076002802d031a485400e800d008201c4014402d800a00b408c8011001a019c0038094805b00740068041031e00a624886350c521bca00ec00d008200740c7849122fe318c245401d801a0014020801d015e00969558883052213044a2872e803b010413885b3039203fc000401b80360462006c011001a0104029802504c2043400e800504ea161c0ac402580220094090804100a600342bf8725003a001490a84cd0e0611c400880590082014c04a93052bb244141298032804b0044006804100a604842bf872504b50076008800d0082014c00e85b30afe04843908725191a096a00ec011001a001402080530b5216cc0f1801d1b32009497384c7032d00960088005001a4854012812f021245c2012c01104c20104029800d000a078c90a810d04e209d42d98d3703060304728819709964c1412a8032801b003401280290022098413880050082014c2d485b3005a04a437892e70e6613140cb402d8022010413885b323020464263810480530094138800d008218f4002802d0de2484c014402d8022010402985b3191a065a012c271001a010431e8005239e0094014c01104e20104420814f10e600a40f085051e1500a62828efa804b0424012400d808209c400d800d004a0424008804104e221048828085022a0052012c011008209c431e8105041e5a3c05b400d802201040068271008216cc11d8e2b2b8d006e00895eb058500560158011808600540b880110e4a00b40498005011246cc261812500aa017403c801b1c5601a40a782ef0ac6302a00dc093008600540b88011000a130c392812500aa0174115815b0afe24940398275050500460218015004a004425e801b2b4e010c00a8025002212f400d80290a060a3c8044029803601e42818fd6802308ac00a805d0022047c024401180f20044115813905b60552012c125203e04947f88079051e3f7a00ac015002208ac03c813b1cde00940368e6d0a0639d49728058804b01741158079027634c409e4015802a01dc01240158126078c0024011802200a40f18015002208b4014c015004b00940084015808601e41158029027200540a180e902c60adc06a81eb099200fc8a682b9050a4072014c22b00510056115804300f204047ec8fdd002a3f6c01784c909863f5432980371e12047c76f80310346069440a403780f23f5c11585051fb100be03c822b027604f47338011005e077c2cc8f46802b01e4021809304561a5401b813b027a399c0518789000a00bc0ef80151e8d00de03c822b0286010c04480371fae021c15b403780f208ac7ec85051e1200a608f82aa804b08ac03c813b01ba04f200dc22b00363df400881db0051006e008822b0036009401b8fea804b010c0478093045600940e78297239d0096021808f0112024c115920500820ad407a80b08037006c0124037845607847a7402984563faa012c22b1cdd) (ReplayFast.packedGroup 3 0x61d94074800104d5000e00480150002097c022800d005e00740b28003000a002c00380f12676083a003c0150022003400391d48017000400a801100fe097c022826b001a485400c8d99000e28dc00b801e80130024007800b00ea31a2005c00f00560004005800f02ca0fd4014801b042e009407480010022005400980770046009c010829f005e00241258045005a072c10284ed09c20af41918beb015a10fc070878e805b261c02d40258002008c01381fb005e00740f980b7041e03a4023804480370054008800103f600bc00e81d100fe03a4012824b005a39a40cb81230766366402994730036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39460 : (runProg 6 (evenMask 217) (s39460,get4 s39460 0) p39460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R Z7450 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4719 u56 56) u120 120),Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5566 u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2424 109),(R Z6516 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3854,Z7602,(R u20 Z160 20)⟩,⟨(R u20 Z1000 20),Z4888,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1789,(R (R Z5859 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6797,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,⟨Z1172,Z5068,Z1172,Z1172⟩,⟨(R u102 Z1976 102),Z6118,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z3019,(R Z7057 u92 92),Z3019,Z3019⟩⟩,⟨⟨Z502,Z4442,Z502,Z502⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨Z2241,(R (R Z6330 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3323,(R (R Z7303 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7477 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z767,Z4756,Z767,Z767⟩,⟨(R u29 Z1566 29),Z5602,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,Z7643,(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z4933 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1826 44),Z5982,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z6821,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,(R (R Z4176 u56 56) u120 120),Z382,Z382⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5114 u87 87),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2048,Z6162,Z2048,Z2048⟩,⟨(R u124 Z3079 124),Z7089,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z531,(R (R Z4498 u56 56) u120 120),Z531,Z531⟩,⟨(R Z1408 u92 92),(R Z5424 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z6364,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3393,(R Z7348 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7501 u92 92),(R u65 Z67 65)⟩,⟨(R u20 Z894 20),Z4801,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1631 u16 16),(R (R Z5659 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2518 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z4027,(R Z7703 u92 92),Z276⟩,⟨Z1117,Z4979,Z1117,Z1117⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨(R u39 Z2807 39),Z6848,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4239 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z5151,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2150 44),Z6220,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7176,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z557,(R (R Z4540 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1469 29),Z5466,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7556,(R u65 Z115 65)⟩,⟨Z954,Z4831,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6778,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z4075,Z7770,Z300⟩,⟨Z1144,Z5011,Z1144,Z1144⟩,⟨(R u102 Z1951 102),Z6066,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 Z2964 62),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z476,(R Z4370 u87 87),Z476,Z476⟩,⟨Z1332,(R (R Z5218 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2189,(R (R Z6300 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3261,Z7232,Z3261,Z3261⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4660 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),(R Z5522 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨Z3540,(R (R Z7431 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R (R Z7455 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z714,(R Z4737 u87 87),Z714,Z714⟩,⟨(R u93 Z1529 93),(R Z5572 u87 87),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u16 16),(R Z6528 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z174,Z3866,Z7619,Z174⟩,⟨(R u20 Z1004 20),(R (R Z4900 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1812 u103 103),Z5958,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6805,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,(R Z4136 u87 87),Z359,Z359⟩,⟨(R u20 Z1202 20),Z5090,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z1989 39),(R Z6126 u92 92),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3028 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R (R Z4453 u56 56) u120 120),Z506,Z506⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨(R u44 Z2247 44),(R (R Z6340 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3328,(R Z7309 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7482 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),(R (R Z4764 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3976,Z7657,(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z4960,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z6831 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,(R Z4199 u87 87),Z389,Z389⟩,⟨Z1254,Z5121,Z1254,Z1254⟩,⟨(R u102 Z2071 102),(R (R Z6174 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7096 u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z542,Z4512,Z542,Z542⟩,⟨Z1412,Z5432,Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,(R (R Z7398 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R Z7517 u92 92),(R u65 Z71 65)⟩,⟨Z908,Z4808,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5689 u56 56) u120 120),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4035 u56 56) u120 120),(R Z7710 u92 92),(R u102 Z283 102)⟩,⟨Z1122,(R (R Z4987 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1860,Z6032,Z1860,Z1860⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6857,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4316 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,Z5172,Z1310,Z1310⟩,⟨Z2161,Z6248,Z2161,Z2161⟩,⟨Z3216,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z561,Z4564,Z561,Z561⟩,⟨(R u29 Z1474 29),Z5488,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R (R Z7417 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7565,(R u65 Z125 65)⟩,⟨(R Z986 u84 84),Z4838,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1734 u38 38),(R (R Z5749 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2556 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4080,Z7783,(R u39 Z316 39)⟩,⟨Z1149,Z5036,Z1149,Z1149⟩,⟨(R u102 Z1961 102),Z6080,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2976 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,(R (R (R Z4406 u56 56) u87 87) u120 120),Z486,Z486⟩,⟨Z1353,(R Z5225 u87 87),Z1353,Z1353⟩,⟨Z2205,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2205,Z2205⟩,⟨(R u62 Z3268 62),(R Z7240 u92 92),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4678 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6478,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3563,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7460 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z4744,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),(R Z5580 u87 87),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6546,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3875,Z7629,Z182⟩,⟨(R u20 Z1008 20),Z4914,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4148,Z366,Z366⟩,⟨(R u20 Z1207 20),(R (R Z5098 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z1999 39),Z6134,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3032 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,Z4466,Z510,Z510⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u44 Z2255 44),(R (R Z6348 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,(R Z7321 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7486 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4771,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5637,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6616,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z249,(R Z3996 u87 87),Z7684,Z249⟩,⟨Z1099,(R Z4967 u87 87),Z1099,Z1099⟩,⟨Z1834,Z5998,Z1834,Z1834⟩,⟨(R u62 Z2752 62),(R Z6837 u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z398,Z4211,Z398,Z398⟩,⟨(R u29 Z1266 29),Z5131,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z6188,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7112,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z546,Z4527,Z546,Z546⟩,⟨(R u20 Z1418 20),(R (R Z5439 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2317 109),Z6392,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3430,(R (R Z7402 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,Z7522,(R u1 Z90 1)⟩,⟨(R Z931 u84 84),(R Z4814 u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5701,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z287,Z4050,(R Z7726 u92 92),Z287⟩,⟨Z1133,Z4995,Z1133,Z1133⟩,⟨(R Z1868 u108 108),(R (R Z6044 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2928 113),Z6880,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4327,Z455,Z455⟩,⟨Z1317,(R (R Z5179 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨(R Z3237 u61 61),(R (R Z7196 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z565,(R (R Z4576 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6444,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3510,(R (R Z7422 u16 16) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7572,(R u65 Z129 65)⟩,⟨(R u20 Z992 20),Z4848,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u102 Z1750 102),(R (R Z5775 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,(R (R Z6787 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z328,Z4094,Z7808,Z328⟩,⟨Z1158,(R (R Z5043 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u102 Z1966 102),Z6088,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2988 124),Z6953,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z492,(R Z4420 u87 87),Z492,Z492⟩,⟨(R Z1357 u92 92),(R (R (R Z5231 u56 56) u87 87) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2231,(R (R Z6312 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u124 Z3297 124),Z7284,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4691,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5536 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6494 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3574,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4750,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5593,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6564,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z7637 u92 92),(R Z190 u84 84)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R u124 Z2662 124),Z6817,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4168,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1215,(R Z5108 u87 87),Z1215,Z1215⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨Z3037,(R (R Z7081 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z519,Z4486,Z519,Z519⟩,⟨Z1402,Z5306,Z1402,Z1402⟩,⟨(R (R u44 Z2266 44) u60 60),Z6356,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3372,Z7341,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z7492,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4777,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5643 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z264,Z4008,(R Z7696 u92 92),Z264⟩,⟨Z1108,(R Z4973 u87 87),Z1108,Z1108⟩,⟨Z1845,Z6014,Z1845,Z1845⟩,⟨(R (R Z2782 u120 120) u126 126),Z6842,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4230,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),Z5142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7126 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,Z4536,Z551,Z551⟩,⟨Z1425,(R (R Z5450 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6408 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R (R Z7408 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z7533,(R u1 Z101 1)⟩,⟨Z936,(R Z4821 u87 87),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5713 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6770,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4068 u87 87),Z7738,(R u102 Z291 102)⟩,⟨Z1139,Z5002,Z1139,Z1139⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6054,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2942,(R (R Z6902 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z470,(R (R Z4353 u56 56) u120 120),Z470,Z470⟩,⟨Z1327,(R (R Z5189 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2185 u108 108),(R (R Z6294 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3255,(R (R Z7201 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u44 Z574 44),Z4652,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1489 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6456,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,(R (R Z7426 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3845,(R Z7582 u92 92),(R u20 Z147 20)⟩,⟨(R u20 Z996 20),Z4861,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u102 Z1756 102),Z5842,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2589 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z4107 u56 56) u120 120),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1167,(R (R Z5053 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u102 Z1972 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3012,Z7033,Z3012,Z3012⟩⟩,⟨⟨Z498,Z4427,Z498,Z498⟩,⟨Z1363,Z5241,Z1363,Z1363⟩,⟨(R Z2237 u108 108),(R (R Z6318 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4695 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5544 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z6502 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3593,(R (R Z7444 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R (R Z7451 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z694 u16 16),(R (R Z4720 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5567 u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,(R Z6518 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u20 Z161 20),Z3856,Z7604,(R u20 Z161 20)⟩,⟨(R u20 Z1001 20),(R (R Z4890 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1799,(R (R Z5865 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4124,Z354,Z354⟩,⟨Z1173,(R (R Z5069 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u39 Z1983 39),Z6120,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3020 u60 60),Z7059,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z503,Z4443,Z503,Z503⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R u44 Z2243 44),(R (R Z6332 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3324,(R (R Z7305 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7478 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z768,Z4757,Z768,Z768⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6584,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7646,(R u65 Z221 65)⟩,⟨Z1065,Z4953,Z1065,Z1065⟩,⟨(R u44 Z1827 44),Z5984,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2713 113),Z6823,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4187,Z383,Z383⟩,⟨(R (R Z1251 u87 87) u120 120),Z5115,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6164,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u124 Z3080 124),Z7091,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z536,(R (R Z4499 u56 56) u120 120),Z536,Z536⟩,⟨(R Z1409 u92 92),(R Z5426 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2305 45),Z6366,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3395,(R Z7351 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7506,(R u65 Z68 65)⟩,⟨(R u20 Z897 20),Z4802,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1632 u16 16),Z5666,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2519 113),Z6734,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4032,(R Z7704 u92 92),(R u102 Z277 102)⟩,⟨Z1118,Z4980,Z1118,Z1118⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R (R Z2834 u103 103) u120 120),Z6850,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4250,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z5152,Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z6224,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z7177 u92 92),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5468,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z7413 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z7558,(R u65 Z116 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4833,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z4076,Z7772,Z308⟩,⟨Z1145,Z5014,Z1145,Z1145⟩,⟨(R u102 Z1954 102),Z6068,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 Z2965 62),(R (R Z6937 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z478,(R Z4382 u87 87),Z478,Z478⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u44 Z2197 44),(R (R Z6301 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3263,Z7237,Z3263,Z3263⟩⟩,⟨⟨(R u44 Z585 44),Z4670,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1494 93),(R Z5525 u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6472,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,(R (R Z7432 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7456 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),Z4738,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6534,Z2469,Z2469⟩⟩,⟨⟨Z176,Z3868,Z7622,Z176⟩,⟨(R u20 Z1005 20),(R Z4907 u87 87),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1813 u103 103),Z5960,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6806,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4138,Z360,Z360⟩,⟨Z1203,Z5095,Z1203,Z1203⟩,⟨(R u39 Z1993 39),(R Z6128 u92 92),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3029 124),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z507,(R (R Z4454 u56 56) u120 120),Z507,Z507⟩,⟨Z1381,(R (R Z5273 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2249 44),(R (R Z6342 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3333,Z7311,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R Z7483 u16 16) u80 80),Z35⟩,⟨(R Z774 u80 80),Z4767,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5611,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3983,Z7658,(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z4961,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨Z2731,(R Z6833 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z391,Z4202,Z391,Z391⟩,⟨(R u29 Z1255 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,(R (R Z6176 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7107 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z543,Z4515,Z543,Z543⟩,⟨Z1414,Z5433,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R (R Z7399 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z7518 u92 92),Z87⟩,⟨Z926,(R (R Z4809 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1654 u92 92),Z5692,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2524 49),Z6750,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,(R (R Z4036 u56 56) u120 120),(R Z7711 u92 92),Z284⟩,⟨Z1125,Z4990,Z1125,Z1125⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨(R u49 Z2895 49),Z6872,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,(R (R Z5174 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2170,(R Z6250 u92 92),Z2170,Z2170⟩,⟨(R Z3233 u61 61),(R (R Z7192 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z562,Z4572,Z562,Z562⟩,⟨(R u29 Z1477 29),Z5489,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6434,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3465,(R (R Z7419 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7567 u92 92),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),Z4842,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1735 u38 38),Z5768,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2557 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z317,Z4082,Z7784,Z317⟩,⟨Z1151,(R (R Z5038 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u102 Z1962 102),Z6082,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2982,(R (R Z6944 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z488,(R (R (R Z4407 u56 56) u87 87) u120 120),Z488,Z488⟩,⟨(R Z1354 u92 92),(R Z5228 u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2209,(R (R (R Z6308 u16 16) u80 80) u92 92),Z2209,Z2209⟩,⟨Z3274,(R Z7242 u92 92),Z3274,Z3274⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4679 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R Z5531 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6480,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3564,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7462 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z722,Z4745,Z722,Z722⟩,⟨Z1553,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z6548,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z185,Z3876,(R Z7633 u92 92),Z185⟩,⟨(R u20 Z1009 20),Z4915,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨Z2626,Z6812,Z2626,Z2626⟩⟩,⟨⟨Z369,Z4152,Z369,Z369⟩,⟨Z1209,Z5101,Z1209,Z1209⟩,⟨(R u39 Z2001 39),Z6136,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3033 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,Z4467,Z511,Z511⟩,⟨Z1385,(R (R Z5299 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u44 Z2257 44),Z6350,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,Z7326,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R (R Z7488 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4772,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),Z5638,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3998,(R Z7688 u92 92),Z255⟩,⟨Z1102,(R Z4968 u87 87),Z1102,Z1102⟩,⟨(R u44 Z1835 44),Z6006,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6838 u92 92),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4215,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1267 29),Z5133,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),(R Z6190 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7114,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z547,Z4528,Z547,Z547⟩,⟨Z1419,Z5447,Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z6402,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z7403 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7526,(R u1 Z92 1)⟩,⟨(R Z932 u84 84),(R Z4815 u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5704 u56 56) u120 120),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),Z6765,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4055,(R Z7731 u92 92),(R u102 Z288 102)⟩,⟨Z1134,Z4996,Z1134,Z1134⟩,⟨(R Z1869 u108 108),Z6046,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨Z1321,Z5182,Z1321,Z1321⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,⟨Z3242,(R (R Z7198 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z568,Z4587,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6449 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3521,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7577,(R u65 Z130 65)⟩,⟨(R u20 Z993 20),Z4849,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u102 Z1751 102),(R (R Z5779 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z4095,Z7845,Z331⟩,⟨Z1160,Z5046,Z1160,Z1160⟩,⟨(R u102 Z1968 102),Z6094,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2997 u126 126),Z6963,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,Z4422,Z495,Z495⟩,⟨(R Z1359 u92 92),(R Z5234 u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2232,(R (R Z6313 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3300,(R (R Z7293 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4692,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5537 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6496 u92 92),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3575,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7467 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z4751,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z6570,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z7639 u92 92),(R Z191 u84 84)⟩,⟨(R u29 Z1050 29),Z4926,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R Z6818 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4172,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1218 20),(R Z5109 u87 87),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z2035 39),Z6148,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3042,Z7082,Z3042,Z3042⟩⟩,⟨⟨Z522,Z4488,Z522,Z522⟩,⟨Z1403,(R (R Z5309 u56 56) u120 120),Z1403,Z1403⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6358 u92 92),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3373,(R Z7344 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,Z7495,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4780 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1628,(R (R Z5649 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4011,(R Z7699 u92 92),(R Z269 u38 38)⟩,⟨Z1111,(R Z4974 u87 87),Z1111,Z1111⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4231,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6210,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z3169 62),Z7147,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z554,(R (R Z4537 u56 56) u120 120),Z554,Z554⟩,⟨(R u20 Z1427 20),Z5457,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2322 109),Z6412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R Z7409 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z7536,(R u1 Z102 1)⟩,⟨(R u20 Z941 20),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6771,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4069,Z7740,(R u102 Z292 102)⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6056,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2946,(R (R Z6932 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z471,(R (R Z4354 u56 56) u120 120),Z471,Z471⟩,⟨Z1328,(R Z5208 u87 87),Z1328,Z1328⟩,⟨(R Z2186 u108 108),(R (R Z6296 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3258,Z7215,Z3258,Z3258⟩⟩,⟨⟨(R u44 Z575 44),Z4656,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),(R Z5514 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6458,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3531,(R (R Z7428 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3847,(R Z7583 u92 92),(R u20 Z153 20)⟩,⟨(R u20 Z997 20),(R (R Z4864 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,(R (R Z5843 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z6793,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z4108 u56 56) u120 120),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1169,(R Z5059 u87 87),Z1169,Z1169⟩,⟨(R u102 Z1973 102),(R (R Z6112 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3015,(R (R Z7038 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z499,Z4428,Z499,Z499⟩,⟨Z1365,(R (R Z5243 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2238 u108 108),(R (R Z6320 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z7298 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5545 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z6504 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,(R (R Z7445 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R (R Z7452 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z695 u16 16),Z4733,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2441 44),(R Z6520 u92 92),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z163,Z3857,Z7606,Z163⟩,⟨(R u20 Z1002 20),(R (R Z4894 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1800,(R (R Z5894 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z4130,Z356,Z356⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨(R u39 Z1984 39),Z6122,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z3023 u60 60),(R (R Z7068 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z504,Z4447,Z504,Z504⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R u44 Z2244 44),(R (R Z6334 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3325,(R (R Z7306 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R (R Z7479 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4758,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z6588,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,Z7654,(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z4954,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R Z5986 u92 92),Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6829 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,Z4188,Z385,Z385⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5117,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u102 Z2067 102),Z6172,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3083 124),Z7092,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z539,(R (R Z4500 u56 56) u120 120),Z539,Z539⟩,⟨(R Z1410 u92 92),(R (R (R Z5427 u56 56) u87 87) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),Z6368,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3397,Z7364,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7513 u92 92),(R u65 Z69 65)⟩,⟨Z900,Z4803,Z900,Z900⟩,⟨Z1641,(R (R Z5668 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2521 113),Z6736,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,(R (R Z4033 u56 56) u120 120),(R Z7706 u92 92),Z281⟩,⟨Z1119,Z4981,Z1119,Z1119⟩,⟨Z1856,Z6028,Z1856,Z1856⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6853,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4251,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,(R (R Z5153 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2152 44),(R (R Z6234 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7189 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z559,Z4552,Z559,Z559⟩,⟨(R u29 Z1471 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,(R (R Z7414 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7560,(R u65 Z117 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4834 u56 56) u120 120),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1712,(R (R Z5739 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4078,Z7773,(R u39 Z309 39)⟩,⟨Z1146,(R (R Z5017 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u102 Z1956 102),Z6070,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2970 u60 60),(R (R Z6938 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z481,(R Z4384 u87 87),Z481,Z481⟩,⟨Z1342,(R Z5223 u87 87),Z1342,Z1342⟩,⟨(R u44 Z2198 44),(R (R Z6302 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3264,(R Z7238 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R Z586 u16 16),Z4671,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5526 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6474,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3543,(R (R Z7433 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7457 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z4739,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5576 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6536,Z2475,Z2475⟩⟩,⟨⟨Z178,Z3873,Z7624,Z178⟩,⟨(R u20 Z1006 20),Z4908,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6807 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z4142,Z363,Z363⟩,⟨Z1204,Z5096,Z1204,Z1204⟩,⟨(R u39 Z1996 39),Z6130,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3030 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z508,(R (R Z4455 u56 56) u120 120),Z508,Z508⟩,⟨Z1382,(R (R Z5294 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u44 Z2251 44),(R (R Z6344 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R Z7484 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z776,Z4769,Z776,Z776⟩,⟨(R u93 Z1583 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3984,Z7659,Z244⟩,⟨Z1095,(R (R Z4962 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u44 Z1832 44),Z5994,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2734,(R Z6834 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z392,Z4203,Z392,Z392⟩,⟨(R u29 Z1260 29),Z5126,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6180,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7109,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z544,Z4525,Z544,Z544⟩,⟨(R u20 Z1415 20),Z5436,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7519 u92 92),Z88⟩,⟨Z927,Z4812,Z927,Z927⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5694 u56 56) u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),Z6752,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z4047,(R Z7722 u92 92),Z285⟩,⟨Z1128,Z4991,Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z6036,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2902 49),Z6873,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5177,Z1315,Z1315⟩,⟨Z2171,(R Z6252 u92 92),Z2171,Z2171⟩,⟨(R Z3234 u61 61),(R (R Z7193 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z563,(R (R Z4574 u56 56) u120 120),Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5490 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6436,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3467,(R (R Z7420 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7568,(R u65 Z127 65)⟩,⟨(R u20 Z990 20),Z4844,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1736,(R (R Z5770 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4083,Z7785,(R u39 Z319 39)⟩,⟨Z1154,Z5041,Z1154,Z1154⟩,⟨(R u102 Z1963 102),Z6084,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2986 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z489,(R (R (R Z4408 u56 56) u87 87) u120 120),Z489,Z489⟩,⟨(R Z1355 u92 92),(R Z5229 u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2215,(R (R Z6309 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u62 Z3280 62),(R Z7244 u92 92),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4680 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5532 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6484,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3566,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z7464 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z724,Z4746,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z6552,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z7634 u92 92),(R Z188 u84 84)⟩,⟨(R u20 Z1011 20),(R (R Z4917 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1819,(R (R Z5970 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2628,Z6813,Z2628,Z2628⟩⟩,⟨⟨Z372,Z4162,Z372,Z372⟩,⟨(R u20 Z1212 20),(R Z5103 u87 87),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z2002 39),Z6138,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3034 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨Z1386,Z5302,Z1386,Z1386⟩,⟨(R u44 Z2260 44),Z6352,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3355,(R Z7332 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7489,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u87 87),(R (R Z5639 u56 56) u120 120),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z258,Z3999,(R Z7692 u92 92),Z258⟩,⟨Z1105,(R Z4969 u87 87),Z1105,Z1105⟩,⟨(R u44 Z1836 44),Z6008,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u102 Z2770 102),Z6839,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z401 u80 80),Z4226,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1278,(R (R Z5134 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2116 109),(R Z6192 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7122 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,Z4531,Z548,Z548⟩,⟨(R u20 Z1421 20),Z5448,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2319 109),Z6404,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z7405 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7528,(R u1 Z99 1)⟩,⟨(R Z933 u84 84),(R Z4816 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6767,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4062,Z7733,(R u102 Z289 102)⟩,⟨Z1136,Z4997,Z1136,Z1136⟩,⟨(R Z1870 u108 108),Z6048,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2934 113),Z6893,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,Z4343,Z465,Z465⟩,⟨Z1322,(R (R Z5183 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z6280,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3246,(R (R Z7199 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u44 Z569 44),Z4588,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R Z6450 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3524,(R (R Z7424 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3842,(R Z7579 u92 92),Z139⟩,⟨(R u20 Z994 20),Z4852,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1753,(R (R Z5785 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4099,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1161,(R (R Z5047 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u102 Z1969 102),Z6102,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2999,(R Z6986 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z496,Z4424,Z496,Z496⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4693 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),(R Z6498 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3589,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7474 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R Z4754 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5598,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),Z6572,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z7641 u92 92),(R Z192 u84 84)⟩,⟨(R u29 Z1051 29),Z4930,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1823 44),Z5978,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6819,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4174 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1241,(R Z5110 u87 87),Z1241,Z1241⟩,⟨(R u39 Z2037 39),Z6154,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3044,(R Z7084 u92 92),Z3044,Z3044⟩⟩,⟨⟨Z524,Z4491,Z524,Z524⟩,⟨Z1406,(R Z5418 u87 87),Z1406,Z1406⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6360 u92 92),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3375,(R Z7345 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,Z7496,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4783,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u16 16),Z5656,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4023,(R Z7700 u92 92),(R Z270 u38 38)⟩,⟨Z1114,(R (R (R Z4975 u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨(R u39 Z2801 39),Z6845,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z405 u80 80),Z4236,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z5147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6212,Z2133,Z2133⟩,⟨(R u62 Z3175 62),Z7166,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z555,(R (R Z4538 u56 56) u120 120),Z555,Z555⟩,⟨(R u20 Z1430 20),Z5459,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2323 109),Z6414,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3455,(R (R Z7410 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z7537,(R u1 Z103 1)⟩,⟨(R u20 Z943 20),(R Z4825 u87 87),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5732,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6773,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4070,Z7742,(R u102 Z293 102)⟩,⟨Z1142,Z5007,Z1142,Z1142⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6058 u92 92),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u62 Z2952 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z472,(R (R Z4356 u56 56) u120 120),Z472,Z472⟩,⟨Z1329,Z5209,Z1329,Z1329⟩,⟨Z2187,(R (R Z6297 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3259,Z7218,Z3259,Z3259⟩⟩,⟨⟨Z579,(R (R Z4658 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1491 93),(R Z5516 u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6460,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R (R Z7429 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3850,(R Z7587 u92 92),(R u20 Z158 20)⟩,⟨(R u20 Z998 20),Z4884,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,(R (R Z5849 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6794,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4118,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1170,Z5060,Z1170,Z1170⟩,⟨(R u102 Z1974 102),Z6114,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z3016,(R (R Z7053 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z500,Z4431,Z500,Z500⟩,⟨Z1368,Z5248,Z1368,Z1368⟩,⟨(R Z2239 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R Z7299 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4708,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),(R Z6510 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3595,(R (R Z7447 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R (R Z7453 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z696,Z4734,Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5571 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2452 44),(R Z6524 u92 92),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z172,Z3861,Z7607,Z172⟩,⟨(R u20 Z1003 20),Z4897,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1811,Z5956,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z6803,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z4132,Z357,Z357⟩,⟨Z1201,Z5089,Z1201,Z1201⟩,⟨(R u39 Z1987 39),Z6124,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3026 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨Z1376,(R (R Z5264 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2246 44),(R (R Z6336 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3327,Z7307,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z7481 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4761,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z5607,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3974,Z7656,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),(R Z5988 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2719 113),(R Z6830 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,(R Z4197 u87 87),Z386,Z386⟩,⟨(R (R Z1253 u84 84) u120 120),Z5120,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u102 Z2069 102),(R (R Z6173 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3089 124),Z7094,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z541,Z4511,Z541,Z541⟩,⟨(R Z1411 u92 92),Z5431,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6378,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3399,Z7386,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7516 u92 92),(R u65 Z70 65)⟩,⟨Z901,Z4806,Z901,Z901⟩,⟨Z1647,Z5687,Z1647,Z1647⟩,⟨Z2522,Z6748,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4034 u56 56) u120 120),(R Z7707 u92 92),(R u102 Z282 102)⟩,⟨Z1121,Z4984,Z1121,Z1121⟩,⟨Z1857,Z6030,Z1857,Z1857⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6855,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4314 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5156,Z1309,Z1309⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨Z3211,(R (R Z7190 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z560,Z4563,Z560,Z560⟩,⟨(R u29 Z1473 29),Z5472,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3463,(R (R Z7415 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,Z7563,(R u65 Z118 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4837,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1733 u38 38),(R (R Z5743 u56 56) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2555 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4079,Z7775,(R u39 Z310 39)⟩,⟨Z1147,Z5020,Z1147,Z1147⟩,⟨(R u102 Z1957 102),Z6078,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u124 Z2975 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,(R Z4398 u87 87),Z483,Z483⟩,⟨Z1343,(R Z5224 u87 87),Z1343,Z1343⟩,⟨(R u44 Z2199 44),(R (R Z6304 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 Z3267 62),(R Z7239 u92 92),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z593,Z4672,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z5527 u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6476,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3555,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7459 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z4741,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),Z6540,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z180,Z3874,Z7628,Z180⟩,⟨(R u20 Z1007 20),Z4911,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1815,Z5964,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z4144,Z365,Z365⟩,⟨(R u20 Z1206 20),Z5097,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1998 39),Z6132,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3031 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z509,(R (R Z4456 u56 56) u120 120),Z509,Z509⟩,⟨Z1383,Z5297,Z1383,Z1383⟩,⟨(R u44 Z2253 44),(R (R Z6345 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R (R Z7485 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4770 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6614,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3990,Z7661,Z247⟩,⟨Z1098,Z4965,Z1098,Z1098⟩,⟨(R u44 Z1833 44),Z5996,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2743 62),(R Z6836 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z395,Z4208,Z395,Z395⟩,⟨(R u29 Z1261 29),Z5127,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z6184,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7110,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z545,Z4526,Z545,Z545⟩,⟨Z1416,Z5438,Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6388,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R (R Z7401 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7521 u92 92),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),(R Z4813 u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z5698 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z6763,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4048,(R Z7724 u92 92),(R u102 Z286 102)⟩,⟨Z1132,Z4992,Z1132,Z1132⟩,⟨(R Z1866 u108 108),(R (R Z6042 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2927 113),Z6875,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨Z2179,Z6256,Z2179,Z2179⟩,⟨(R Z3235 u61 61),(R (R Z7194 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z564,(R (R Z4575 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1484 93),Z5493,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6440,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3496,(R (R Z7421 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7570,(R u65 Z128 65)⟩,⟨(R u20 Z991 20),(R (R Z4845 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u102 Z1749 102),Z5773,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2574,(R (R Z6785 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u39 Z320 39),Z4084,Z7804,(R u39 Z320 39)⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨(R u102 Z1965 102),Z6086,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u124 Z2987 124),(R Z6948 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z491,(R Z4419 u87 87),Z491,Z491⟩,⟨(R Z1356 u92 92),(R Z5230 u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2230,(R (R Z6310 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3296 124),(R Z7247 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4690,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1500,(R Z5535 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6488,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),(R (R Z4747 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5592,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6556,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z189,Z3879,(R Z7635 u92 92),Z189⟩,⟨Z1042,(R Z4923 u87 87),Z1042,Z1042⟩,⟨(R u44 Z1820 44),(R (R Z5972 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6815,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4164,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1213 20),(R Z5105 u87 87),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z2003 39),Z6140,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3035 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z518,Z4475,Z518,Z518⟩,⟨Z1400,(R (R Z5303 u56 56) u120 120),Z1400,Z1400⟩,⟨(R (R u44 Z2263 44) u60 60),Z6354,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3359,Z7334,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R Z7490 u92 92),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6658,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z4004,(R Z7694 u92 92),Z261⟩,⟨Z1107,(R Z4972 u87 87),Z1107,Z1107⟩,⟨(R u44 Z1838 44),Z6012,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u102 Z2779 102),Z6840,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z402,Z4227,Z402,Z402⟩,⟨(R u93 Z1281 93),Z5141,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6198,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7124 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,Z4532,Z550,Z550⟩,⟨(R u20 Z1424 20),Z5449,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),(R Z6406 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R (R Z7407 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z7530,(R u1 Z100 1)⟩,⟨Z934,(R Z4819 u87 87),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6768 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z4064,Z7735,Z290⟩,⟨Z1137,(R (R Z4998 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u113 Z2939 113),Z6900,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,Z4347,Z466,Z466⟩,⟨Z1323,Z5186,Z1323,Z1323⟩,⟨(R Z2184 u108 108),(R (R Z6293 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3254,(R (R Z7200 u16 16) u80 80),Z3254,Z3254⟩⟩,⟨⟨Z573,Z4651,Z573,Z573⟩,⟨(R u93 Z1488 93),Z5502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6452 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3527,(R (R Z7425 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3843,(R Z7580 u92 92),Z141⟩,⟨(R u20 Z995 20),(R (R Z4855 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u102 Z1755 102),(R (R Z5839 u56 56) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2586 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4106 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1164,Z5050,Z1164,Z1164⟩,⟨(R u102 Z1971 102),Z6108,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z3011,Z7012,Z3011,Z3011⟩⟩,⟨⟨Z497,Z4426,Z497,Z497⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨(R Z2236 u108 108),(R (R Z6316 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7295 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5541 u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2409 109),(R Z6500 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R (R (R Z7443 u16 16) u80 80) u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7475 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z750,Z4755,Z750,Z750⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2494 49),Z6578,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3883,(R Z7642 u92 92),(R Z193 u84 84)⟩,⟨(R u29 Z1056 29),Z4931,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4175 u56 56) u120 120),Z380,Z380⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z5111 u56 56) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u39 Z2039 39),Z6156,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3051,Z7086,Z3051,Z3051⟩⟩,⟨⟨Z529,Z4496,Z529,Z529⟩,⟨(R Z1407 u92 92),(R Z5420 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,(R Z7347 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,Z7500,(R u65 Z66 65)⟩,⟨Z883,(R Z4799 u87 87),Z883,Z883⟩,⟨(R Z1630 u16 16),Z5658,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2517 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z4026,(R Z7702 u92 92),Z275⟩,⟨Z1116,(R Z4978 u87 87),Z1116,Z1116⟩,⟨Z1850,Z6020,Z1850,Z1850⟩,⟨(R u39 Z2804 39),Z6847,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z406,(R (R Z4238 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1293 93),Z5150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z556,(R (R Z4539 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6416,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,(R (R Z7411 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7538,(R u1 Z104 1)⟩,⟨Z953,Z4827,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5734 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6776,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z294,Z4074,Z7760,Z294⟩,⟨Z1143,(R (R Z5008 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u109 Z1917 109),Z6062,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2953 62),(R (R Z6934 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z475,Z4367,Z475,Z475⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R (R Z6298 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3260,(R Z7227 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4659 u56 56) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6464,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3538,(R (R Z7430 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3852,Z7599,Z159⟩,⟨(R u20 Z999 20),(R (R Z4885 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u39 Z1770 39),(R (R Z5853 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),(R Z6795 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4119,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1171,Z5062,Z1171,Z1171⟩,⟨(R u102 Z1975 102),Z6116,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨Z501,Z4441,Z501,Z501⟩,⟨Z1369,(R (R Z5254 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R (R Z6328 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R Z7301 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4718 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5550 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z6512 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R (R Z7449 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39460 ok39460)
