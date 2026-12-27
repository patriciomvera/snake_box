import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 131948912214032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 138000521805862) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 891802891542118436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 4899086345) (lf 3260771) (lf 4899086345) (lf 4899086345)) (node (lf 97318524477583) (lf 16912449576) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783495310) (lf 138005219836022) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826438324271) (lf 972885284000137272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080250851340) (lf 10940039198) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93694038668630720082395158) (lf 12214501430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 6051171644292049518604) (lf 1827037) (lf 1827037)) (lf 69826975260727)) (node (node (lf 1269899) (lf 17047249022) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 738675560167014408) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 972878684514353172) (lf 942187) (lf 942187)) (lf 2089185))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 14496956571) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 8781695104366632828964) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275027628) (lf 1144052852273938472) (lf 131953275027628) (lf 131953275027628)) (node (lf 5839167571) (lf 6789041405042750504968) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1044953873959944260) (lf 17114718383) (lf 17114718383))) (node (node (lf 3557007381) (lf 11544059948) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 8707610877302113878028) (lf 6510321741) (lf 6510321741)) (lf 16577650871)) (node (node (lf 10551960982613777399822) (lf 1008923977362178134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 1130533257969762312) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 7305658333195195957270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 100066161770526) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 891820483057057819) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 8707755006783841157158) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1080958476085788716) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 6789149491433807593480) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16175194289) (lf 1108013066178445416) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838725143) (lf 12214255651) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 131955757547606) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 6789140487533087719438) (lf 1826911) (lf 1826911)) (lf 1908921)) (node (node (lf 352291) (lf 139646432772112) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1130494775464869902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1098997066401480726) (lf 16443613413) (lf 16443613413)) (lf 3522833))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 11677319208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1130531063107223622) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 118760544796742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961376916589078724614) (lf 548880) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025317) (lf 139649654702126) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 8560117987306438590472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 64329148440629)) (node (node (lf 1543675913) (lf 14362894422) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 1135019264605585484) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 9076861011850404134926) (lf 1843297) (lf 1843297)) (lf 14020088513050138345532)) (node (node (lf 125906229436549) (lf 918834384642424848) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 138003206029334) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1044931881579905060) (lf 6912794663) (lf 6912794663)) (lf 3473695)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135030259721961488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8781541981979301953572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3211625) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403519221903) (lf 1080973869248479272) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 1130538761970434152) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194347) (lf 118759604486200) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 918841536971112478) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 138550679928886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 6051207673089068548108) (lf 1827027) (lf 1827027)) (lf 69826975031351)) (node (node (lf 10478164998020038606860) (lf 1008916280780783688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 138000521560072) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1098997066267262996) (lf 1990885) (lf 1990885)) (lf 139654890127584))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 130853695766555) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 882802295128490022) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626571) (lf 3195253) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 819749695819005996) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1044943972181082182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 1144008871808172067) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 13690896460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1062946278478807052) (lf 8389369941) (lf 8389369941)) (lf 16577896665)) (node (node (lf 12819095695) (lf 1144037459110920259) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 1130484879725854732) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 9076545764274534137878) (lf 7047258181) (lf 7047258181)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 117658348077086) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 118760409694235) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 9076861025044543668262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 3506557) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 9298239971626505338924) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 8560036922513145774088) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145137) (lf 9076870070726705397868) (lf 16175145137) (lf 16175145137))) (node (node (lf 100615985488019) (lf 1144014369366499382) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 138553498501216) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 972867688995258382) (lf 8523604055) (lf 8523604055)) (lf 2056315)) (node (node (lf 1400995) (lf 1080958476085461008) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 1130533258372415502) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1130538759688732742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 129754184122448) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480971) (lf 13086916624) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 8560172030501967134728) (lf 15101272279) (lf 15101272279)) (lf 13724936101522781798452)) (node (node (lf 1261038683465875464) (lf 15033983072) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056363) (lf 1144046255204073556) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 9002686729286012026900) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9335178535360133824700)) (node (node (lf 1026919682161262724) (lf 688144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 1130494776941264932) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 7231952429390097743908) (lf 15638257831) (lf 15638257831)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 10469310492) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 1130531060959739942) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1062939679261327396) (lf 16175145161) (lf 16175145161))) (node (node (lf 13422895236) (lf 3178861) (lf 13422895236) (lf 13422895236)) (node (lf 7010555477762724118670) (lf 963882476215304232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 1108015261108060268) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1108004267937939512) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 1335336) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8855337975369133785142) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 7231862344203410636812) (lf 1728715) (lf 1728715)) (lf 17114783987)) (node (node (lf 12684861581) (lf 1008918477656555596) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 891787497707888648) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 7231862349700968775702) (lf 1990887) (lf 1990887)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 9372080982320913285148) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 138005219508342) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1062946280223637542) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 11543412780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 9076473698983914684424) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171728) (lf 1098997069622706246) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 98966516703378) (lf 900827139535339566) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515577) (lf 138552156323916) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 118756651696140) (lf 8389369885) (lf 8389369885)) (lf 2023609)) (node (node (lf 1294492) (lf 10469212176) (lf 1294492) (lf 1294492)) (node (lf 1728707) (lf 1130511268005314572) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1107982275423682582) (lf 7315693605) (lf 7315693605)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 1130533261996294212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1044936280431722552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 96766150705160) (lf 135804250415255) (lf 135804250415255)) (lf 16443662547)) (node (node (lf 118208171532423) (lf 13691543628) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 139654889193596) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 9076536752677232869390) (lf 1843423) (lf 1843423)) (lf 2072827)) (node (node (lf 29140078338053) (lf 11677319184) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 138003206012948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 972868789983297572) (lf 7449944167) (lf 7449944167)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1080963973643681832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 138004547862608) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 127557845778536) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222791) (lf 123158389325840) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 8560181037701221892104) (lf 778333) (lf 778333)) (lf 139104664576181)) (node (node (lf 153935386148872) (lf 16107724912) (lf 153935386148872) (lf 153935386148872)) (node (lf 4094074909) (lf 9372081028500401651824) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 972867689397911572) (lf 1843423) (lf 1843423)) (lf 14093884496544902529086)) (node (node (lf 30239724199943) (lf 16912449552) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 90170356006948) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8560118002699601379364) (lf 16577781959) (lf 16577781959)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 98966515908636) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 138001058758712) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261412394) (lf 1044953871812460580) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 138546787287080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755400) (lf 792710509358055432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 8560181070686570725444) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 112163272884264) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9372080996614564446262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 8560027917512914272268) (lf 1663131) (lf 1663131)) (lf 17114783959)) (node (node (lf 1302559) (lf 123156241842260) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 118757658787848) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 8560027923010472411158) (lf 1925315) (lf 1925315)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 94568603549726) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 138003206307896) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 972878685722312742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 738665111048454152) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175194349) (lf 130856380121168) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080563219) (lf 12080144436) (lf 2080563219) (lf 2080563219)) (node (lf 3825639465) (lf 16107044948) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 9076861010750892507148) (lf 16980353229) (lf 16980353229)) (lf 2007257)) (node (node (lf 1835166) (lf 109955994943504) (lf 1835166) (lf 1835166)) (node (lf 55531042086981) (lf 1130531059214909452) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1044917583902015510) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 900814488306286632) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 138001997496390) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 107763951337540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204103) (lf 3539327) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 7231952413996934955016) (lf 135804116066455) (lf 135804116066455)) (lf 16309182643)) (node (node (lf 963857191810515078) (lf 688195) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 8265105225299742343240) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1044931880103510030) (lf 14967038111) (lf 14967038111)) (lf 2072701)) (node (node (lf 88255274414894044026257412) (lf 918833285130780688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1130537656821645332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 882802294994272292) (lf 7449927751) (lf 7449927751)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 688168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130856783528134) (lf 127557845606504) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856929839) (lf 135254427172982) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44531361898509) (lf 10469531676) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 139650057355316) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1044953869933412360) (lf 778315) (lf 778315)) (lf 139104664461493)) (node (node (lf 221195) (lf 16913031292) (lf 221195) (lf 221195)) (node (lf 8389107741) (lf 1130480481410842632) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 96766956011540) (lf 843877) (lf 843877)) (lf 17114783983)) (node (node (lf 88859811120685952352403462) (lf 1080973869248479248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1130531060825522212) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 972885282657959972) (lf 62129453998121) (lf 62129453998121)) (lf 3424553))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 138546787287056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 828753594659684379) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960348811304) (lf 972886382169604132) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 131403519221927) (lf 17046683688) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 1130533264412213352) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438291503) (lf 8560172056890246201400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1225023080250851336) (lf 10603749406) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855654) (lf 117659958689846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 792711609138135052) (lf 1810643) (lf 1810643)) (lf 65428660084791)) (node (node (lf 1286173) (lf 918844288233209928) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 1130493675550572552) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 118757188567060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072817))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 10469670940) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 16846094512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 131953275027628) (lf 95669054717996) (lf 131953275027628) (lf 131953275027628)) (node (lf 5704933395) (lf 666607517010395144) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762366017710) (lf 1062968272469459012) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704491029) (lf 11543273516) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 131954818023496) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 828759097855115276) (lf 8389402717) (lf 8389402717)) (lf 140204310192311)) (node (node (lf 10671546511) (lf 1080981571400237142) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 1130534357481406472) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 972868789043773462) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 1130512371275055172) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 118758396526630) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 1144008871808499756) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 7305658325498614562824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175177961) (lf 1108015265201700972) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838659591) (lf 12215148598) (lf 5838659591) (lf 5838659591)) (node (lf 499755) (lf 138552827412566) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 7231862345302922264590) (lf 6510338135) (lf 6510338135)) (lf 1777849)) (node (node (lf 417827) (lf 11543085072) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1130511268139532302) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8707908120375079010326) (lf 15906676933) (lf 15906676933)) (lf 3391763))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 900815587817930792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 1130533262130511942) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 1044943977013116998) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448974183116652550) (lf 1597456) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 8855337970971087274030) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 7305793433487435923464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727329300565)) (node (node (lf 3825393685) (lf 15033172003) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 8265105227498765598796) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 6051207677487115059220) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 114852565098911132447113276)) (node (node (lf 810742502000967812) (lf 100061195714576) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130531059885998102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1071953479344177188) (lf 16040927463) (lf 16040927463)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1135039055815114768) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 137999850012710) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 9076689887159191650340) (lf 15638257865) (lf 15638257865))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971431) (lf 1135017065582231592) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 1130534364192292972) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1044936275599687736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 107212987596830) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 6125057699778824273932) (lf 1827019) (lf 1827019)) (lf 13798732086116386390102)) (node (node (lf 10537312397) (lf 1080973874818842696) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 1130504670667014152) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 8707908119275567382548) (lf 1876163) (lf 1876163)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 138548935098396) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 138004682637422) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 96768163971110) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42332338626565) (lf 3277173) (lf 42332338626565) (lf 42332338626565)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 675614716265152520) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1062958370958999622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 11678277678) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 828739302619283468) (lf 6241820701) (lf 6241820701)) (lf 16577896633)) (node (node (lf 14966841503) (lf 1144052852273938467) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 828759098526203926) (lf 7047258149) (lf 7047258149)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 123155906297886) (lf 130303739125925) (lf 130303739125925)) (node (lf 59929625468997) (lf 118760410406980) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 891813893100847160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095354028164) (lf 3539325) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 9372026947921477763116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 828759097586679816) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 9076897092324469669996) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532435) (lf 13422362691) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 139653010145376) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 8560027918612425900046) (lf 6376054815) (lf 6376054815)) (lf 1024123)) (node (node (lf 1466531) (lf 1135001672419213328) (lf 1466531) (lf 1466531)) (node (lf 1026932878649893058) (lf 1130504671472320532) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 7231871364596804927524) (lf 15369543845) (lf 15369543845)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 918833285130780712) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 14496784464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 130853695766608) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 117660831105040) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 8707745983091911983112) (lf 14564384969) (lf 14564384969)) (lf 13724904574675183108148)) (node (node (lf 153933104447496) (lf 16107044899) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056347) (lf 1144052852273938516) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 792723704303091732) (lf 193520556818512) (lf 193520556818512)) (lf 2089087)) (node (node (lf 8412526040113556504708) (lf 14362001424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 96768029392923) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 7305739405685070168100) (lf 16577847527) (lf 16577847527)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 918820090991149084) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 1130533259983028262) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 1071946878650286116) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1080976068271767592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 1108015258960576620) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735727) (lf 9076861034940148318264) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 109955995164712) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 9298059833138968330294) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403)) (lf 16577880279)) (node (node (lf 14832345229) (lf 1008918479804039244) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 7305649325995941199894) (lf 1892547) (lf 1892547)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 10603528222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1130511270958104632) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930661) (lf 1071953479478394918) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879364) (lf 6125057697579801018376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657386792662138960) (lf 9076861042636729712710) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966046916740) (lf 1135014320159031342) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813353) (lf 139651667968076) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 1062926485121794060) (lf 15101305037) (lf 15101305037)) (lf 16577798361)) (node (node (lf 15033680028) (lf 10603446288) (lf 15033680028) (lf 15033680028)) (node (lf 1613893) (lf 137998105182220) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 828744800177422358) (lf 7852564549) (lf 7852564549)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 9298167906335885885470) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 1130534361507938372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1062950678941237304) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 109962840309806) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 118759068073992) (lf 135804116164807) (lf 135804116164807)) (lf 16443662515)) (node (node (lf 118209782210711) (lf 13690830915) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 8855355999663247949896) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 828759097989333006) (lf 15101321375) (lf 15101321375)) (lf 2089211)) (node (node (lf 55528894341157) (lf 95663149137936) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1130531059751780372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 8560036937906308562980) (lf 7986815079) (lf 7986815079)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1135007169977434152) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 138004682096720) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 129756869034092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745353871) (lf 139651063988240) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 118756383260680) (lf 761939) (lf 761939)) (lf 16980549861)) (node (node (lf 237595) (lf 16912449571) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 137997836312584) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 8560027921910960783380) (lf 15101305049) (lf 15101305049)) (lf 14093884496544902398014)) (node (node (lf 88859811120685952419553314) (lf 17046683664) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 137999715794980) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8707691955289546227748) (lf 16577781927) (lf 16577781927)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 100066027552796) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 138001864065092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 1062968270321975332) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135024762163740712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 6789032397843495747592) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 118760409792580) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 13086916648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 8707601870102859120652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114783927)) (node (node (lf 10551816850382935736334) (lf 123158389325908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 138003205914632) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 8707601875600417259542) (lf 1925283) (lf 1925283)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059428) (lf 95668115193886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 1130531062167699512) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 8560118003799113007142) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 972867688592605192) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 135254426697808) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691175955) (lf 1008913530995081268) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 16912449620) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 6051207674188580175886) (lf 14832738461) (lf 14832738461)) (lf 2007225)) (node (node (lf 1835164) (lf 112155286634512) (lf 1835164) (lf 1835164)) (node (lf 46734412128261) (lf 1130533258238197772) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1062931982679932950) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 918828887084204072) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 118760543928347) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 118760410579012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25839664226311) (lf 10939072528) (lf 25839664226311) (lf 25839664226311)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 7305739390291907379208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9224480056519836713138)) (node (node (lf 963870386419851410) (lf 14362001443) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 9371954905720602493000) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 828740402130911246) (lf 2089183) (lf 2089183)) (lf 68727329366077)) (node (node (lf 99517413499013) (lf 1144013269854748688) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 1130504671606538262) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 891809494249029668) (lf 7449927719) (lf 7449927719)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 97318524510375) (lf 14362001448) (lf 97318524510375) (lf 97318524510375)) (node (lf 122059348295822) (lf 138004280311912) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826572574823) (lf 1108015262517346412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361898505) (lf 13087506460) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 9298167918430513791028) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 1062968268442927112) (lf 778267) (lf 778267)) (lf 1135041812513980596)) (node (node (lf 1286299) (lf 17046683683) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 118759068172308) (lf 876645) (lf 876645)) (lf 9408965512754617893054)) (node (node (lf 100617059360903) (lf 112155823800336) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1130534359360454692) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 8560172045895129923620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 139646433132560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101424440460528091144) (lf 1130504672680280102) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282160193960214593576) (lf 8560181053094384680996) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015240155279) (lf 918844280247222312) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395977) (lf 1130534363923857512) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 972886383511781432) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1225023080250834952) (lf 13087522846) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 6789041407241773760524) (lf 1810635) (lf 1810635)) (lf 69826975162455)) (node (node (lf 10478164980977407000588) (lf 109964249694280) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1062930883168305172) (lf 1892581) (lf 1892581)) (lf 2072801))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 117658213859356) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296242312) (lf 138004279984232) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 16107577518) (lf 98967589650476) (lf 16107577518) (lf 16107577518)) (node (lf 7718232147) (lf 972858892499451912) (lf 7718232147) (lf 7718232147)) (node (lf 1974385) (lf 9076861041537218084932) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 13087637548) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 96766419140620) (lf 6510321693) (lf 6510321693)) (lf 9372058511608756486326)) (node (node (lf 12819095703) (lf 1144031966183538774) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 1130537656016338952) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 8560036930209727168534) (lf 7315726437) (lf 7315726437)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 112160789856286) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 107762542051396) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1044926379995037734) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 747672310303211528) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 1108019663248212084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838921751) (lf 12214362166) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 139652339056726) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 7305649321597894688782) (lf 8523620447) (lf 8523620447)) (lf 15638143161)) (node (node (lf 1351843) (lf 918828887084204048) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 137998239399950) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9076861016248450646038) (lf 15906676901) (lf 15906676901)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 819754091852234792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1130534361642156102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 14496956496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448981879765196806) (lf 109964249595920) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 9298167915131978907694) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 882780299124572168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329169461)) (node (node (lf 3825393673) (lf 15033720928) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 8855401037858544992332) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 675621313334919188) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980549869)) (node (node (lf 1026919682631049378) (lf 13422362640) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 1130533258909286422) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 1098975077108449316) (lf 16577798375) (lf 16577798375)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1144046255204073488) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 138003206160422) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 118758262308900) (lf 16175145189) (lf 16175145189))) (node (node (lf 109960357789828) (lf 3342697) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971407) (lf 1144024264971190312) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 1130537662727225452) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 1044953873154637880) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 1144001175226966046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 7527172402059630149686) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 792723703766220812) (lf 2056415) (lf 2056415)) (lf 13798732086116386390070)) (node (node (lf 12684861589) (lf 1144024269602144328) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 882780298318929928) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 9076861015148939018260) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 138005085290612) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722712109) (lf 118759068319782) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 1089988771729391762) (lf 972859992011096072) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722695761) (lf 1044953874094161990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810733704834072708) (lf 11677491246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 972878683977482252) (lf 8389369933) (lf 8389369933)) (lf 2023657)) (node (node (lf 8191210140077751713934) (lf 1144052852273938499) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 138000521592844) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 96767090229270) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 131951999451166) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 138003206406212) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 101166881570872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 9372080991117006307372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 882802293115224072) (lf 135804250415303) (lf 135804250415303)) (lf 7986913395)) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 138554572243056) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 8707601871202370748430) (lf 8523603999) (lf 8523603999)) (lf 1040507)) (node (node (lf 1351717) (lf 1144008871808172048) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1130511268542185492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 7305658340891777351716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 12214255656) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 16846094416) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 134152230699088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 123156241842192) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 891787498379329544) (lf 15101272265) (lf 15101272265)) (lf 16980549875)) (node (node (lf 153935386165268) (lf 16107462768) (lf 153935386165268) (lf 153935386165268)) (node (lf 9224227824150015983770) (lf 9298167937122211463254) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 7231862348601457147924) (lf 193520556802128) (lf 193520556802128)) (lf 69826975227999)) (node (node (lf 1368103) (lf 15033171984) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 138000521789476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 828752496758816804) (lf 16040911047) (lf 16040911047)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 94568469331996) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 1130534359494672422) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1098968476817162276) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1135019264605519912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843385361) (lf 1130538762238869612) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 891820483728162884) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 109964249595944) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1008906378532257846) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 738667310071709708) (lf 1728667) (lf 1728667)) (lf 16577880247)) (node (node (lf 14832607389) (lf 1080976073842098252) (lf 14832607389) (lf 14832607389)) (node (lf 8523341855) (lf 137997836746760) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 738672807629848598) (lf 1892515) (lf 1892515)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 918821190502776862) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 1130512370469748792) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 1107982276497424422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 12544200348022960848916) (lf 792723703497785352) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792527921232) (lf 127557845188688) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98966516703364) (lf 12080021539) (lf 98966516703364) (lf 98966516703364)) (node (lf 3825655861) (lf 14362001492) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1062968268711362572) (lf 16980386013) (lf 16980386013)) (lf 16577667257)) (node (node (lf 15033680028) (lf 100059182333968) (lf 15033680028) (lf 15033680028)) (node (lf 46734412161093) (lf 118757658820620) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 972878684648570902) (lf 7852564517) (lf 7852564517)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 9298239963929923944478) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 1130537660042870852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 1107986675215024184) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17043571204107) (lf 3473791) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517816152213) (lf 112161863598126) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1044931879700856840) (lf 118211661586583) (lf 118211661586583)) (lf 16577880275)) (node (node (lf 118209782145159) (lf 13691805772) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 9298077857433082495048) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 96766553358350) (lf 1827031) (lf 1827031)) (lf 2056435)) (node (node (lf 88255274378863047984037892) (lf 1135002771930857488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1130533258775068692) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8707610890496253411364) (lf 7047274567) (lf 7047274567)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 13422362664) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14966907023) (lf 138005084799056) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 130856380661870) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 1044909887320621064) (lf 761931) (lf 761931)) (lf 16980549813)) (node (node (lf 253979) (lf 16912769148) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 16844980251) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 8707601874500905631764) (lf 1843421) (lf 1843421)) (lf 14093884496544365527102)) (node (node (lf 88859811084653856798556166) (lf 918844280247222288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 138003206144036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 7305793448880598712356) (lf 15503777959) (lf 15503777959)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 7379517370382741323804) (lf 57728185999369) (lf 57728185999369)) (node (lf 972888033719779464) (lf 138001998282822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 1071975469576732708) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 1135030259721961512) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 630578719991365640) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203773452463) (lf 1044942872669454404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 131954482479144) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 13422461000) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 8781388846397831544844) (lf 1810525) (lf 1810525)) (lf 16577781975)) (node (node (lf 10551960965571011592206) (lf 131954482479188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 1044920334828765192) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 792724803948953622) (lf 1990851) (lf 1990851)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 98966650126366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 1130533261190987832) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429613) (lf 8707691956389057855526) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 9371846803936382615596) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 1108015258624950352) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 1135006070465912884) (lf 5838659603) (lf 5838659603)) (node (lf 12416630964) (lf 17046683732) (lf 12416630964) (lf 12416630964)) (node (lf 16980353181) (lf 6125057700878335901710) (lf 16980353181) (lf 16980353181)) (lf 16443449529)) (node (node (lf 303139) (lf 5637472272) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 1130537656284774412) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1107967979624726550) (lf 15638241477) (lf 15638241477)) (lf 3440913))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 6936768500368374268044) (lf 1080958476085461032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 118760544624710) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1044942877501489220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25840603766799) (lf 107214061027344) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 131953073193006) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 828737103596027912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007157)) (node (node (lf 963870385950048390) (lf 14362632278) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 9372026963314640552008) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 972878684111699982) (lf 1826975) (lf 1826975)) (lf 14020088513050675347548)) (node (node (lf 125906229502117) (lf 12214255632) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1130511268676403222) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 96768029753380) (lf 7986798663) (lf 7986798663)) (lf 3408159))) (node (node (node (lf 1140924423) (lf 3195235) (lf 1140924423) (lf 1140924423)) (node (lf 131403519221931) (lf 15033172008) (lf 131403519221931) (lf 131403519221931)) (node (lf 130855441318030) (lf 138004548747372) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856897071) (lf 7305793459875714990136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 44531361882121) (lf 1144021518205829148) (lf 44531361882121) (lf 44531361882121)) (node (lf 65425170161703) (lf 109963377180726) (lf 65425170161703) (lf 65425170161703)) (node (lf 680011) (lf 8707908112678497615880) (lf 680011) (lf 680011)) (lf 2023543)) (node (node (lf 1302683) (lf 17046986878) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 1130484879457419272) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1044931880506163220) (lf 942181) (lf 942181)) (lf 2089213)) (node (node (lf 127005875364007) (lf 1080976068271767568) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1130537657895387172) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040680) (lf 8707745998485074772004) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375405))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 1008923970718318608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 1130511269750145062) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145191) (lf 8707755005684329529380) (lf 16175145191) (lf 16175145191))) (node (node (lf 9195012228) (lf 3178857) (lf 9195012228) (lf 9195012228)) (node (lf 131404458762415) (lf 109956800512040) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 1130537662458789992) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 8560181064089500958776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 131953610063926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (lf 69826975162423)) (node (node (lf 10478164998020038606868) (lf 963880284506996808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1135011022027194524) (lf 1130494775062216712) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1925349) (lf 1044953870738718740) (lf 1925349) (lf 1925349)) (lf 1974497))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 123155772080156) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 138004548419692) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 828759099599945766) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582155) (lf 3539313) (lf 24740152582155) (lf 24740152582155)) (node (lf 16107577516) (lf 100067101294636) (lf 16107577516) (lf 16107577516)) (node (lf 16309215443) (lf 6124994647185017716744) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 118760544010310) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 1080958476085461027) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 118759068106764) (lf 6241820749) (lf 6241820749)) (lf 2023669)) (node (node (lf 14966579351) (lf 1135030259721961539) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 1130538755527983112) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8707610882799672016918) (lf 7852597349) (lf 7852597349)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 10603888670) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 138001863278660) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 1044953871946678310) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 9298167914032467279916) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 972868788104249352) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177905) (lf 9076861061328427384936) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832447049751) (lf 1135007169977540662) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 131956428636256) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 738668409583337486) (lf 6510338079) (lf 6510338079)) (lf 1108019664322756792)) (node (node (lf 1368227) (lf 94563637493776) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1130531059349127182) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 792724804888477732) (lf 16443547845) (lf 16443547845)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 12080021544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1130537660177088582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 127555160834128) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 112163272884240) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 972885280778911752) (lf 123709622509769) (lf 123709622509769)) (lf 64328208916533)) (node (node (lf 3825377289) (lf 15033172035) (lf 3825377289) (lf 3825377289)) (node (lf 1400987) (lf 9298167931624653324364) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 972859992816402452) (lf 193520556818524) (lf 193520556818524)) (lf 139104664527037)) (node (node (lf 1026915284114751620) (lf 13690830864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 747687708499165220) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1107982276363206692) (lf 15638257863) (lf 15638257863)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1144052852273938448) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1044926383417786406) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 1044925280483409956) (lf 15638241481) (lf 15638241481))) (node (node (lf 13422895238) (lf 3359083) (lf 13422895238) (lf 13422895238)) (node (lf 131403384938639) (lf 112155823800360) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 1108015258624950299) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 1071975470918910008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 94560953106467) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 8265042165009354391606) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 6789140486433576091660) (lf 1826971) (lf 1826971)) (lf 13798700558169410289718)) (node (node (lf 14832345237) (lf 112163272949836) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 1130511267736879112) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 792723704437309462) (lf 1925351) (lf 1925351)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 918820091528314908) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 135251742343195) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 1044931881714122790) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143965709) (lf 3162487) (lf 42333143965709) (lf 42333143965709)) (node (lf 7717937171) (lf 112161729380396) (lf 7717937171) (lf 7717937171)) (node (lf 64327135158341) (lf 8707538817509052563464) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662171752) (lf 1062968272603676742) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771907383428) (lf 13087653934) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 972885281047347212) (lf 6241755165) (lf 6241755165)) (lf 2023641)) (node (node (lf 15100797085) (lf 1144052856904466556) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 1130504670935449612) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 118759068188694) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 138549069316126) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1130531062973005892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 118759605272632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707914) (lf 3383707) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 891809492369981448) (lf 119311441649815) (lf 119311441649815)) (lf 7986896979)) (node (node (lf 100615985488007) (lf 13690830883) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 139654083887216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 8781388847497343172622) (lf 15101321431) (lf 15101321431)) (lf 1007723)) (node (node (lf 29140078370853) (lf 810743593928343568) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 137998642053140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 747687703466000420) (lf 1892455) (lf 1892455)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 900819985864507432) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 138004279394384) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 135251742343248) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671480967) (lf 123151745310736) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 12080283700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 972886380290555912) (lf 123159866687688) (lf 123159866687688)) (lf 16443662517)) (node (node (lf 153935386165256) (lf 16107044931) (lf 153935386165256) (lf 153935386165256)) (node (lf 4094074925) (lf 9372081019704308629600) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 738671708118220820) (lf 15101321433) (lf 15101321433)) (lf 69826975227967)) (node (node (lf 30239724216359) (lf 16107044880) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1130504672546062372) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 972878685588095012) (lf 16040911015) (lf 16040911015)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 95667980976156) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1130538757541249062) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1107975676206120996) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033271307) (lf 3162479) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 1144026463994478632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 1130537662861443182) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 972886384317087812) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 112155286634531) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9298167919530025418806) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 972867688861040652) (lf 2056395) (lf 2056395)) (lf 17114783975)) (node (node (lf 8117414155484147122316) (lf 1144026468625399884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 118756382826504) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 972867689532129302) (lf 1990891) (lf 1990891)) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1080950779504033822) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 138001057972280) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 828753596270444582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000833945388945089052676) (lf 3342711) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 6789140484234552836104) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107241) (lf 129756868477008) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 15033172052) (lf 3825655849) (lf 3825655849)) (node (lf 15101304989) (lf 8707908114877520871436) (lf 15101304989) (lf 15101304989)) (lf 2007273)) (node (node (lf 15033680028) (lf 327696) (lf 15033680028) (lf 15033680028)) (node (lf 55530505183301) (lf 138003205947404) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 118757322784790) (lf 6778560549) (lf 6778560549)) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 11543085096) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1130538759554515012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 891820490170613828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25839664226315) (lf 3506559) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573477) (lf 11677630510) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 1062946278210371592) (lf 135804116164759) (lf 135804116164759)) (lf 16577880243)) (node (node (lf 819742003734659206) (lf 1335380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 1080973869248577608) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 118759068123150) (lf 17114587351) (lf 17114587351)) (lf 2056427)) (node (node (lf 88255274414891845003001860) (lf 12080021520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 1130534358286712852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 828759099465728036) (lf 7047274535) (lf 7047274535)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 13690830888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 138005219033168) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574827) (lf 134154915545204) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 1062924286098538504) (lf 778323) (lf 778323)) (lf 16443547829)) (node (node (lf 221203) (lf 16912449603) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 138004682096667) (lf 8389107757) (lf 8389107757)) (node (lf 1843417) (lf 972868788909555732) (lf 1843417) (lf 1843417)) (lf 115457101795695841518534718)) (node (node (lf 88859811120682653817520134) (lf 109956800512016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 1044925283906158628) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 882795692287361060) (lf 1908841) (lf 1908841)) (lf 3375401)))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 10920724715757726105608) (lf 109961632350236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044945627757707400) (lf 16845766736) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 11879694508) (lf 1135039055815114792) (lf 11879694508) (lf 11879694508)) (node (lf 1728595) (lf 792711608869699592) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1062957271447371844) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704425491) (lf 11543085091) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 117661166649416) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 792724803277864972) (lf 6510321749) (lf 6510321749)) (lf 16577781943)) (node (node (lf 10551960982613777399830) (lf 139651063988308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 1130531058946473992) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 6789149499130388987926) (lf 1990819) (lf 1990819)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 7527082316872943042590) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162635) (lf 1130537659237564472) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 8781478932684030279718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 3375485) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 918828887621337132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 792724803009429512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192074417) (lf 1062977069904658536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 1144013269854871604) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 123159664394326) (lf 516157) (lf 516157)) (node (lf 1135030266232406172) (lf 792723703900438542) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 1908953)) (node (node (lf 319523) (lf 117653515862032) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1130538755796418572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1044953870872936470) (lf 15638241445) (lf 15638241445)) (lf 3457297))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 1135001672419213352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 138003206422598) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 108863462965318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 1335312) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 138550143057966) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 972878683709046792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329415253)) (node (node (lf 963870386419851398) (lf 14362001475) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 1008918473160163404) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 118756785913870) (lf 17114587295) (lf 17114587295)) (lf 14020088513050675216444)) (node (node (lf 125905692565637) (lf 900819985864507408) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 137998776270870) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 118759068303396) (lf 7986798631) (lf 7986798631)) (lf 3440927))) (node (node (node (lf 2751602697) (lf 3228003) (lf 2751602697) (lf 2751602697)) (node (lf 105015240155303) (lf 16107044904) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783528078) (lf 138005085618292) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826572574767) (lf 882806687403638840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1224988445433233416) (lf 10603487262) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 9076861008551869251592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69826975260759)) (node (node (lf 1269907) (lf 17046683715) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 1130485978969063432) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 828743700665794580) (lf 827459) (lf 827459)) (lf 2089201)) (node (node (lf 127005338427527) (lf 1135019264605519888) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 1130538757407031332) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8781532974780047196196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p30597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c1898254a063062c0d84fdf8bce0eb42068fdea05f133c7e2502d85023d5a7fec0591f39117e1d282ff0bba40547fe883488b7117c22d851aa057155428d46878bb21a1a814ce13204f17647cd43218e22168218dc31b06420db2810c1671ade068c7e24e0fa042383a204c4090c25409641088b690fb22f443e8582848f19a43368767048d408e43588b49057071c10347958f2a20aa457c8bb115d408639f8e0ca03f20c47ce42458086062c04d82450191403e2de900ea03b06fc02b8fa18bbe3e8280dc317040d406625d82f302b9403e1d5900ea02f08c41b64f8b9f16209a807c04b201d40560df85e103ed404e2f48f58a023230c4378564a01f104c1e8500d80523e1a805c1a31a8d402641a8ffd03e9401e0c5804301a13fb67f687f4a00b13447ff425584aa09141b65003831606ea800c0d700113ffe0b28d949ffb21ac3f94fbb9f7620927fdc5970d453fde12b8ff69ff3132c3008e110b52095c6fb8ff788c20332265c5a50c01131e26584c70a353fd67f786009fe718047f8cf9b1fdf3ddc4434f7d831604ba271c3ad08163df2270c4e10a12138a770c3ab1dc13e9e021818b1f4d0bc617f82f09fdb208444685fc9fd70fbc20386010b5237da7f4c02b004e34522eec5dd097a0f62196c86b0f4d0cae195835906593f9e01d8fb49edb06f47b642f1837e0bc27f2c03f1fc701ac0464fe1837e0bdc10981f71f12180a3dac8b10f693f7e26783ec9fbb003c00581569fb7002c0ac42f18bae017c0fb42ed85e20d4c1764fd98aaa0f6c26d4f1380ee3c4a7ebcaf706ee2a920afc03b010e0054066415b82be005c0ad470d8ba6169c36685fb110e22ec457870c9fab071402281e28ce710bc23d466f8ce6161c3374fd38e9614b405884570c7e08fc4638803914a200a7e8c5d50c013f3e4178f9c9f9b186c3514fcb813203227e4c39706493f1e2cf80229f8b043c0ac4fc38b0a161c351484b8f82114c411884a9f833ae475a86a71d6d3b7e13b874d1dbd3efe410888c9f7b170c7814fbb917620bc7cd41d5837a00c411b81d49f73043c0994fb7813203d27dac09901993ece77c836d0dae0afa735ce691cd61a9c73342098be6082246cc8d9103f0d3c411881e9f6312a42ac84da9f5f0c147d6c8d3102722e44094fab8756172c1e94fa984be099c11580ca9f4f026406548a9917a22a27d2c1c90456008a7d1c7790d453e1e02c8f869f430bdc0fb4f9f803216827cec5e11f370e941eb4f99874a018c1ec48ab913622aa7cbc2b306d93e56025812e9f27071c2f785a09f2321ec3d14f8f822e131c2564f8d8aa211ea7b5c0651ed53e2e45e87a49f1321ec443484d9eee21327c3c3a507ae021441788bb0f453e1620183f717253e0e2598f81918a215645c88549db71d2c76d4f7f875610547bec04107a123062d087550daa146a3cdc8c10f3621bc2b34f7b8a461d727bcc3a3077d3dde45d882e9eeb0bdc5374f73837a07527b8c06701111d763a5875c8da31d543684f6f874616a41fe83be848f091c1b646d18da2146a7b6c2c50b5600d40eb4f6b8452027407a40d1821e04ba067c0cf001a034227ac175071a04fc0cf445786ee18fc3b0445388a613d422b4f698a5a18d476d413589861e743ef41318262003c09a4091838a00fc2e482e103d1023e048800b011d3d9e02583cc8f2300243c8878e9ecb15a43ba8f639da221b27b0c8710f9322e43e44f5f873e1dea7aec5bd07953d6e2d581d49eb3071c18a82069eaf071c2f482049eab1c3c2be86009ea7068c0ac811708e211d428d8f51837214dc0d84f4f85760db27a6c2b3064d3d260d18f4901e93d2e02581329e9300740ac4f479176221a7a2c10f02b91dee3a9877a9e870eac0e2804d004522b62e1845d07a5225e45d88968f2b1e544564f418fd2222279fc5cb009a0f3a79ec86b10553cee0c7851a9e73068c0ab801d01e91fa645e87e89e6f04441b647ed85ca04ca3ccc7990fd902860c080a09e6b09fc13d836c9e6714cc790c42f08c91f6e79087da9e6319d414b4f2f8b8a19b2796c753041217bc2f9877a9e5717cc1034f29822a055a793c10f02ad3c96217847e9e4703cc14b4f21919e21b278fcf0b0ad13c760e385f504113c6e3c0877d16913c66313823a8f5f22c43d74f178b5216bc35a48959162225278ac8bd104d3c4e2fa82069e23225445888289e1f21b442cc8cf10b13c363e8886e8fff230c3ff4f0b9dae21ba42fc87710bd1e763ce885c8faf160c3eb88249e13001c00085a9077e1804783c827117a2222782c07f19693c0e30d866a9147228c3584f01901a22e44624eff84520a4a466c7a11191228e46688cf11391e7e3cf88a29ddb0dd47764efd9da222fa77dc36105353be60e481cb06d93bde11482629deb1d441c186670ed13b8e3a58ee29de71e7c3df81008fa3230c3e8480b9186202a778c3af0762146a777c4a109853b6676c86b49ddb14c431b87609dd70acc774c22906f60db2773c1730a62061a772c2a504c53b8e298875e9dc3171c1e8487b91761fba3c6c78d10f6160a76fc77511aa201e45288069dbb09dc44e8805919e201276dc6b10ec23b6644f8ed79186230276ac8cf0fb53b4e46b87e390ee1f8a768c8cf11993b3e2c188870faf22ec43d47a18f421f5a2b6c7d111861eea2b5c56d09e215aa766c43508f1) (ReplayFast.packedGroup 6 0x35be020841a87b317541ec8f471fa106563a181949a2b0e5c7754195832a0fbc40ec08f05b9065670781951bda084c68a8e010baa3fca0cace0f1c020b746e78069032a0fbc1f990571bed0f4643b881c832b373c0ca82dd1e5635ba0cacdcf07a206523b3c041010d06566f68e0d02c6365470082dd1bba1d9c0478df709d60652417c06910a51fd641087f48afb084c2be47ef873a06e21ecc1bf074a1fbc41781f720320f62795c069207d385601e8f709c2710cc2344e1186160db268ac2dd1c1e168c2d48f7e97e710bc2344bf180ca0222413cf890bfd1d9e02084151ee115ce0ae800f010d14fe2ab8f5e8783084c3eb83bf9f121802123c1c706463caa0cac2dd00ce021c00780132072345401b8e0f0b5217541d28bf317e205640ae8399034e0c647098831106a22f4435882711160efc1e085fb0876113425886a51c2238542e082470b2e187c30e8f8f06da146c3b38573032a14fa709c1c72046409c10285ef1c253d567f885fe9ea73fbc2ff4cb98a22139216ece0d1972383c16e821d0e8637b27a2c1c7062e17cc1014f138272038270bc55d111b10bc23c4207838e081c102830b1e69214e0e3901a85bb0b741e8c7431c190b7665c8e0f05ba10046fb83ab1c1a0fec70083ef10a6012c1e8858520a23654267906e90a7415465c47f390de1e9e46188528f1f0eac82f42dd85ba3832265c6d10a36045c25643d784ae0a9a16ecddd1972383c5f98bf107ae0b7425d84c9099a133c70b8d9500aa05946f684cb1eaa373c0e380770bea3c4c102830b06220a040b08f35035a35bc0c681b089970bcc17f90491b9d0b761eb8cb91fd241b47f483d71972383c5f98bf105ba365403a87a71ffa385c2e984cb1ade00a40428f531a8e1cf470a85a70c02221c45d87ef0f1e17d42f68dcf1c2606fc13781f48f1f132c6b78075075a0fb47ac8dcf037e383c2038feb1bee222444383a30b5222f445d88270f1e1fbc1e081f5023e4002265c0751c1e3d1417983151b9e06fc26581f68f530df40dd47a787ae0b746ca8075075a383c3d487a71ff220844358dcf111a1fcc0df85d703ee0bcc0ae800f0c023fac2d185a907a237da7ffc3a307810b767f48e0f05ba373c2eb8ffd1c2e0bc4265c7f51042223426586009ffb1cd47f442dd99723fa41eb8ddd17e62fc40e380770bea3c4c102816106163cd46b7818d05ba04c27fcc7a9104222347f483d7075a383c0e380770bea0fb478983171ff13fa665c8ded1fd2014402a80531b2a40846a34fe99bda414c1eb80751fd241fc65c4fe987ae0eb46ee8cb91c1e1ea47f4882100a2015c02a8053111a373c6ca8d470bea0a041f682091ff3385c2e98fea9fd30f5c1d68ddd1c1e1ea43d3882110d622343f98fff00ea3fa470b85d30fae3fac6e785f507d93fa670785f120c23fac2e885d71c263f3c6e7457f837e07da2bec1bf0bae40d21ebccb91c1e38041d285d500b215f41eb84bb200a0f62265c5a71ff10f5e7008cb900b215fc6ca90091b9e412c1eb8cb900b2056c7fe883510d6222c2658fe920153ff67fe8cb88997383c7e885a91bee011c26543d79c1e17541d282f307ae4052825d0791c014026700857d0afe36546ee81c7062a01cc7ac82010bde0a0423e457f8afe385c700857d197201641d28e0f0bba401641a886b111641a47fcc73d1c293f3e1418208916b06fc813826f201115fe70087350afb32e402c8e0f1bda15f46e7857f1b2a22d426884bb1c2e0bdc7aa48b59972016483b8ded0afa373c2bf8d951972016470785d51bba059c6b788b5002a002c0368d471f9e3fa47a38ff8916b016483e457f9972016470785d5074a412c1ebc7f510420f5a2becded1972016470785d5074a37740e3907509760f6441a882f10d622ec44588b50f46401470b8fd10afa15fc3878d9505e601cc100828102ce351c83d8d6ea00b32e483a90051bd941d66f68cb900b2414c039907510421ea483fc1671ade41f67e281a31a8e41ee8038fe99a2a3fa4814c0f701090f5e41b83d6841301cc0e383230411408e141902889970eac70785d51fa2132c2d190231c2141e665c805920ef1ea44109075906e383c839c5d51f353d562eb81bf03ee1fd4410888d116e3d52835c1c720d541c60758022a0df01d41f6506d80ae41b40e38dce90bb13fc42e88b910cd41b602b80551b9e3654835c3151e253ffe7ff8cb8a023404442950698b4e3f42833c5d51fe1406e2f9901aa0cb3c1c7e84fbf8f523efc2ff50638d423d7a7efc0751fbd11d623a851aa0c30eb403a84d907d9417e02583d0a04b084402b85df20493d962a28f64912722f44494481885e146a23ec47d0a16120282ec5b309621baa82dc19902b11ec645d87b0913322c444c5055a0aa37b282cc1a302b1415e0208088a0ab059c6b74817919e205c1a750539b2a41466f6816519713dfe7bf8df6a09f031c097503da07a409a826c5791f35412e17a9014a093071c7895047807a0222812c7d70d9a1c3c81287f4a08b1c8419550438e421382820c3ab07a140fe01e8086a07b038c3da8832a077144428584daa03f209c45e8063203d40e601d8086a06f00ec044503585ea07da819c47b0a22136a811c46107a515fe2bf857d0af212f42ee82f9106a408c3874fa185ba0b441b647d7837e3e82189c6150c890c3e30a87d684ab)) (q (ReplayFast.packedGroup 6 0x41b406f906902730384072809504d209bc68d8d1d0d760a92001c3ef1c0a37346fa85d700b63c4c2d48deb000603e46898f8f20ee364c443813910f607e4134826f054a1b04704400387de37347028df51b36364c503800282730bfc39a8e0a800716a402d85d70272344c83b8889110e3c543d880e501c209a4001829f1ede095c2228e06940f06640dc85610282281a09cc05b1efe04e47dd4d9b9bea373402d81bf1c0a019c7c7905b1a25038e1f78041082a374470c8e03204a016c7b688331eee021c3da8887002a41a470d8ff71a2e03e404a80e304d209bc15286bb1c3935b66fe8dff0543095c35d82a09a0f36446cd8f6f04ae10ec0af40df9e2a016c0df819902b2056c7e2810705e607e406f87911ada344401b8d069adb3eac0178d6ca0f31b041524fbb8746016c0df8fba940f13b45035077a0d217ec7038ff38d4a0f5a7bfc0951efe3eaa789c5a90426180444488871e2a3c4c7d5806720723fca83ac067010d41be7be8d72a0db019c81c8d19012a03840cc81591f8a041c6b9802f0f2d41a62d286ad0bf53fbe2e183d29e27016c43d8f770afa3db46c94d97811e0fbc0ca806b0816365c69e8dd31b9640e46858fef01f202547d580331e2620a42b087af016e40560c181ba9e27372c6858fef2029365e047840f1a9206fc047840b00d6103c0ca805b1c3237e41d190391a2e03e404a8fab0066416c4128d970f623c4c004505b874602547d58033104a1ec400480e1020e416a831c4151be941862078dde9ea73e6c3558f52a0bf103c6a44ff58baa3e6c2d48ff4a0af16a4300505588761114066905384ae386a7f9cd131a1634447b685a91eee221c7e84fbb812a00cc7f947b38f66038a687cdf11a1e3eec6f450519bc237647dd8d0ca09b169c3004fab80663eaa825c5b31ffd40d63a18ddea05b15741cc81aca04f1a5423e50258bae1784702502380823f8a810c2b50235406e15c811a9ddb3bb46eb4ff39fe63eaa7ddc0331f5617547dd501980d2233a684cd091b32364c6c885d500ba00cc7dd8faaa02b00cc7d5849b0c0b214441445798c0a15e43015013910e17ea805c5c317e540262af81aca00b10cc0505001888e3de23d9c7b30f6a3c54419904d1ef13ff62dc86b70c253fe607c8d0c9fe700244124f7f9efe03827f8c05d1eda20cc3da80e1012a34327f7cd0b088e372a7f5cf071fc13fa67f085a9006e222478a8ffe9fc316a42ff4fd38bda0fb27d5c4471edd3cae7958f6c9ed3170c1e74f5b805e1e427a4c5090a2211ea79cc5bd20813cb617987249e5720dc3fa81f49ddb37841098dc6919f0a0c461c5ef040922f628088b29177154433948b98bea0fb245ac5e707d922ce282847a916314942b344cb9de2132a452c5d71fc1226e3a58f68911f010c79543c18bae0f02442c5d91169220e1bb8fd2910301347d5487f80da3ce243bc06d1e9121d60e38f2c90d70194043486785ee409222fc06308bd17761d285dc90cb06f47ad44578e96115a0c3c173030d066e0ba819a834305d40d047638e961d8a0ecc1bd03b1075e0de81d6831305cc0c4418582e606121dec3a30779067e0ba819e833b05d40ce41f9837e07e20fac1bf03e907ce0df81f28ee31d343b847778e9a1dda3b9c74d0ee5208e3a58eec8ebf1d2c3af47618e961d823bac74d0ee91f9641187e48fb3208c3ec47cd90461f323e0c8230f81212643b8874904321dc42447cb90ee1f2a3cbc8210f2d1ede41087b68f8721ac3e1479390d61e4a41ac86b1069211e45288469077229441d47fb914a1fea3dfc8a50f7d20e645c8838901b22e440647f991721fe240cc8c310311e2e461878a821b230c08648459186211230cc8cf0c31206e467881a901f233c40742b191360ac2431c89b1165214645888508f5b22f43d6480991762022004c8bb0011186644786188b0722142c148419106160a41fc8810b0520f643f858289ff219c27f481b90c613fa40cc86509fd10b641f842c901320f421647c3908210b21a7c81b069d1e2e40c834e85632024158410d8f860432004c78b00111e4e3c980088f2f1e5c0044f9d80ba409a7c7c067207116c6031901483ab16c40ea4f6d80c63e727b3c2191ed93d761d58f66915b0eac4564f5987563d7279fc0731eb1046e0bf811a8db71d5436d4233839208ca102c1c70409080e0e38202832f05ec0cb41eb838a07aa0f4c1c503d107960e281e483cf07140f34201838e08021e6c3ab07990f4e1d583d28c4b1d5c31243ed875a0fb215fc1cb057d12b61d884ac83c707140f141ad82fa06b23b4c7510ed13b8e1bc8ee2879f0eac1e743cb87560f2a123c073048d3c762ad90629deb17c48304e0f80e6404a706c06f2059380603b8f1c9b2b0eac79f4d478a723bd240ec05d00c634f216ec36106b60c9a0cac2dd1b2a019c0438e0f103a38340ca82dd0bee0104275841a832b3834700819500ba351c16e8d9500ce068c043800f02b13dfe3d888249c1b0b7440e840f1c1907de2eb81bf077e07da7afc2c1030604c2133c069038e0a04102426184c20d541334eeb8a0a11fa6fbc6950d95365616e8e0d1dd60b747068d9500c237dc70048698d4e17ea1e8c4ff069e0f444344f478082102c0464f2b831604b400e80c89dd706546fbc40f011d37b630d86689bbb06640dc4dcf80d2021a0cac1951c19) (ReplayFast.packedGroup 6 0x22c67f807f004e32546488215043a086c7248e931cf638946cd801700ee01cc0378eb31b8a35840b080951f3a363441882df0f5a078c0968235030602d26cdcd9b040e16140f481e7059e090c79a836d062208026cdc24f05b6078a6ccc5f50409365e121836c84b3022c67f82591c4a086c10b8ec71b273a4c2c3c7451d8509660458cff1b263a4c12c8e49042a161a6c9c08b19fe08742c3ce7b1d8e09444164259992a324473d825904a2079c7ea85850b0e0b3c1038f35002a080c119831106d9096616d82589b2300e41f981d71e823f42133c267111135d61598397065135ce28084de9ae316140f3482d8b7e079a3ccc82d0f32075a045c08b1cf5096612c81e29adb019481b4d638bd216fc6a8c82b040a07a468a81e69a9b172c0f4457d86b6098a045c57d1c92022c80c8d4d08f9353e2e581e69a9b023c2078ec28afb15f47614d4b84a2079a6a4c411011d15f6442857d1b1a023c20a840f08323a947598ebd1d8e00dc7b688311e2a1fa47b78fab087634e40af8d19846a0944712820f10c922161f7808e8afb15f4759806b1d86103c823457d807a373c724857d011d20de17a81f68afb3b0c20a8ea508323b1c75e808b1ac201742ea83ef1f3620c478a8fab1a7220dc3fa803d207e019c6e2857d1d2622141078e2504a20b7c0f1488580ba17547cd88370fea07d4442826920f23b22133c7e903ad022e032808b0ece3a92045c065010e099c724808f011600fc712820f1d8e106476142679a323a4c04783ef00ca383413382811d8e173c2fa82011a763acc18a8d391b8a01847cd88311e2a3eac75e4d19811634647128d4580ca350e01f80869a3308641058ec71c1a3922045c0651d8634647528041082a022a68ccec310d6023c1f7840f08323acc7638ebd0baa34626a0c235054d34f603287669a77019481c4d19807634e40fc86ab1d92345e73d828920f120461f784071d4a3af43558fe088db175c10a81f485871e943d187e910f6075c7b981f50afe0dbc161822307161e2c408830488cf119c282846c9a03197c36548c38b5241947d547b3851e230a20bc023029203d20fccfeb1f5503961cc83288007023c072800320be3512083c2c10261000e072800300d2023c1f78195010e010401d8d431a0234fc4678d4f020e352c20c8d48820f176435585a9020e3eaa072c00300d2023c0ca81f9083240e407280f91a2d039600181f900d240e42f4820504d2023c20b841907de0654072805d1bf2345c04a844700661eca126c24d1a1f187c3da41f9832a07e404783ef000601a40728d0f082a346268ec567103221ba68cc05d20724142689c46107a534460878f4a9a1f07e46ef46878d56378a0fcc0e507aa000c03488cf08f904262f9820481cb023c343840f01ca042400183ef032a376c03488cf2072382468986ab01f207e2685c2310b413426284851108fd341e2e98de68d0f000c03481950d0e03e481c8d168d0f000c0478195021203943438e028a330c540ad450f8a1e146423d48998b1e19a2419c55d0359207631187b5813608ca072c7b501ca38123dac40f08223862343c06907de103c6ef88cf2072387468b86ab03f33eac22381f8820f3c1c2fd4003800634fc0018dc7011e041c20c80031bbd041e001808f07de1a1c0ca8f6d106e1fd46f0805d020e363c2be90351bad1e462b081b8820f3db441881bf00ba0e940338f8f1ff23fc46868199012a3f140ac8d6b020e3d6a343c08f000641846ed4605873206e22bdc06b010d0a862228f6e83f3181424e41098212103c83141099c06102c6fc4003811e000c20c81091a9104e67b6884d09350426047800308323744047800308320fbc0ca805b02123db441888331e2a1eb43da8851027207e468b803b2072005400b90551efa35c415080370d8a3de42d78e1a854335c401b8f79054e16bc82941f981f2341a09cc08f082e10646fc4109811e000c20880e58832380a06fc42f08c5000e04783ef032a365c0018d3d1a9635246a29025082a20746a185a9203e3eac6808f8f01be34ec443887b1eee15f42ee8d410e6a3542071c39b06d9037e83485fb1fe63532001cd97011e0fbc0ca80e30836000c1d2805d01ca06fc8128f6d01be20c441b80f91e2a1fd409c8dfb1a3200ec7c790391b32005400b82a11c3e095c0af80c90876062c6b9803702123de43c885b301ae388c0fc82f50e7a37c2150c4450b5e3de401b906e827301740728f6d1eee221c419889910623c54812906902720a842d485fb0d4a123c1538f6f04ae00dc6ba857720050a866fe8257054e0a7c35286bb04d217ec6ff857b0d0d04e602e80e51eda3ddc44380f9204a344478987431a1d03966e98dcb0baa16a47cd88311eee3c544438fab20d217ec6858ff31ba9037e001805d07de40947b68831106620dc3d687b510a21fd406f81391bf636646838d190542039409f81f8854309a41378e210542387c222849d0d4a0a92683c0950066111c07080b7093606640c18a078ac206ca09cc3ef0006037c7b68f77110e20cc3da88311e2a409402e90690272281c072826904de0a946b686a50b5217ea503c199140e06c46c88d07031600dc6b1413987de342450381389a1f41a46f48d0f1be616a412b85fb0d4a0a9a06fcf6d1eee221c41b87f510661ed44189025037e01741d280671f1e))) (q (q (ReplayFast.packedGroup 6 0x9ae2de840884b312841e8424582220afa096c5d700ae11b4122857e8117022c68b812c848b0aac1c5813984ee201c1a741078962412a05bc06f0f65022e0458cff048a392416180b7041a20c40248e24816f09640458cff1ac2014c09c8ea5005a09ac042832d1116041c05b90571d8d02de2c380b6820f02dc1228e490bae161c76340b79d26041c12c808b19fe358402981391d4a00b413580850f4a1eb41618183031634e404a80b7088e3af2083c259011633fc6b0805302723a94016826b010a1e943f482c304da012471285b7020e075a136c08b19fe0b0c0b280d11b8909ae1368d6084b304e4752808b1baa33fa09cc2c3048a39240458cff1ac2014c6478c9300961fb44188ec3201e3b1c09c8e25005609ac12c826d8116324467f426b8b5600ac2eb80530f4a1e8c3f4887b10ca075c236857f05560dbc135826d192b205c3fe823e8273091472482c300963b0c3f68d39011633fc6b085cb11023254820843b1d660fbc75e80fb02721584801483185860914724808b19fe083410882151c4a3a4c7038ec68fdb363476382c300961fb47708ecb0b4e0914724808b19fe08546b080f7012a009c0299041079a172c21d8e2510621e9412cc259010920c60458cff004e1eb43f480b71ebe075a3f6c2451c92022c67f8d8d1d8e175c6b0821507de382c3d1887b00a615fc196888b0fda20c474947ed848a39242eb808b19fe0854161804b05ea3714300810f0b56169c71287ed1d9520c61228e49011633fc6b08d8d1d8e175c10a8e0b065a222c41886009b1b0b0c8078ec28587022c67f8d8d058637e268cc04503cd0b0e6c68ec3011633fc6b08c91011633fc0b082c29063168c2d585a71c4a3b2c0268de6858735842c38ec71cf6022c67f802900a609147248215106202143d1887b037e0cc42eb857f201a3acc75e812d05e61e943f48f15191e324c6e28075099e05747e9800f080e3a9482d85a91ffe34e416184b11a32389476585c903cd1b4e36982be9aa3172c0268d509c3f081468a882a9c1b01242e482e503d137d602383cc992b101c8204245848a39ea408c23306d9180e3118232848b04b41419078825b3b240968df51d8e32544088e25048a16ac2e88e0c848b180c6e28c95048a34e47648df51d8e1744096808b19fe222c1968e1e9c17009c02990289bf3059c74948119d9237d47638e0b1d863884196888b192a091469c8ec91bea3b1c2e8812d011633fc7f085ff1d4a168c75e804d1bf220447594e218c06371464a82451a723b246fa8ec70ba204b40458cff1c3f387c028805700b239247598ebd0d5607e47528ec3099e101c45c4e1f992a022c67f82451a72009c0968e1e8c0732540458cff048a34e4013812d00aa180c70fc08501fa3af2301cc951d9237d476385d1025a0cb44458ebd0d56180a408c811208137362e58dcc9bcf0b840f44dcd809a41026cdc0270ba203f43558fbf010932566fa8ec71063022c12c8cfe89931324262851a848b37d4763808b19fe091412cc4031d7909166fa8ec7048a38942d58ec90ba204b44188259065a222c3004831811633fc028805500ae014c6e28e491ac2068c7db82811cf509666cd812d011633fc0428df51d8e091471285ab1b3637347598ec90ba204b40458cff1d7a1aac07d85ff1ac2222444380710fd221ec43281d7046a0b044478d8d02c2059c12c8dc51d263edc8358e20848b366c096808b19fe09146b0805310620214648c0fb1d7920c670f8e7a84b3022c67f81611bcd09160228dcd1d660eb40e280710132008c1228d8d011633fc64a8c911cf609447da8fcb0a7611d408b8258848b39ec64a8c9104a2062c122888f05c60b54418836d1b8a06940d84e1f808a0cb44458e1e9c3b09bc2364d9b811633fc015802d1c4a3a942e58e7b04a2366a6e6c08b19fe01647648df51d8e17440968e1d004a011c0228ea51c4a16a47aa8ec91bea3b1c0458cff00b217446e68df51d8e39ec352812d0fd635066a088649c4309a42368e489c3f3b246fa8ec70ba204b412881e70b46180270ecebd011633fc02c8ec91bea3b1c0968e1b0b4616ac7128d4b1cf5386e2e88f529c1b17fc705c6ab1d7938260258ee088eb11c423a4e078b7e381616f81e89bff0b1c6ff4e038b6e3de26ffc5b503ad37f61fa8f9a9bf716dc80045d98bb237e601380fd1f0d37d639f8ec29be710c43124deb85660ca26f4c1a32061379e0d18dc49b970bd45374d9b811633fc012802b03ce3892103c077040d364e2ed805701f609bc0428d639f2207d2096cec9011633fc0968d631d8e366c6c98d39008a372a6cdc00b001e00340458cff1b363a946eac3ff1d79366e0458cff1e86372a6c9ce7b1ac63b1c005808b19fe364c6cd4dcd906a3e6a6c9c08b19fe38347ab8d6104d2014c04a80f7207a3acc0458cff1b9a37140b28d929b9b3f7c7614d638016022c67f8215043a086c7248e931cf638940268049008a3a946c68d390802358c75980591b9a371418a820104d20a046b0809501ee40f26e6c08b02c233fa6b1c08b19fe087474982151c9241ac12cc1611b8904b676482591a7204b4045808319fd04b60458cff025a3b1c6b18dcb9c4a085c6c94d63811633fc64a8c910b7e07a44188dc51ac6366e72482111b25358e0398d629063022c67f816502c23a4c16f8d8c825b) (ReplayFast.packedGroup 6 0x434e04e8232a1a30b3c1b650cf8abe0e843bd50cd83760dec29d80c7032e0b7c13050cb837608a41bd817b018e3ba4167826486430c8478e4df3845a37ca864c71b1e39431e3988f1ca18b14ec861c0c717e543061c080c704c542fe1cc836c9a9701146a54ed98c6a123c76c8ebca17b14442314ebd8c6a3af285dc0a317e542e6051812b032d3d6e2988f5a9047208c29888cd1eb542de2d0871503fa0c9a85ac36104c942ce36f887ca1630984132822905491c5638a871f0b4142be0c582e6a15b1a2434685a081cb0acc07250ab8aaa11fa854c37b053a0774114825ea14f02c47fb50a587b61382345c68b0d1e1682653c393194d419e1f890669ecb1d347b24e1b87ee386a830c5d720c1081e2fa82069b2316dc6c848c387ee230a0fcc3fd03f13fd61f98ff49f23171c7c84de78726379a805c42f201541ee2a18eee90d3174443450598b4e40f22dac5b520f537f602c8dfc8ec70dcc3b1419d8a960672403c371100d387603690589bf7015c70e474f806237ea30cc74f0c3104360bb810c8563070c15847c3874e1f0a404c3a7101110b61d3842ca04f0dd4813509b8a9a426a3d6c38f0f59428e2a88f24a1170de48454e078a662fca701c0391c05303e2f58c0e83cb17240f245dd8a52381a135c5e704d5041e01b810680c301842ee50978aba425a83fc5c720fd41b61d6906c9a9f01346a748b980ee22e2850c75102f60e143b486610c9e146c25385a0a13f0e5476a8ed10a9a426c0cf86fd026e137a84ec521091615a2813c52f204d426e1ca877299870de429887d11dae061c6618ee2a13314a40918379030d1eb62a487ac9f230f2c29d8f90a01314bc8045097873a03cc0d650958a8a159a805d00b08c92ede28381969163150c4584bb5976e2ed428d502d82a640b209ac135033d424e76887750ee213ec17d8816858706841618102a123152c0a0819ea11f10bc29c866708d142362b38f639ec61dca3d9c37b0f660ba2845c5310311422658d80b11559421e09f819aa10b0624841c7d911961d82840c04b1b89402605781888e2f1bbc2d043218e2e0c8222ec1291f490d1e1d090088613116422e851a860f0c241a3830688db015c236507f80960f4a434c5a510d141f601c85b71ffd41ee16481d69c37018c70d4f1f9e2a3c7a413c5610f1107d641381f498bb0efc0fa4c4b98ba312c1f88c6aa0f3019423d4f2b80c63caa1aec07106b93e7e00d8f9ea0df11dc1484f2b8bc23caa82ec669018a19aa689c5c3008e344a78fc5a91ef1303e30d87790d721a8a5fbcf1f0ec12f9e022906e973b01247634b85809a3b1a5c0cb8517022e723cac79520b92e165c28c0f041a2fda5c2c21504362f9a5c0cb85041e2e0283bc6c50bd2416a837c5c504b6079a763c2531d8d41b60bf8181038e01dc0115065841a0212831c54d034141862d282150bfd417e29883790ec1366603b8d989b37100c2d5821b1b3517661fc85d8a0b716e43095057875a11e23b1c1250ec50d761b3835d030205f407a84770525415633a8478a0a705ec0be81b490bf153442f50518c363e4a825c3ab075a108281ec5d30c013f1e0bd817d0361308681e8c208b3b05fc0c0859d1f8d236e07e88daa07b05ec0be85770369299617b8a64a06b13341945029875a120a0cec141033935462fa80771aa1079617081e4a04f02cc0c450258c96195c2d0500f87620eb426e500d87b603cc81346218eae188428d50038392071c14850018a4a201a7fdc14b02a2008a7fcc22f052d1be61d583af08c5192632a86490b411bc637886f90b413fde03f81049fe7150c2a28b449fe314947ad4feb885e3e442314fdf8a4a3d6c78685669f9314947ad8f0d0ad13efe3ed856a9f7715ac0808f9d8f8221e27c8c5c71c1241047bfc0c3032d3df6288850b09bd3dce0d082418fb6159a11ec241068608f27afc5551972120a7adc375015a06227abc42f08d53a7674e8cf507ea3aa23b1c5290dca1d8c7c08f55894212da14cc6a1052b0a641ad82949ea71c6478e44578a423c7c22b4f418cb6118a798c5f304053c4e11188829e0312a408d4ee187ce19ca711c06f0401231671188c49d970e542a687749d9310dc0504ec78b8a079a357c6af0ec1330e08e8cc29d8716447fd4ebd8a5a1d82400c0d31e610cce1b782ab0666073c165880104813ace2e281e49d4b02c422a4e9388aa13e42b146af844622fc463880510061e7c139823b041e1aba73dc5c90b8a1da2724c223047d20362968456900320344004e258dca0b32711c855096d38860fd8fc89c171e4c420464d8cb219342d04e0786e61b943af47a58f4a130a647c8a30d6213e4647889e9bf319fc44d4de78cfe1dd26eac2b305d537162e19040904308844104da18a2211a26c6c7a3089d0b361b982cd0ebd35862f782029a733b443ba4d17841a38ba67fc3e50b41330e36e82ea995307bc1814ca78cfe228a649c48f1135324603a8f269147228c3ba4c8f908a115242fc3950ee620c676981a09043073412e48078242061a166cf0105991fb617787b386c2097a3d6c7090ee50f461e881688f4b217c46b47a3904223222c3c5c903c91026463884708a90f463e887c683c701240f1434f8b7e0792161c7bf0fc109b61cb8e110535015602a826d00c60184653426d80aa330c02f8ca880ab015402b80591b41)) (q (ReplayFast.packedGroup 6 0x300e0f78cbe90273b443d64203855a35546d182030372300c159896512d208142f988130651080e56d8a7d0406080471185e900e6356406e8833149535566aa8b0503720acc192896512d238f26aacadb055a462453e4d03a1fe20ca64fcc9f1a0603f46aa519d832e14042828482a3371af423e4d59993e35646a951999712306410e8c24980701bc6015197993e326407c8cd0a32b10bc2414da380d2368a6acc21d1ab1464e0338156a323306460082111711463e1bd82ed05d6076c873518d87b6462e2aa8478a29f019c8a7518983de0cdc7134da386f640fc81c808703b60b9c1b0825c855b0ab46d19187867608040398e23106606e26d1cda306760ab28c2ced10ee143862aa90e09b4729f41568da3220b01fc56d8b0503de1d0c6634da3855a06e453e8adb160a07bc15291051b462ede047914b0ae620ca167c37b059e094416f8bb69b47023c0dc82a50346452c59f81450e1236a439a8da2a307452c59f87ad1f5b3eb48a1518186da145c050517f80ca021c00680f4a2fb422c2b680fe828f152c1ca87ad028e44a28bdc39122c90f461bc83d11dcd45e616a836ca28312540814e3f80fe45da661c1db05d90ab60dc896512d20ab466182b31c7e0ca42f9820500de20ca71fc2b31c7b053c409c149102606ea6cfc37b1b9e076c8a04cc38402388c601c07310650ab61528adb12ca25a45a4837b22f22d2c1c982ad05660c9c19286fd029e05240a98b3f0a92204c513877319862342409c17d06f61c1c7d2802306da02ec28b81a301411c1e1bd81db02560b9a156cadb054a45e453e807f169208d45829177055a023a21fcd9f028a0c0e8a58b3e855b0fbc53e8adb03de0cdc6018b4b07260a94352896712c61d2c36386c10d9238dc71e8e3f1c76169443486810d061c1c444889310fa452c32282ad167e14b421f83030a92129440984fea2f31dac882517783de0cdc660517585661c6c193516b818245aa88dc37922350c1e4098306a2e703cc1484ed384520a4477f80d30cea3b4c83147c78f4e1f1a8b8cd9f0ae7019c2b9516f801e05728b6c1fd052545ae1bd818b0176439c17351699a4e334c07b8d56a2cf0fbc30051658cfe432c769ced31d95458e84b813702dd45861d984b4a2bf15246f3515d9fba41d28adc29d22b308a489d5157873a3ba2854c659215145560dc913b873a44ea8a9c0c104b904ee09d811f0219454639081530651453e0328832a28b35848a2514d8a9a13d2809c52d08921d82383c7010e0e1e34809514b8ab2184427583db0846106c020808700ce03bc8a4cf4909b9451e7988e01040201cc27051459c02388c23e51378566447c68a8755226d450e0a28709060d450601e82e6a25b44b458b513f86c20bba89ec7230ef509260bd824906d944ee34a8f22a2733e4c1485137856634541cb8757216d443e8878238a23317ac3924717a2321c5c17650b586f642d417351358c22108a5b3c0a30162065c29d8b66a267189c11f4231846243a2870d0e109b944c61ed841c8d3b0e7c34e82930be6433a104c3a10abe358410490cea25f0d6c132512d953a07bc572512b87b611f2894ced3033d44962ae86952249449e281851108d544960798f24a247072c87350eb8d4243aa88dced70fa20dec2988cc321161d841b080a3223544863ab822d06d9447e1bd81dd0dee0ba2865c54d2195424e8498272a23b18dc111823aa1cb031c872511b8c4e3b9288cc1dd0dee0bb2779cef30fc1445e02280cca1ff03bc87f507181e241c288ac17f056a3ba2886c53106f244340c351138c1e1bdc3a350f181da43c2719cadb14fa0a940f78e329eff04ac7bf511183b6021a887c1cd05cd44364668ee2a15f200c3ea424986f60924857510b84ca1b1c12e510986f619640ee82649e233c443225107825204ac01151058efe2d2a881c4b11fd14406256851aa1ff03a40114209841221d40378346a1fb13ac852504f8086413a87dc53b17e543e62f790f780e6081287ac36106aa0d9c68550f386c20d5417450f181ce008a814c3af2051437e86f836106aa43b2877c2b70db51e563ca8106a1db0ba4175804903cd43ae1cf90cf045203cc84b8247053514fe38c853ea1d310d431250e7856a008a841c3770a62420c7ad50e58a76065a871cbe705dd0b4e3bf82d2a1c3144423c50df8526436c14b4433886210cc11950dd874206e2685cef91a160db286dc06f105543661e98424a19b0adc1b650cb81ba0682863c2b705dd415e85a82ee9c630ebc82b4d979de23e9266bc4230836010483a42cf86f60b3c6cb46af808e0f4a190c01d02b90b4e1698b47156a0ddc31b833b14fa2c148638adb07161cc40dc855f07422cdc3bd85290cea1aba169c32105a5229e36a85a08643189c1bd833b14fa2c1403f90c715b60a941c581ef0e6206ec0dc83a1064214ec063855f0ef6065c6b0812b197e021c83a87c180ca0d1a190cb47165a123c2ad877b0cea1ac444d889d0686201413942d3968e0cec53e8b0500fe0b4c1528adb03de335c31a90cd16590b4e3a9839f05a6432c59642d384520e7c53e807f168e0dec4b289690ea614b431a848f1f8e3ba416982cf04ca028c08287bb0f822114453845308aa1ad435883b3084e17dc33a85cd0c4a0c8266bccd71c62435e034820085a30dec0bd819705a23ba286ac1970375) (ReplayFast.packedGroup 6 0x714175818b025204ac04f875102f614f40dc81ab1de206a41ad8b47160a2cdc5b18ec90866008c7708b2c99670acc8b948838aaa4652219c0b10c72149c2b6409f9692027c0dc83a10abe009456d875303760df40bd91a10446220c65982b30e36264c194836d0ef62cb4219881d0a76132c8b990fa9967027c0dc820919662b6c01282a31e8a29f267fc7df0f9205b2659c77f013f027c3c44999838a072c174409f813e2d224c8c29f0d95228623f847d086a33fa04fcb4b03722b6c8d08223110606ec01288a105660df41cc817b13320bac174812b0252063c0c58cb301de03a404f89911e861192659c55d165a3c9435c8bf293330e64159872706520c9c0d181c719662cb24c9c39922a122860dc8adb2342266445049919322264c01148a191422c145b1cb37167e2d7e2a487090f5a12840a287a49143088c44181bb004a2d7c0128b6312d225944504b638446220c5964b5f8e721c9c2ac837d02f6468c0d184df201e140c28984a91df2340c095819701862cb24ccc1b915b646840dd8223110646940d481ab160a0d7c1ac837704461d2c0bd8b5f13322d8c3fe8f1916592d8e76890930f5a19d47928b6293331b7437789990ebd2d7e45f8ed10f5a2cfa4ccc51d0a523bc44cc87cb16bd46961118883004a06a48d1cb2d12d2259465988a09a33443c68c82e6a343009455a519f9e921392450d0850ab210bc8cf86b91141467e217853b17e6118c0c58d4f05d90bee17d8270a21f0b9c2e482ea909702c431f8489076a212c082508197e642047904f198a760df4174910f039a3c645f9518980ea0572887c37d0146062c88747cb885e11fc34487caa17f0acc85f41358a9604d28b9c2e90b8a43b28b5c43306d9454e089812ea28714e432d8768a273007409750afa15e08fa882c5c51e05424e1c98805212543a603681569e63011c7e54ee98ab206b270fc71b0651365e2af8691085e433c77a84789967157465983ad0ce5345e2228e02999312540824cb38aba3c94650c6f70dde42b2647c55d1e49228681283e508f1208610c8e2e813f145c04f843510211fe66608cb3043233223e5c47f0d1a168481285c708c51bc607e8ca08adb123c1c9867f191d0b962b6810485b314ac16c42d7a092120a168c2d11bc2345c66a42d19e62085410d8dc6849301ac20d41a7834e053c0a48d96804b0924012875106f625a44b282d70452414c0dd81b90a7a0e7488a8ee905a21bd415b80c10ed243c4331865104ae44e414b42d7804a0b5c56d8a7d04920094198837b0dea1e0c19d81bb1a8e2d1c582853d00fe2cb41c581ef0ed21df42478627169619fc35888a3113a227c45084f909e2201442287f908aa09cc10f80a310410b6609181868493009416c81bb04920b943a8905303720dec77c8229222a3ba415b86f50a7a1da4331865104ae094c176812b12d216848788ec90d3e008c0ff829a85cb009416b824885b300940dc8249073a0b5e3c182a484970194034829084930b94012875106f61f2c82981bb03723ba477c853d04960b6416b81970492157477842498ea214f41248651045236a488a90f122d61bc40ff82908f971fbc172c7cb004a1d4482981bb0a7a092c3b2824986f60b94124836105ae097a172c37b04c20b940cb424b8a7a1d441bd876904960d848748e1f05d943a61bd82d504b5092e1bd836d04960ba23e5c60514fa2b6c3e58f44a1bb03dc6654f45a3122c1212dc25b032d3cc665a820f197d3b9e1e98881008e097271fc137212d36a61bd81db22a5368e2f786a2860702bc0c24025804a1fbc1814d9f8176028240ac37920111fde33a8eca8607009486e802506061fdc18882039c022c145a58a7d1e8a3584711820121ae01cc03f82028fef0c0c5a580251b3229f41ac81b91b3e01fc1cc81a9034a2c146b08f310407080c7af8b3e8f9729f46d181b900fe0e646658337160910fe1bc8ee68607009421f81b9073206948748b4b15b60a9453e8303011e4412181c025073229f403f8b0503de0d641bd87f706060cc43848145228636a440a872b0f960bbc08e81688fef29f403f81ef0662073410f87f7101e450c181443fa1d22b6c01282a514fa06e41cc81a5160a07bc71f8a7d011e0cdc21f513b87ba11f2874c02503720e640d28b0515b629f40f78d9d00fe05146018b3f011e452c3c45085894e1c4c37790ee99631934525d0e90b411a76217918c84071c240a28cb0804b00941018a4b210a1a740dc4135894204d2842c1b914960094114913b0f11292e0dc8203004a0a041419085068e091c8674203804a080c77f8a4b004a08a48b982038372009410190850d42463e39890cea10b009414e8788840700948428eff0406292e52586a11c7a2d2a101c025210a080a894c3950a9a44a4765511181e60a6a842c1b9004a0a743c4896512d206ec3508753222a08a414d90cf01da039c87887270256463a70fc18b04b91a760be82290ea61a7468a8e1f21b601cc1a34ed380e6425a676c3f319d938f61ca8ed29c5311dc27042ad85660c92101c22922e50096101918703720ab41018adb14fa08d4160833b160a01fc0ec8c03222200923e0c0670f8135661da8e9a8fd7123c22a41d980fe453c601402583de300c6e3808f2072021c1f78d1f004a010471485b703b21fac79e874f1c5535561bc85312109)))) (q (q (q (ReplayFast.packedGroup 6 0x12fa6aecd5d19be03dc6964e4995460ddc56f4321802a0c82146c28d1c910c760be831d03591ff66a78eb31faa119a146c28d0ff93bf677e8760a3a316e478151c78c4e431241bc057106d0c761b6831d238d473e00e801701e9229e77888a70a35473623b841aa397072c010801902b20cba8e4c2bf06d9471e08a86d78dae0afa8e2c1cf14f9470e2818fd8a383170437d50e587024392794c0731e5133d61078cf48eef0e3c3bb50cb8726432a8d4d1a9207d089607981b8814f0894053823ea37f044c7a551bd809209728ddc153212d46e62ed85df0ee146de12b82a2a36b46cc37d407982a20f9c03c51b38e26129c26d4ee18aaa05ec29d842f17e6030c05e8ffb23660d7c28d84a921fe3b8401151b38ab205ec681818b236312a408d83650a3523062f888c0a35f122408251ad824a3d528d5c65f218146a600b8132a34f003400e8132a34b03040cb51a387060db28d0c25d0c36465e2e286688ef71c6c3bd4305866a0c12695c3791a551b6636c84a9057d0b2e08e82ca9dd7140477546db89561b6a8c3c72f0e721b6a166c6e50a52049416647778a921dda8c1c3db084546061b98ebca2df049c46685dca2ab00ec06551518b0a1a8a8a4c1451f5d451e051910aa27b3b547688f231d96034c87d512d885e0a0c23f50fb8cea0a6a871c39b227943762f385a0a19b14e432d8bf2851b3b446f3409d851a02727d7c38f0e123ebc3d64e2584523bdc12f8045069316fc0f442798436394213ac279069209d26adc62708cd354e2988806824f0dc42958127030d353629881271c4934ae40a88cd1d7907661ce81d89a4701346a64b67801e005c0434b63803e004406542ad9a56337407b8d5a83ff348c86e8d52813f400c8b780cc804b06ec0ff809f0372009486682a716c61bd419d82ac96c707fc3be809f0ea206ec0bd837f03720e7477c853d004a43345b3819702560a9c84b855d03b23bc41178ffb16c52d9e1bf853d0dea1da415381b9073a2d9c86fc18b21c543363c181fea16f187424150639abe34c407b8cf2a02f0bac02482e89a33062c68c5003802a002c0664ff98a9a0e540cf4f23872a418a769cf43007e0b9a3d4c4530f4620322c5ced316090b5e16b829a83ff1ea40ff81b9013e0acc19d81bb1c4205f41cb802512ca162c1cb833b12ca0acc68789691a3d07fe0ff8b48958f1e24425c55f01e610bc350847e83ff2b1c0ff8025054e06e442581ba9ca708bc05e90049097027c01280f3212e449434a8e5323422cb4590884b166d394e2ae837d229611fc23e8505086e46240078129019a065a719c3db176f15548a441ff83fe0cec56381ff0e62027c78e81ff0e8606e404f8789073a03cc5db8cd2855b0ab41598e21072e0df40bd858b85d604ac094818b1c66162c8764e33804643c41179180855b0e5c0e3900303460ab20ffc1bb03fe027c01281b9056638844b2896906fa0e5c0bd8d0f1a3e0bac174812b025243c4011822f1c6538860a78e209c670e5c1b6829114fa20b40fd8087233107fe5a49017013e38cc0dc81ff0d420d84791809e83ff07fc3c44e3383fe405c0dd809f004a2c1455a8b470c6e0df471991731ca538ce55a8b470c6e0df40bd8d0f1c66394e7298ed3866e29f2719c5c10cd507fe0ff836122aa027a347c12b03c20bb20ffd0170376027c0dc81ff0d2a1a3a5b1cb0516c62d2a347c09f004a1a3c2c5859321bd1a3e1be82e9038a0bac094812b013e43c47fc82951da6008a0ffc1bb013e0df480b817b0dee1bbc0ff868f12d2343c4b285a083ff1bbc37b81b90e4e1ce44b4809f202e3d140dd837d02f6343c2d08e331e8a04ac0ff4e338376027c1be9017004a0b9c7a1800f001601140cb85030a0238cc14a81ad2092136c0ae41ff825243c47fc829503fe008a80bc7ef013d3dfe1178ec89e8b07240e38292846f394c6eb82371a4520c676583950a9a20c27a1c2e7221e079a78cc5c50cd51dde38487769c6703cc04f4d1f85661bdc37790b69a1f1d5c80b4c9f8d321a7c2d04c998b1e19aa601c14f0292008a5b3c36103b303cc84b81d900e60a42301c7552199080e021804505d9076614b82910bde20aa04ec09d0c05027e101877d013e0cec0ec4ae5a32e327c07b80fb1a4907660ec8ac780fe29f20ecc02515b6080c0dd86f50f06027c1bf853d0ed21d0c55a8731053e076405180b1032e04ac5828a7d16962d1c5968b630cfe193c8a38e330d46300c2f6907509c10766101837f037614f437a8769004a027c14f8adb160a29f40ec81ef1932435c68f41d98372062c5f382ef06b229f48c381d92072300a101c09f0676080a3e0c7c101110b4e29d837d1efd080e0dc820304120e8401281bb06fa0a7c1698ac715ca2a748968b1700fe076465f903f20722d9c68f42d3813e0b4c101c1b90f1229f456d8b051696027c012807f053e07bc19882032306023c6014433a07e40e40cb409f813e1df42194cb38952146a219c09f03760df429e86f50ed200946598adb23422d2c0dd81b9013e00943c1843302f60df43a88ef90a7a1bd43b48b4712d22c14687819716c604ac09490ff1a063fec764836122e5343e33f896902f60df477c86270146343c0c5836d05da0ad40e680451a0608f43fe87ff1da2227c8af86b1167e123c7fd80bd165910ce04f86f50f0606ec1be835905d2) (ReplayFast.packedGroup 6 0x40b445c49bf80ae2292103d1eb0aba05f4027837d0e7626fc360829f20523c9423f847d212e0e742828517086e081c03a829b1df2441c1b082ef222e065a4dfc7430e620cec3a0873b0aba013c3bf91db0d2a35844df91f71dc314ec5f9818b0ce614ec169837d0aba05f41d6846f1af241046e6858d05de3b8445651f79cca334c7388e2d042a26ea4dfc3ef084a452c6a782d11cca334c7398e711cf2355c7168e7701f6014c2d681f713821c244df51db8e821b2a73ac2951cea334c72d8e711aae38b4200826f042a298a86fccd31cb639cc7388e791b5e355c71680530b5e100417f821503ed3fae00e800f01993ea6211841f0e7222043d94f7387263d92517c1c523b511ce1bd8fa888bf1d0c61140558a7a1da2027c561037215840dd845f009e11dc23986b90ac20df402a82d31af214ec1d58a2f0e7244d47f5405588be013c36084770d7a02dc7178f7323e626ec02a4f7386fa1e0c02784770d7a108c20f914b0e7222047b9812b05d9117e2b081b9009e1b0423b86950d7a03bc0d1845e85b70b4416d8c251712085460050bf8a1a145c23c50b5838a07248854e3188023a6a711c17d217d192e062905708cd013e2b081b90c961584027865f059f43140dd404f834606a407780e90aba05f43258561009e38c416781bb0d8e0dec85a912321be388c17350df838a094474742cf8d8e0dec39d81bb216a0b3c89182ef1c473e9c0948fa52215089639c82ea809f068c07780e90aba192c11285611c6247dc3658dc921be15840dd8dc9034606a407780e901e6388c8fc804f145e1ce48fd50df86f61cec0dd91f9009e448c86f910b03923a3a027c12b0182013a8fdce19137639928fcc1c517ce076c74751f78e821cdc36187b303b628ba8fac047208147866798db702c2360a8edc1c904bd4406290851f165120de2e286708c9708942b08837085e06ec0dc82d30a76157407991011c62264407782d301d2448c0d181a901e614ec1be864b1b8a434c79091e70316144c08d90ff038a196c17350b984063ed2747c37d220e448c8ed4d2d99e636dc0b28e8880ab15840dc81a301e603bc0d48e2300aa38bc2ae81bb06fa034c69684ef0e5e1ce427289b70762140c7dd90b9145d117e19d87310e8608047388e6119a636bc73c8e2d1d1e085422f4d2d9ce2398472d8cd31c5a08547fa48378ac206e4079829f037606a469681a301de03a42ae837d044a38c48f091f31c46292c71789bb19a2399c7268e591b5a38ac2d48401106d292e303860d0e6e1b0c87681cb06c2292a8f0c29f0f061d043a186cb23de441c8eb4e239c4604246f549bb937647844dc51f39b2a0f2c7ae85c705d9478e7268cd1042238aa8e7c1651b6d44063618f3908c5436e291851f167528be0dc80ef145d34065168b33015e27ca65ec02b04cd28be65e81ba881b1494290851f145d089620685010f0644d430884eb0e861ce420f822506f63404363829d20ae3dcc217846908f209442ae82ed239e413a7b9c3ab01a622048ee83d305d216342c282b3056a436c87f87f91ee5415e02690569a030dec3658d010b863b9c44090f2844b1034308841f226a1ce43a185611a9e0bb40259101044a0a7a880c5610d96170c1e9842f08f243662ae81b88a0314048f1440d881a47aa846c545211910362068071075a158436486c7037206a407980e9053e431485a91232202236c88f873921b14406891837d02f61cec3a182cf084a0bbc1e9858d220d42d609580c103b6013c85a873b20ad366e29c8462915b0ad4456465b8e760bba32ac6550cb60f4a206c40d23d522b61b282b72201103603883ad0ac2103445687430e7232f646d80e90371236e1be912305d60ba40e29106915b10341be817b07b601c42b086110d96109445685c307a634042308cbd032e04a470e83ad037206a40798d031b323be41688bad1712236c60f4d798a76118a206c37d02560b4c6cd840d0e861ce417582b3209238bc53b89b7091a35e466881671c99366e3088561037203cc6cc82d30d96109435788811b3547c61ac82eea3df16342cd8670a1a3148c29089fe81eb003400580f49c7727946f8c48d1635366e7388d2719a6377c7168e651cea015c6cd45db9d1a337c71c82150bb5374e7538eb507f633ca3f6c37b0fd937262e183ca8d5f170c35747db8fb6067a120c5470482067a16dc2db21a1038e3a982b301c532f66a78d43084932de0d1811a8ff332f46e48cb7041e086c3fc4dc9997a087410987f8996f32dc10a8dc8997b32f46e9820b042e1fe26e9ce3b041a338265ecdf11ba6084465e49bb892612144dd4e199c3247bc107821b198d47be65d82151ba1386670c8cf9041a391a82bc37b008e012c82b51ed8ba217fa717d1ed1c4e38bc10e8cbea3db47b466a8213199547b610a82111ca144fe1f6859109593ea67d4826104be010c89f44d389a611d28f5c561037547a60578a14a3cf0df40bd90e79df2439c1b651e58cbe43128f1c50508f13a3e7388cd307f63982696c37d02f6165c86986028bb738e47478d2d1d123a3474085db03f147862468a8499530e2c65451df8b2e08ca8eec5230a42147c5b04f7394da29ec519854b071a3dca8edc1970046140c08d51d98a22120a6bdce4f19a6059c6bd51d79b5e334c0b08d7aa3ab21242b551d38102124c2024eb38a86)) (q (ReplayFast.packedGroup 6 0x13d419a8cfe9f3310c42344f7f805641927b1c2511a9d17862f08f989dcf073c19c8dd693f33b9c4fc848513f93b9e249848d16a534e62a28d3893eb124424b89f494bf18e452f4ee18a3e150c8088f549d7314dc0cb4e8790de1f4476b908b20be356e0518d5a9ceb0aac8a44e6f8dea3582731c6b10f3e21ca46cc74d044623646f348c58bba1b9446242cf859e11f272ec393211916d619d9174860714bc1814035806a16d272bc3712001393e0758f7e8db70af436d42318d3208c2723c02b032904b610a812c87b3018c1ec4df78a7a428220bc06d082d2fde2918bf699b70df4883912305dd333e1c78ad0999b1c8426d4cbd8a8a32f42b34cb1899e11ca650ca8314da051c5194a6399ce0ff467c4a2f86ee1d7a0c4c375031126e61a88328933333441068e2a8fdb143423d47db919a20323d9c80d13851c5e286851708fd176e2aa84dc8a1314248ec447380ea0fb222ec01500160322176c7db0ad10b562fa85a0809f013c3c842cfa1560fb212dc24709b5078610d820d1c89013e16a82cf04b61b040f0837b0d7228bc35e855d009e15843a182ed0ce63d2423d91f3075e1ce439786af21de42b2176c6c106f61ae451783ad19421ecc0ee90ad210a13ba16ac2cf04b61b0435e86b903c2157402787430e721cbc16a86731f510b563d981db03ba0dec51783ad07be0bb485682d50db604bc0118fa50176098a176c37b145e1ecc17581dd23b50b3e12d86bd0d820b3c02786950d1a078468c8e2f0ac20bb44dc42cf8ac2013c0f0825b05da1b041bd86b9145e1a2434686bd0aba1cec39882cf0ce63d2423d86ef21de0ebc35785a0859f15840f0825b0d720b3c1d6804f04b61a543468d190e620cec39d856103c20bb4360837b0d7228bc35e86ef0d5e42b415b90850db6462486f42ed8d7a44d421283df20961b041bd86b9145e3284167905706f62204239825f08ba1fb212dc1e106f61574027856120523c9412d87390e7e1d0c397899905da1b1c23f847d0a2243bc2ed86ef09de1abc53145db88fa44ec20386af0ca90bb60f0837b04b61ce43a189990aba013c814856105da1c5c32c85db08f91c5e12d873f0d950b7616e871707f6100472b4a4b99b20fcc66d47179cba0fd473146499d060fd474345db94c613ba176c37b0e721d0c4cc873f205244ec23f86cb0c9a144415b918684b7013c2ae8f2503c21a942b0864904b61b1c364829d08fa445c38b91f305da1fe412885db149633e41098cc6949708741088e468e2f11f488b855d08fe141439d86ef0e2e3864176c9bb05d91c5e1bd856104a20b7c86a425b84b60784027855d0e2e15843248f2523e6292c6588e711cb6334c6ab8e6100a63fd2658ce7119a608747274a4b8ac2013c0f0864904b6456488b855d0e2e3c945254a63a10a0f9432a46af8dee1aba38bd02906f6181c306872d0e6e1b0c23f8a2f0a2243bc32a46efa0ae0f32357c1dd0b9919562d0822d1961096e3a081e122b2158402786490aba3c9423f847d0d96141488b91fb03760dec16f825a8c931574792902906f644ec308913508fe10941ef8511086a10dc44086550d8e39d439d905707a6448c2c6864905dd195636586550cb20dec357888107a642d402587168cab19641bd873b0e6243bc32681c91dcd0bb675c8eb51abe33cc7218e9b04de100453142dd99aa33341f98cce840f16141f641e18aba013c2b081e10d7211fc23e90291e4a10d421b82070f061d0c39c867123de1714176868f106606ec03a9106840f158402781e1040e1ae42ae847f086a3c9423e86c305ba1e0c33886f70b8a1d1c3478ef510650b76027855d03c21ae47928561040e11fc21a847d0d8e1b0c3c1833b0ce241242e291fa840f1ae42ae847f086e10d4792902908fa1b0c89d83df05ba081c21287390f0619c48f785c505da192688381ba840f170c3388765040d0b7635c855d08fe10d479286c30f061d0c33885c30849081e1bf86551102004402590c70c9107862ae804f0ac2081c16e86c10d923c9423e81e10dde0a7c84b84cf09dd1bbe027855d05ba1b0479282070ac21b240f08e6f053e06ec23e909700ea0e7437b86ef0aba11fc21b84350a2e1414814837d1bee228468f9107013e065a737c47d0e8e3bd484b829e83c3157423f8437086a144423e902922760f7c73a84250e5e1ce48778e6f038a16840f088db037539d64408e6f0dde1bdc2d0801107a539be0dd82ed0256236a6fbc17d1df20e7414f4d6186fe1da269ccf630ad132f669c886c949747cc73a42dd8ac206ec16e82070aba013c1be8a4b0d9637dc3468d191c5e32f439787391ac139b621b847a9ac315742b084ef0976219c77089ba90cf39346688e2b1cde219c7364cbd840e013c2ae837d14961b2c3468df71a3238bc16e89b99cca39c46698d57080603ec4dc4a4b8c1a1cdc35e90ed20520adc52542dd8ac20b740dd468f86b20d4417442dd8c2237dc3658207009e32f4397873909d61a3468c855d05ba19cc3474d199ac208141cc814f10651a3e2ae8e2f05ba11ec1d784370d1e033457289b685bb15740be83ad08de0f7c34788db1a3202841ad82dd064220ca68cc37d032622b468c468f86fa004480b868f23b70adc8564cbd8c2237dc1f782c1084a108c6a78d991c5e39947388cd31ce6377c71685a50bae32f483451179c02) (ReplayFast.packedGroup 6 0x16942ea85f1188e1ab42ff888710f604741ea87550ea6106c20f80610b0a17241128c570d76301c2d884eb1e591aee08e882f0646440c0b18bdc844b00dc0978c4f0b4a17542f88c470d5a17fc443913b07aa145c28687510ea617845ec8c0703d302dc23d4061825e0f5420f803f083600dc62785a50baa17c462386ad0bfe221c7bb913b06ae1d443a9836503d21aec62b806117ba2f642f08c070bde3cfc11245e19eee21ec1d281bf0b62178438187090f1a2a843178a968d770f54097872f083504be2f881c50b7e04bc1ea87570eaa24542d086098bc642fa097c5bf006e311c2f887570eaa07140fc812f0d52314c60d85e31b463cac60344199a96306a0fcc3d50d7a42fa097c611123a221201bd13b0be21d5c3aa81c503f200dc2df812f088a482c542412f97ca00de0fc812f006e44ec2f887510832172430485d50d7631d42588a99151e18d47f446bb85423c1c535460998de321c22284b1151d10660fc85af025e00dc89d83a50be21d5c3aa87510ea6071420c860918de111454a8919122e2a5c7bc8a930c52168441286a90b9e21ec642878d1f2617ac6088c890e0216c2304c41903f244ec30484450d5a2a4a304c1f90b5e17c460f8d4b1766461c78a8889205110660fc85af025e00dc2f886a50c1217542ff8fe9111212c478a82a10831182635281f90b5e04bc01b913b07aa17c43aa81c518de111454289191ef2107c414803f112a079c11a8313215a32120fcc12f227617c43ab875103f231c42e286690d4a1b0c63785d51fd212c420ccc6d0e7231d20fcd13b0be207140fc84190b9218243ab87550ea231f463d86690c0e184448a85a08c13145c28685070a26230c63e8be71769106609781f907aa17c420c85f708362a1c2588c7e883304bc0fc913b07aa17c435d841909622a1c48d841b0c12419a0fcc12f227617c439c81f90d7610642588a87123618248338c828c131d5c3aa8751038a2f9c2e28bb90b42182433446bb823a0d5c28380a3088e065c5478123142507e689d8739025e17544de844703f22a3c35584b1185a325c35d8c8c937b04bc89d87390baa17c420c84b1151e3fa424789bc97533e4c85f4a6b8baa1ab47f04419991a2f9c5de412f94d6012489d83d50be204bc20c8bd717662f9420f8a85089a2ea4638520d8b7e1d5c3a886c30cd1482e48c888497af2f9c6388bd7183d2f9639f8c6c97af44ec1ea85f10ea2352c12885bf083e2a2c542863f14b11066097913b183e10645d9815f84a2057a20cc12f227629ac5f28c711c1a31d42d985f1089a461c5428f1517ae222420c902918dd461e019918697cb01245d4cec7183d04be5358ba9088a111c5f2812ea35319a435b90bea0cf16fc8338bba97cb01242df8be517ce419e6a58c2697cb2eec7638bac825f111c22291a9025e023c5f28bb916f20164833902897cb2f9c61e8ba102ca401c5f2412f80920f5420f920b16ce04ba905c4470092021c028818b1fea2ee2904d039177546a670683d50be21d4470282df0b8a323490291a9083d2ea6535913b123217c4542804907aa1d5c3aa81c520f22ea420f50798a2e143483c808697b30f5485f4bd7a27624642f88a8507aa1d5c3aa81c508362ea62df888494d729ac3a18bd094d744ec5e78a6b17a21ce45e783d50be21d5c3aa83570ea20d940e28bd905d648140f48013007e01142d08b7d083e2ea42ec85e317ad29ae1ab875106ca17142e4910f17aa2f642228a8f152a1b9453552079eee1d5c3aa89150b4217cc7b68c06a40b2a2c54386e514d146a601f82df2351480e380887ca323018c1e04da38eae1d4c1418da29c0b0124702501d8422407286fc7412321431e39f8b9a910b182c2d045f1a18e22142f883ef1b9a1cfc86f513b8a2e141c2328be708c5448e62f8b9b07f231b2863d0c7110a17c489150efa2762e4c1f98b8ea18f17c444283ef218e43bc5c950c78be20fbc20083fb218d3e167c28b9507f63162876c4691b293f966268c5f07e231b22f8c3ef0be23f9487645f18be247fc1f792031b9a313a7b1d1ff184911a628b8507170a3d8c23452038be20fbc2018dcd188d480630a86a70c8943b62f883ef21d917c62f883fd08020fbc7f28b948be347fc2f88b9f07de3f928ffc1c50b7e43722f8c3ff18dd13363aa87530be2133281ad049206a22e28fed1491875440e61d8c33187e2f2c3569102a16700b415042d58eae1d541d682d48c83224c85986408647134419151fb8d5630aa191c7550ea617cc1918724a16b419485a85a7185942d660f8403216a17fa8fccf07202147de17086fa9e3315dc3c446bb8d763c62891c3ef224547ce0b38bd2a1bb1d5c3aa83ad21b947be02282511f69476e013802917513fb67f6901ca3b3009c07e80849e571d5c3a986a304d23caa8c3c44d1ef145d63608c14a2b305945f24f198eae1d441298f18a29305945f144cd899a1c9289dc3fb0802310a891cdcd20ad43be1f990ed9b9a2e3a86fcb9b18be0fd462650d5989a0ff463650c79b9a310a85ac6ab183a42862f68c2aa0cb1d5c3aa81c50756172c2d0505798c2313c1fa8b9ea09716a42d38c5497ef122c31a8bf693fb412c505863f13f9412e31c863713fd40a62d483f31fa140462eb860083eb175c0fa50018cfe3d927d4c3770c6e2fda67fc123087e3c3445844f5827e))) (q (q (ReplayFast.packedGroup 6 0x11142d085c9174a0c3c5bc83c120d222244438f1511520a8408383bd000a2df4320858104b22e1c5c482511faa0b0416f86e91716084c03043c1973e175c2e98b87174e01dc467885323322a143978424861f1ab42d28fab1e2a22242fd85d7170e096603b88cf1711094e02e85f103ca2e7c5c785d11712094c5bc8fab1e2a222483442538cea44ec8f7871683cb00fc2bd41e38b9e178c2f285e918ca31a460486150d9a06fc3c6415f8e8631ea05cc21500ae07d2048d0611801017689d805d0bc231c202ec05d188e00dc62c91ff18de16a42f8809118e6078c4344091817230dc01b8c5923fe31bc02e8c470b5217c43ab87530bda094c04886a50d46307c12882831766302c8fc9186812301740e287550eae00dc62c83ad0bda16840ef81dd23fe31bc05c8c3704a6024463a8c470be215e444488871e2a041c5e7815f0bae174c6058c7700ee091c5ef8165207e2e520afcc75188e3c540838bcf02be1cbc636415f986e31bc63a8c470b520e8c3a88c770d9a057c8248c0b037e0f0417b878d1e1218bc539415f86be0d947dc8328817300dc62c91ff18de024463a805d046a311c5ba85f10e9202e4605904900ee0bcc18b8c7702be31cc4678c1e82bf174c36685a90746185435388690e1a2224443876f0eda224c78a887d115e480432181c1000a070c387844108961d6c12c8ffe817300dc62c809118ea017462380b903be47fc63785a90be2057c0f1c8891e2a461c35d415fa02208542bd8b94817347fc63785d7037e16a41d183ad0be21d5c28b875506d6143428381c5118238142d08c77179e17b43668107061e31ca048c03718b247fc63783ad188e17c43ab85170eaa0dac28685070ea207142e482d5118216842e785ed18e61a9c8fb8c77181616a41af8365186e0c9c10982f71fda29bc5ca840f18d90176623803718b247fc63785a9227617c41ab875106ca071402e8bb302be31c422691871e2a22240488c750b92383420c81e50b0e0b5454a8a5b1da6302c31b90611729024662385a9230e3c54444844d074602e461b886918e6078c129809118d9094e10e8213183e2e5480c8c0a83c71d4454a8b5518da08742078b9482bf1d5c3a8883681731d0c636405d988e17c40228fd503ce0b042e48c7500ba0b7c5e787950d9a1cc463b405d806e31648ff8c6f008a079c2e48c7517ce31c462385a907462dd489d85f10e921d443a98c3700ba31b40488a8b15422a5420784ed0882112c2758b95153a2a6454d854502ca12bc42e84c0812302443978c768123416436685d3110e01860308a5b121e18bc3c640618c6218fc48b878c806f44ec03080371766307c1ea85170a1a16c202ecc37043a2e540af8c1e806f44ec01b805d00c2094c63783d50122178405c8c710b5217542f885170a1a461c78a88890d7e078c16f8c370426302c43481e918e51afe2d491871e2a22242268c750ea22f3c2588abf16c218dc2fd45e1825e307a05cc23500ba01841298c6f0b5217c463880b918e6185435385e11766113478891868bc301842f040b980c202e435dcbb30bc3094460f40b980c231c411a805d04a631bc2d4803707aa17c428b850d06be00cc2269187105207a43d78c0b042a2e5401f8d45178a025405c818320ea06b40d840918b5217c428b850d0b92307c0978d4b18e22ecc22691871052225420c8235240231cc0f48c0b042a084c04844198b92079c0f2803f186e08745ca4091972a024461b425387aa42fc03083d50d7a1d5c2f185170a1a1d4c351847b0512307a030c05d22760f543ab85170eaa14343a981c517b201842df85e30b42004c41682530d7a1a8c23d80b7051203cc613835f0ea611144cb8e3d1211094e3ab87510d6e19a2030c05d00c21114223825319062f9c5dc42538d762f6402e8061088a111c360913b07aa145c28681f919062eec2d8825280c32f6402e913b0bc21afc61281f9190616bc2f88da3182201848f7841917711afe2f0913b07aa17c435f8b53083e00fc43580608d7f2f642f086bb1b4644ec0fc803707aa145c28686ad182608545d08d4508f51aee1298bd88bc32f643608c2517b21b04129c3d50a2e143423d80b7180200dc10a82528b6301141288fb508f5106680f918684a735145c441f98eae1d448cb405da2760f543ab875100ba313c2df81f9235231420fcc05d189e311c1ea87570a2e14343a981f90d4a1aa46298c1b0bc60896351828908f507e65ec862700ba313c2df8c4722761d5c1b4875506ae07142f185a10026079c0fc8bb104c6112435f899483f3017462785bf083101861ea85170fd90176623913b0be217540308bc300ba20d44458c1b025e41a4628412f8eae1d442e282530ce1018601b83d51a8a2e3c10a8c07016e42fa01bd13b0be200dc6238061179a38340978c4f0baa412c0fc8bb117ce314435685ff110e3ddc02e8fa71785017602e907283f300dc0978c4f00c22f340248c4722760f5460d8ec718a211243568a930d8242fa097c03722761d5c3a885bf025e31440fc866880c300dc89d87570ea2018462885c50cd21ae45ec4061806e311c89d85f10eae1d543a88753038a189c0978c4f0baa169435685ff110e018448a8a8b150a2a2431f844914b22ec412886cb044a481c7c98c570bc2301a112c5f10ea217240ee920518a9018601b812f189e) (ReplayFast.packedGroup 6 0x262c468886f03f2140445886750d221a544c3898d126207a41c9877484a70b3c129898886230de41d587d11dae422c82f80a32026189c2338982861f111c2228d5485e7233482f42e18fa23b5c21f84b11dc50b3e167898305bf14cc0fc42db8dba047488642cf91ca34ac3c3898a84b30de412c8983059e239480487d110de22c42bb8988859f09644c182cf06f214c44c384e91312159c43787d120122392167c25913060eb41d7854105b6261c27489890a8a0b3a16dc541075a0ebc2a482cf931a11e4348898b1a56239212cc2590a820de429883ad075607e429989890a8e1514483898d1c2e19cc33a869101a623944c584971db6356c7dd42598a620eac0fc853313123a1c2b3425386f215ac43787d105b226120fcc3af07561be42328627014635520f4c5410a8e151480789071b2e26320f2ce79097a36ba0f1c4030b5200b47bc8f8b00a504be1888e108173186c30f8296812316142c7866c810b44e4064405380a603ec201808480c316ac2ff405d86ee18dc2918760809b186c8a88668806f44042b34027809a00148368d50800b009c002888108d2307a014c71d09b5009e0308037000a009c014805d23fe3d8c5c28c8280bb01740024029800a009c01b802900bb318c5c28c1c8053001405c81c5000a172c16a8c01000a41942f691fb1a46078c0e285cb05aa17dc048805d0a1a0eac28387570a2e0dac460812f05c2009c01b85cf0be2015c0148085065a222c85a41e3800a00dc5d08b85171104be0978b89025e009c002906503c617d460e41e3825e009c0f18f631839078e0978027183a001483285cb075617c43ab851706d6143428381c5118217b48fd8c191802015c4528c30825f009c01b800521da2e14631840718f9009e00280b907aa1d5c00283ab0eaa172c5d48b8900ba00dc00290650b9e348c2f88c2717ce2eb4013812f01223e1a097c5e31856437c2ec405d806e03f46138be7175900a62fb80050b9617c4014805d17ce022c5ea88a51c0a30f202ec0050b9617c401391db1c0a017201bc03703c62e24030c1e500c101765dc8bab177e26fc5d7403780ba01ec0029065025e078c7b18609084600da0f1c0b9000904be02e807b000a41942fb803707ba108a02ec00500ba02e6234888080bb0014832805d0bde00dc20384130b9e348c2f880b90d5a169404885ff110e3ddc60e8f6d180102e6002803708263092048c07b06d20dac1af82db233101760028037080e42fa01bcdcd000b00dc0488d9900ee041c01b91ff184a071401b809105aa168c824812f23fe001403d805d0be21ab460d90b31e2a22242bc9199062e30c42e985fa812302e460d805d025e17c4002803723fe02e461286ad21663c544448090817304bc01b91ff000a01742f880b9189e00b42d784451ef220a442881e30ea21d4c24d849d0ac21a943c441e3806e47fc002805d227603ec07e8bc723de2ee205cc12f000a017489d85f10eae1d4c35685a503c6301c2eb821500ae418405c888704d221ec2bf81e908922ec46a591ef0b0a2f0c6fd8c530d821a8a0f4c2f3006e47fc002807b227617c43a98a85152e10942668c570e1213ac54841e380ba04bc35680050be242cc78a888920c2078c10e8c0520d2174c60b87351819078e2f88005025e017435690b31e2a2224830844522762a4c7f085d122e904be01b91ff075a001402e913b0be21d5c3aa81c503c604bc6288c83005a111c5dd81e9191617b42d085c9191a07e460985d7042a015c61391ef179203ec042832d111641320fcc12f006e07a46458077119e309a0f4c12f184e04bc01b81e91826366433a808c83d304bc02e81e318a2111c5dd803723fe320c002802d227617c410a8d93179247bc613412f83c6017489d8be7025e07a42238bac83d344ec18741e3a2760ef401b91ff2276094c002802d00f600dc8ff805d03d2109489d85f10b523dbc78a888903c609640fc83c10d4a47b212cc5a903c617c412c9011182509662d481e3006e00142f881c505aa1724646905901161cd419191591879078e01b800500ba44ec2f881e3043a08540978c3d18261cd403b88cf0116322c2e986ab0bf507a601b91ff000a44ec2f88517150a078c0978c83042a304c6cc85f500ee233c14082ce83c700dc8ff8005038a309461382150b8a0b546004037a27600dc0f18c63025e30720f1c0371886078c630805d000a01ec20f913b0be2145c286844521662a1478a8215111230240f4886918c9078e0028037188600b403d805d227617c43ab8755038a16fc12c8c630b5e11147bc8829112a078c11a82df18ca178c2d089830e7e107216fc6a90625078e01b8c4300ba09646318445000a00b42f885af1ef2209443d85bf07461d5c3aa81c5069e20b400985a10bca17a40f18c691812319c80e82e11869096689d920c800b00dc00291ff04b1001601b800504b32e4c030c03f20f1001689d800504b201845d0812f1711018616f806118fa0f061d6913b0eae1d540e285c5025e42842d042dfa2760b7c1decc51061f04bc60d42df8be2174402e86ab0b5217ec4448f151f5601ac89d920917ce04bc5d6406180d600fc0304259800a44ec129cc83025e3092002c1e50009041e467808d85021c5a030c40f0119001612983ad00ba44ec2f887570eaa07145cf8ba3171e169435685ed0746)) (q (ReplayFast.packedGroup 6 0x225c3b68b7b00e200c4051809903ea000402f81d710ca2dfc11a8ef5174e001c0f98afd04d23edc15181530d8e0fb45d085951a2e105c0238b8e800f0dbc00381bf03e20bf415583af24061a121d7c6170c2a32520fac0051706083c2eb806111121fa40188071110e21ec2d581f504d21cc47db8ba705e2068c5bf4031800a2e0c3ab85170a0e1d445bc803103aa21945d082350d8e0ebc335476d84de016c0fa415f8e82057a35dc74102be1d0c22fc08f0eb50a2622f86c10e861cec398808f0d760a241524767800a16ac2d38bfc8d77145c286847b000a1d5c3a985ed0d4609a43b386bb0eda2e9c5c18b7b170e174c2d5805b041e31723b6c76d0b5600ac10d878b110e1dbc43d846d18151e2e80886010ba6305a3b7c887111621ec196846d00a62f023b6c00517d22ff45ff821508da3e2482c46bb800a2fe46378c1119122f1c2ef805b173e083407d86ba8ecf31ec86a870d0eb72e6c2018c6c8e1b01ac3b347038e06117c3608da28e07117c04690be8df33e146378b9f07f23182046c08d1b311ba66088c0907ee302a35fc74309bd1aee6b18f7e8d7301ac81b46a9858e29a22a0c35f06ca0c9c039832888d30d7c1b286fd064e3dd20c2c123030911261f28f5e888b0d841aa82e6875f19bc2e18464875b073c11e4305801e3f6a0dec1bd060a34c42228d2e860b11242268e9a837b3adc69a84471d4500de0de85b70072382a00dc7391a8d004e00d8013060a25e4291854110da3b5401b83ad075e1aa423c43058026238c18288fb08d21e0c4b884970ad621b476a86a98aaa15743544541806e0eb41d785670a8211e2354c981120a17c44b046a7872a3efc848464980fe040a321c5451bcd190624b862f87264002167c13f059d0f062a283c08c133e742b245fb86ea0b622f8c395212117962918a2e8bc301fc16141e99dda07a410588208bb30e4c46c4599800a2fd22c9c79b0ec106ce1b481b288c70fdc2018ce2877b26640ca43ab8a52128409288c483d3389c1078e50806f00dc00dc9690aee006a01bc1e9006e14844aa4037806e0eac2a283bd0ad100de33a83ab08c600dc0f488e70d2a23741c985211979118e0f4848d12a90eae01b877f03d2265c35e86c10d721dfc1d683ab0b26263420f846300f60eac7348e590ad6113443987bf020a23ca2c9c3ad075612147338e5907e6397a231c48d11e50ef601b867510da3b442cc4317871e3d920f4c037075e0eac1de859308c635e401b877f062e147401b86750bb207a434a843f11e9176601b86750d2a10fc49945b59dfa3b2a2c9c037077a189c32f85b512f2148c2c987608b6b00dc3bf88bf1da2260401b86750a8a16663ba83930d2a24ba2c9c37712490c162b09014806f006c2bb8305006d161e31385359cc615aa01bc01b0aee00da0d9c00504bd00de3c485990b2606cc2a886a3006e06e20d9c5930b321a8c1d783ad08f61d441448c211de214d42348037036515e60918302888318d435843b1a1de415a18bc317135d0c160098968806f0eb41d7855d01e611ea009c7910abe1dac1d68013076216d400d873f006e258418284eb09ca25342488f710b0d00de3c885b5003616bc33a85610a8606ec2af875308d215e44bc8955006e110431a8e628b9f059c6b34441891611022dac77f12e115ee292857a8b630acc7a145af8e5e433a2d2c9f9091627d22c3c3ad0756161c74e83f30b1f0fec6724587875a0eac74a82f31d5116062b2884710e509060a0824089eb049427a457b8aca3c3472b457982f614ec77843bd8a720ef224ec49d0c9233822b8c133032d14061c28196899b0dfc17544af85660e6c70f449d94960fec2008e7c893712f46e044698ea205ec29e8ef088973c342b54441892e239a21fc393197910664378ed70bb9104e1cd85b4878312342b443bd875e0eac7a0431783d223f200dc317003625321b5c2ab1a9907960f28e6085db153c26e40898f62038200dc01307de006c04482ec8647475446443118fe612d2187c8ab0dd10c164c0871912c10bb61d683ab05da339c67783f119e50bb61d683ab05da0fe41ff8e9685db0eb41d58e9b07ea3a9a167c547071a0bb20f4c1e9202a15dc1d683ab060a312c1674305875a0eac7f242f3880233b2170c2f3087d070e3ed9026838307040e1878a85bf15ac12cc86f0fa242620fcc5311b1a417a0f4c1f9064615dc2ba81e918da31ac2b88ef084a70aac18241f983d215ac0fc825307563a1a0fcc1f904b221bc3e88ed72116113482f425983d215aa129c1e90ad607e443782e1131d07e60f490150756311c62282ce83d307a41bc8531062e0b7c0fc84eb09da26844cd84a105b2048c3e98855096907e618b853104b207e41294259862e14c412c825390de13ac129425987561f4476b825885bf14c41d5830f06220b7c4cd836b10de1f4476b908b20be028c3138467131d0dae1d685670a8e1514485899f131e385c348899d092e23a216fc2df131d0c460f483170a6245bc170886f06d613ac188825384a6159a1b5c4ed062d0c8e188916f13350c5e1d583ad083a006c0098086862323c4012893a859f15c42ba8ef084b3422c82f80a30c4e119c84c898e84a715142a18541075a0ebc4d284790d22268c24b88ea83f30de43e88ed72026422a0f4c3ad04b20b3c4c488e504a6123424b83111306) (ReplayFast.packedGroup 6 0x1bec09381b085570aac1664127926e23dc4ba81270a561b943e988551eaa257441b894310420daa41bc1c703960e640a98721065d1bee4178011004204cc2c6859f0f0a1bec00c81af126e25d448086e5109a35a441b8158909b05044ae883789d23622417c125126d20a60408170824f23dc093895690430cd449b47f382f61d441c28ef88fe31c8c78e47ed872e0a6a3edc06d00ea22f23ebc9fd138a272431a89ca8f971f2c6558db302ce35923e5c7cb194605946bf47cb82c6058466e47b1852e075414847af8c12040a3cac0570c9a178c20d40cb852e3d141334015802a002c065478b8aaa0f6c339476f8e9614a440c476d892615aa3b3cbb708fa04dc33a91288eb73e74081474f89d63f623a4c5430c2d1c56254814b09bd1c0e00e801700251be605690af1fe11ba629e866721851aee2a2851f0f361772355c3db0bb51aa63f984b681d708a405d80eb1d9104d60a0813485f31a6c34b805685eb0be417a8e3485ef36c417b8d9c8d170a1c15246859e923f62335c3f70932213483946558bc63ff2326c61b0bda015a30bc51f0acd16862a685a08c2b1f3c45f85d68bfb0f1406184648baf422c82f80a30c4e381a2d0c3951daa3b44791877501a619d485145998942150c260459386ca1d441ab800505ce1bea286c0471a260f4c2e387688027004c46d446d8026336a234c0130ca9117e0098e8e882f004c87343d78026479a1dfc013220d0ec60098c02875f004c68f42fd8026327a178c0130f950b5600988a08543004c85642898026340a141c01320e109a600990fe84cf004c87842258026342a0fac01321e907ce009913683ab004c82841bf802619320afc0131bed04b6009868a8213004c38a406f80263fea02fc013204901660098fa480af004c2d040238026008a028c5d700ae16ac10b802b00a215fc19a8267202101462eb85ab042e0efa01ac6c507ad00c619d8f4c800f00c439781bf0212001c02c805f006200d40478b890806307a01ac5f706ae141c01a86e9181601c4201806f170d00d639c876702be00143a887530bae3c6435286c70bfa222444387e910f600d40458bff18ee07542018bbf1ada2e9a01ac36506be0c9c0af800505e201445f78c3f17b600d403681a31e4e2f2a028c7530ea23c6435285d70ece00141b2835705d2057c2838fed0fae0144037812d174a0b1c5c141bf800e016402f815f00620d7c1b2872f064e06fc6008c1914da0bdc61841bf8a2e14343a887531e321b0423f4109800e016402f81be811b148c2a2859280df411c0fa9037032d017e003805f00de43dc2f781f280df001c02f80310212145c286835f06ca0234037847a83eb15dc0dd405f80be0a0c0fa41f78a52231202fc031000e04240478031000a0d941ab80070e720ba402c85f72332017c7c28a6880bf1ce402f41f5800e07ce0188109217d07c602083cc821317d41b2835f196240d2046c10906520802018c03103e60164003800506ae0d945fa8c390b5608640f88c5f1fa222243f48f6717a2382404641f180b200145fa80071872086401881f303e2071c1ab836505aa171c046c2e9011a29a2018c1f303e2071c02c8007187231340fb82d503ea22241128ef517c205940184225800a2fd461c82190b5640f464041f5800a2fd401c8c39043216ac78a87e903ae07d404641f7800a2fd401c8c39043216ac3aa875118be36447e882c1011a222478a86fb03eb170463e82a118d900c60188b9a83e7117c02c40318062308a0f8c059011e1d6c02c8007037f29d40afc005037e057c5f741bf800a08641098be882bf08641078c04811b30e41638c7e80b3023c02c808d218d04b65d3800517062e2c1af8365170e0c9c1058a64811b016404680070d921cfc39b8be50b3204b489183ff04d63132096c00506ca0d5c1748c3918fe085c354408d80b21cfc61140618eae1d442dc866880bf001460c8bed058e30b202ccc25000a2fe40038c3b011e2e7c10b802b00b2304402b805f0df2018464487d70fe21fa46ff8c870e7231ea030cc3b1dea452202fc007011e0164608800518762fe45cf821706be0d942348c8900be3bd45f183251b95017e0038c3b011e0164608800517f22e7c10b846919121d5c28b850d0ea642fc36085eb044901665cf91fd00b222e42678c7a80b330ec5cf8059000a0d5c1b2805f00c238241748f4a80c347cc61d405f9876043c8f94059973e318402c8c4f0762059c5e9805f200e2ee202fc00517f2085c637874f1f164762018d0190119001e0af80070e761d9a003c0070e621d0c640400782be1c0c35d800700be01840188889202100c60f8803102be1c0c03085d7037e1fa4096887c83e31c0c35d815f000e017c48940318e061aec0af800700be00c43a98701164d04b6381874105121aec0af800700be01843a98a8d0bae00143a48601110e222c43d832d08da1a041138c7317f62ddc01581d710ca014c1b7812c80bf001410a821b17d100c6003815f0d761d043818289000a00c45fd8c150b56015c0fb4031800e057c35d800503e2015c02f80310e622ffa0f8c70300c31d0c606405f8ba2001402b857f10f6221c82c80310e762ff2018c5ab03ed001e009808f02be1aec3a08703051200143a48b89172a2e1c5d18b8316e6175c35585ab041e018470d8889110e2e4c78a87e910f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4612298c767120606bc47c853102e61d2c1d483a70f32206c30a89528ecf1e143b3479987460ea41d3852f015e206c4218451091e25ba3b3c79912ed06863b380d30342217c3f186fd11ae1fdc1ed87e1a07646323ccc7810f3215344bf47998f021d2c0ba83a9074e25fc1ca8799103223443ee909b033e424437e81371142257a3ccc52912b11e5631a905e83f318d40fc476787b61d9a364c3a9074a0504260469580fe0ce40b8468b831646f4099464d835606b2302c025141116de11483530572097c4798045003d133615984cc89ef14b41e041f78bba07dc46484f71092185a2cfc0711169166e1058e2a803300e400c420d841a075a2cac5210781163622a8427090511b64788f708423084466f820d1bdd08461058211197511a66e882171c710d26024834888bf0d6477d43bf8aa222321d8c7850cd10ebe30d90b6870f169c3754011802223aa193c0110c990be600882f885fb00443ca42f18022437216dc01108d90b5600884688543004422f42898022229a141c011077d09a600883b084cf00441d741f380220bf20e5c01105e1072600882d4838f004415041c580220a220dfc011050506de008826883570044133415f802207ca096c011037d049e008815e82130044096406f8022042202fc01100dd015e008805e8047004402b401f8022008a00cd07d0b6e1e62008c127122207140e3801f00220064043874105a1049e0e481c70396049c19381ab036d049e00f81c7122207140f487370d1e049c0db86050355072600f81c71222071439681e8836f004400c8911003e021c48241ab92220cdc4a141918e32433a010c3931dbd007e0e381c90fc2008414e81b705b61a541c3890111be24844be801f085e06ac06982851e46217c89e87e30dfa1f3c46b8f5b11ee06444ae87ad1152250a0d5c38712021fb48558943028e257200fc7e100420a74490891111be06dc0d5859b0b1a071c00881c5003e19c406689510c7e02c468d8d210d92083c69b4191804210bc3f0869503220a148554387838e07241ce9110832314ec0bd842f0b2a1634008859f0396463400382250322410479042db8efe00820dbc1ab12e900860d58021104e06dc3f090eb054d06de3f0839f0ea600842b082db036d0d9e31b8eda80431f840d585950b1a167c0e580210f12414c47680250ea60e7c1128367036e43ac1c34367804206ac3c487530fc20e7c16dc907054d00860d58975054e237c4b681ab024e1f842cd858d0022072400c8021003e244416d81af1202021c03f836702f60f5c68a868b050a224c0ab90a3027e19a44a88635195d0d9e0e38b8706ce082c1078b8b0e822e7a16dc8df11ee217416d47e18fc20a92483c17b07023be23f0c77f12fa06ac14f81c9038a237c4ba8911121e0e0448389510a5a1f840d78965091a0f0403f88730f7e451c08247e18702244449588df0392071448080dd21961f843df807f228e03fa487c1ab12ea243c47b83790a62237c0e481c512a22d8c80480af0fa235544378627078209944b2837b024d243e32f88f7122206ac4ba88df23d6259470380a300fe45f406986c12145241e063865f120d242e2a890d89213125c7d44907839207141c08264835706ac46f4905838e0714417425ba092096a18fc31f06320db247ec1c5004608bc02c8d71040923ee15c8f0091eb172c70247a98c7e1ea2479c29d1ded01561c2805491e3003c005815c86170c54185811a91d70ec484b48e987b6410a3f9cd8102c2337a1d7c33b075d142e28587f28b271d542c945fd8a7617f20c2c52b0309239e0be915685e70ff417948e5866a39d2456c0b71159238e35b91d08e2b00f483a47038ab21c52257c00f0e050d5e19d84ae83eb0d6c0fa41b386ae06ca46ec6531be50d9e0028b82834f0d9c0d3409f8642027a1d7c397075d0b562aa82d48ddf372437748ad8bde3462234c2a108d10d8e1b188ac91b70a0489648d986ee44720f9c33b03e501e6077807883eb0da40fa48c583321e42461c493092e2a22460c3851a8e199c06390e51c1a42c2457c229235522a60e391ca914b1d448d14501873e0db20d5c7850ea206ac1c1850120a63be244bc545194d14063c281bb11520e743c18501114a225c49548a58f0a2592280c1ab0706140445447f38a2211bc26d41ab8f0606aa3f7c04f004906ae008801f114a03243f987850fde1e140dc8011003e2294066842f01921fcc0bd819303221d442cd85950a0206ac0d486a31a12146a449c38912860e5c1cd889291531e140dc48a58f0a06ec452829f0f0a1fbc3f9437186e24022452c0110032021c3c281bb03721fcc0d48ae49143139c852468587b61a123f6c1c703921fb244bc7f30712225c4b6897d092e400244bc51f12ad224e49588df12da24048b2897c910b19fc894487b82420ce41e848699c52433a16dc37b0396071417482db05cd219623a83db000d217603f87410022006404381c7039607145c082d1054e0a940d89157173e2e0c1078b868a0305f42804853826e1302428c74d044619fc849484d83523e8241bc78b095914063a983a11df10bfe29e850085ef0ddc5fb42f5906e0bd417b8daa85eb0bfc17a8e26906f395417a8db0905f375c665820d1c4d208633482648baf1f4476b85d68df7060c0d8436b833206c2166c731065d049e4ab8785105e) (ReplayFast.packedGroup 6 0x35606a807f14f503565a08a490f022d141ca8b2b0c6a153424788a30cea110c27685510586034c06a80d908fa11fc1ef8427086a128c2058cf70b860ec2251c19f14920e5431a854d091e228c33d86770a5a05d43a584e315e20dcc2ee8ed9117e231c2fb8ed11036211c212909b0d9e128c2278d43006e0652271ca4902f6057c0ad8b03027e36da221cb2b0c6a123c58f8b2b166a0ed42bb8eb71b923a6a1c5cb41149227ac56c917b0f022d121b4c1af01af035c59f4323853a22ba0d3c3991066069c134851706d2367a06bc9eb1686148c0dc80d7064644948ad8b2b15661234406863f0162231c464884710923a4a191c5231682125c14b8ab31212017431b84f91fe6231c42588471d4a2caa14bd0eb0f11035e5a18ad901ae2d0414b8af106462acc02e88c7100623640e78a7a86470a5c57881b913d62d0c29180d711262b640dd83231656439408e81f716690c8e1b98b41092e110c5fb42538716094a14bc9eb01ae2d0424b8b43052e0c8c02e4297837227ac5a1852301ae224c1d0875315b22d0424b81bb15660a5c59584e3088713e40cf8b410c6a256c2918b350ad614d4436886f10e619d433c867d101e211476b879f219e113c75e875d0d6a1bf438d85b3076a0d0436f8b0310fa2224221860089c72d0c06b8b4113d606e40dd84970a46224c3a983a115660a5c595863515b215a45fb886d10e60d04407879f0d6219d486786fd0e362c0c53d8443866e32a214bc55d21ca14ec1698129036e07140d3813ba31219ca06bc77f15b206e45a181bb0aba27ac2918ff3168a0e4c06b83771e262cac29d829709262c7c2218af10f3604ea221c53b0886189c04644438a46037c1e18cbd0cea385c271804e852f148c2b48f6510de21cc33a8ed70f7e3c943b080d30c4e42ec08040d7968a2acc8f28b2b09ee21bc76b80d715e204ee2ee8b3481af067c5a283931fe62acc8f28b2b09ee21b476887730a4612347b286830d0221cc3df886f1dae1e9c4ad844306820a5c081810501ae036c0558b3502763dec31d844d09661b3c2518e0a8277067c36686e3107e210443187930e1e128c09d4443833e2d141c98ed10ee62acc8f28b2b12b61d2c3b0875f0c761b3442082970206041406b80db0156110c3c98177166a128c40d429780f61fba065c29d04520e041ce817d2152180c6d48109052e032c0949115056a144c65b48a985a60df4159833b1baa388425782830356394a0d3c269034e229e21b8d9e82bb445468a815c91272d1456c8641168121a624b848d16c921861b98bf690bf19d476d45e181ba0e442f0485d825a16da32ec65d0aba05f46a38539219a10bc6cd86d10b8e03140e382d520820f7470b47f78c2222d23f2c3ed002e12b23f0d0cf08ee0d1a3dec71d0e26008a2fec6630ed116ee051811d05fd14362ac817b085e1e2c28d85fd095206da228c55900be06b21d4c869068d0e9e1ed87750ee619d437e87e0874b0e142288f910f7a0bfa1d1c0bd0186007a188c5bb0b720152103d1b308360f0c0e341f9844600820cfc19f03f2081c188874d0a46257c2a283a307520e941d38d1d0ace21cc41d88e123a6252c27583db18b50c460cf895f062225da228c04b1c12371402a44058e720152188c405023a07e4103854506222562202c50d03f2081c2a282ff01461e0c4b7845112a6238424b84051f761f944a5445188a22382188c3a30752147c18886168f7b344c02a434b88ea13920fcc50d033e07e41a5897f12ee259c4af87bd0efe25ba3dec5230e960ea41d387f70f7a240a3fbc719219e19d447084970a6a189c31a863712a6431449147e581a61e2a3dec1750a8e3472364c4a9029604a4810450d83f206ea228c3a3074e14842468450833f067c4ac44ff870a14f428682ff009641fc1e985c300a9067e0cf820783f2259a0cfc19f0a9212ec0fc83a3074a147c27f820718923104277840f0f7a2e32103c19f09fe147c2a484bb03f20e9436484ef18b6081c3de8b968d93067c27f851f0a920e9436487bd8ace0e8c1d483a510da21bc42c87a70982058425a46c98d92316c20a8b908d93101c2058b96840f01ac10384e28b030cec26644ff8a3e15243a683a9074e3472228c58108a1067e0cf834b09fe1b2448681f91352150c29483a9074a1ef43f28749127e1bf44368859098204dc0a2894907320cec6f547e587520e947598f0f0e911b2629487bd12721f942a186c90c2d1f960fc802511dd1b261d483a510da21642608137028a0d5c4a244ff83f20e8c1d483a5134e26b42a1851f0c2e21b443788590f4e130425a8137028a04944a3835712790d2e3be897e833f07e41d483a702ea152c0a086c910c21e743f2819f069613fc28f896683f315dc0fc878712dd07e60fc894b11c212540fc808107460e943fb485b8546475a421c42f0a6605f42a8909701e6428c339869f08e6135441cc0070a351fde6798ea720463a6a3f6cf5d1bea3ae23dec3a3075217743728f828f330f341e5800b040d101604083a3074a041420288390f791d9e1598992878f0f6c2ed90e1176e129c25486bd239a071c1e381b68a63216c26041f991c21e043b3890312fe1e144bb878712de13b40d788f90a6207e42a489530f32257a0fcc3a3074e123c0fc479987b61d9c481878b077e068c079867509c224b430a86fd0726)) (q (ReplayFast.packedGroup 6 0x16440c5808f0f9516460bd85590ea214f420286630ca21ef439c88e10e7e1d0c275878305fe204482388dd009216444768511094e13148c581d50ff22a0a2c8d0970b21238625486db0696146c272846f03911abe0d184cf08fa19d429a8b4e845b15840dc86af0459229e1f2871d09c108b62ac8381120a0f9c1f288d90e06137c46e84a70e9601543798023018208b445382fe91b31c4c39388d88d5f15840dc814b02a2237447084ff0f060e242ac89110b4a1aba488c3db084246cc39b860b11b119361ce864c921f129c26f490d95f22cf45a88907824a07da482c4e123661c9c38e88d88d5f1abc59e43898ac20e243748903a3ca1e22477c6ab000d232606387890cbe119a333c1510346017c285c0592009006e6a386670ab2006c393870309be3d2c8934449a1ca06e433380c70a76052c7a58f56871344042b081b90a160e240d18449212a0f0443688711da21f2447780c10a8a0e4c3ba8675026e0e041d388c9023a3bac0cb48ef82a2052c02c88ee9203030402f48c982d602045758b2503ee2c72224c56122b61e221c4c50b0a8a15840dc9097120240b44198389212a0f04224886d10e621c41ed8e011da220ec3e487750ee619d437e88c9011e0cf4481869500fe04948bb8b0092072a0453c82ab14d924062b081b9212e142c2a280d3212a0f04436887307263b443df83a711ee040c47cc07f010229d247bc4931be123be0a5838100be04cc05d81970a0a0282285c56103720e043c188ef02a6052c0a881a50346237406088e105fe012485886270cc619443de850b0b230a94572450b867a1e0c29e87510ac206e42ac817b045222941228591094e20ac28d829b0cea142c275873f0b4a1fe429a8a7e91df1e0c2b081b9212e0a94477883306b20e2422483db11ee023c0608ae48893151484a886d1da21dd4224877291ef0f9c46e808709522b940c5811a91df1e0c2b081b9212e0a9429e8559070205ec47684a7095206dc06082ff0d1601241b0822d2162198c3de802307ca23042708393071e1d0c4c98ad091db1d44475c47509ba1cbc1a548c18e3a0f9465c88c091c3030446fc03d05fd2376099801f01760bfa46cc74b00a923061f2905519790c8e19188c08d5f2ccc6ac8b2683a702ec0e944498dfa19d47af42d5a10a0b5438e868d08910b5609682d50c1a1aba464caef15da3d7c1ed83d515d60ed48e943c1a3ba2b7c5678ad707822b5245acb3116521774576469384520a7412e43a789d60e9a1e0c5dd1e160f0229fc6930a7d22be1ed84209157278415589d8914f012413242ab866a0aaa44ac1b702a2224e02f887d80b2229a434c48f194d218e097863b02120a4a408c017001604ca088c6750a69007600e8111102121067b08694907f3cc406f483d814644ca40dc78501a91fbe06a87850625072e21786d103951fae46e802286270c4c3c180d48f37393c00f41d38182007a0e8c1d103a6128a189c313167d1bae33a8f24899b0d1c7298268862706e44f586eb06263fcc5a08497168a1e6c2668af10ad621c43e48b35024a1a5453d458d824a05b2266c0d5156627ac24b8fc9144a14f41c287510dea39bc313858d0676388c15984cd1c4208bc141458d81aa2acc4f584971f92289429e817b0ea22c0c1c788a30cea157407990970b1a10bc3d0d1950a36045c8c4458d956603544f58b2b013e1484058859505fe21bc0948845231216323cdc8930a3e2cd23c6c22f1c42004a11fc0b10c7208fa387c08119a50c4e0dd8b3f01aa1c3c46089eb0f1a0c4c0dc479387060e740bd82290c761d4407580f3212e004418f80c1053613fc17f81f300920c4437986630b990c4e189875116562d147f985210ad221c43e4817b0f262bc484b813714f61e5e03f833902dd1e4e1ce822902be2c0c18b867501e6425c14d807302b91e360dc90eb0e1d1d2e331865100451c3e59f89eb01aa1df444985210dd22caa062c0c5211d1bae3be80d48d9f19e431586b086271ba4434419f8b5a067a183c30711a5067e0cf83128cf71f0c30044a38946180206ac0d5168519de3758645915613da31dc7551e9d18a6322819f912a18a201bc19f006d18ce0cf87968013067c0044629833e20f2300c19f1081160e0cf858289ef067c41f44e3833e1e32251c19f0f25116e1158268888702048a0440b9c0e371479943b18c6a1faa1c5c67f0c6a123c44d86b106860cfc76e40d581ae1e1c06a42c3810246ba06ac0d503622d044f580d701aa28941c5855302fa34ac5958533108603cc84b90a30ce60f7c4118ab30586028c06280bf1aaa007c313811701be116c1e1875503e50e2e4f58a2516821e045a2882315662b6433f83930aa634ac595853312b610bc2eb88d10f76227c3b882c3014603148458d550fb2189c319862911963b8c36e8b35024645bc578836306d21ab41bd855302fa0e2c28d915305d60bbc3a082511af90e2e15281b286d3067c1b486cd020a1acc03f85d31d9e41621b4c08119910b0e6958b2b1c0e189c82f88c90f42426459a40d99de63c8a06ac0d70f0e035c1b4838b01aa2d041618a490f022d142d088bf01b10b0e3138637218a2aca06cc551166a14a42ee876115e20ddc1698ab3018e439486280eb1e660a0c6e280f107be19ca06acb3501ae27ac1b48b410716110c2768b2b0c6a123c06a866f1d6d) (ReplayFast.packedGroup 6 0x13ac2aa83db0c22081c34e40798926121403c405f87b615541e3805f01d239b2286c151086114060208f68886306dc0ea43eb82fe32ca1c1cfef04c909d61c186f30bf9006e00d91ea83bf0e0c30587370e961da20eac1d5017e007a0c9cdcd1b8a099205ac423083a16f41e940958ea608a4280402f8cca439200dc02f0efe006a017c561005e06e2044c53b0a1900be017801b0e32433c1a383a10aae0e042b090fd01de11dc33384e50a06129c25482f903a60714805868f007a012c2d281de80f327fc45589fa80db01b4793402f80361584044801b0aae09d438c877f1ea600bc2b08e150eb606e40878f530aae0e8439f815302a219343a1887500921fe44db402f8ac20fac281874f0ac20fac8728381046a16943ed802f099e198c45e84491f6d00be281818309b6360c7a881930346066469891171abe00bc04a8e43016a016c03c43eb870210c40cb42758ac209d4218801b04ea194c1f5875b0efe43942d28381032e3d440d1808f20c51d6e38c85570ac21d6c26a81b90ea605ec867846f1e751d6e38c855709b606e4395c1a31e91194e13a83810ac2133c32984310cc7065c45e81a31ea1194e13a801b07d615840dc8e15021e3d4c3bf871909760e8439f864d02a61ce43a1804904121fe4461865287d71584044c3db037213ac38c85570742022213ac01b0e32155c1c085610cce09d434780c10cc613947a484a907d51a3e2ab81970a063d443f084e48ccf0ea40dc427580361c6487e855704ea411c1f38065233d09d600d871921fa1dfc2b086650b4a3d7433181df8ad621b4402856100361c643bf90fd1ea6155c25d84e51e92144425384a901a6462c0dc867505f21cfc0db81df0e721d0c2c785cd0c4e194c0f6853504ea2b8a332c53b018e4202044c15308921c0c1c0817b09b640ec28181970346224c09591b308420afc04446638fc206e2329c2a510cd0af615e8f008c9b22540e2415582aa053400f432f816e0cba026c497091a2cba00dc01b009a27ca150c71d11b101362b081b9003619344eb89e9009a279c290854505421e0c4f7909d091621c431787c913a20494329879313b9194e19a8e3f02d919362b081b9003627a402689e70a421514150853d0ab2185c4368ed10f0639bc842838913de1d2c4ee8643071e274446080f301d60f940a8828311910a8600d864d03ee006c3268545009a43444f382a113ca12142b4865190de3b5c1f1464d854215843c4850b811e013a1c4c33b0ecd0a862b081b9003627cc150902d0036013486885450c9a159c37e886f1dae0e241f1c9e913e217744eb438989d60f8c22483810712470c0cb43e38e0615641c081ad09c23df4285835b07c6074c0cb80a105050a8627582a102a623a2150c01b054207dc275804d21a2193437e81a321490a8600d804d21a20a8437e87210c9a27ca150c5610d9213ac1c081a903461384285807103a6065c15087888c9b42341c789dc8a17140c6b945058cea32f2218c449037107de50289db024a283c50281f713b50fae0db81b8865f0acc197435f8cca194c01141d58a16007a044d1210d5d01e604487aa809b1ba42b08902803715840dc8559009a031c00d86c905a6199c32690e50a760e048428505035a0d6c3289005050601e41f183eb20823e7c329843108d501e602690e50036031c28285610372156436482d30cce06b41ad900505060e04326865106be421429d817b085e1e2c8ca851b2082449c0ea808f00f1141600d804d05a615840dc86c9036d08b637a8d46809b15840dc801b0d920e04116804d031602ec06081b70a0a23722c8c74309c111163ad856a854304ac1c0817b00e20f8402c86030a1204b4132404d845a15840dc801b0d920e042c8804d05421114282c559035a0d6439c874305d50a861c0804d0ac206e400d822d0b221b2415081b9088b11140ed81b6854315641c081970a06137c26e8505035a0d641ad80a10cc60f9c15046638702076c383872b05dd0b56393873105d501362b081b900361b2409581b70ac206e4116804d09d63d7400d859105aa1e22026c5610372006c364812b036e0132284c00522f101362b081b90ab208b400d86c9025619342c88381035a0d6c32883d30cc60a8416a83e709ba14240268ee48cc702847be84390f7919461ad81dd22120a9412e45918d92156429e82ff0dea39bc095865109d61d0c0db81ad0d1e2e742c846518a7a39bc32886630f7a42143a582ff02561bd43a886c90ab205ec4828f7d07d6179c14180590e8e2134050422d845a133c2b081b90892068c2ac838111c222cc0cb458f9d3a0bcc2c78e9491c3158400d81b903460e22116c561003606e43648151034a068c224822d07020e240cb85051126076c22248c9870211240cb85050ab211ea32dc393199d11163c4910b06c2196c222489382a2017c02c80a0871304ac1c4444981762402116c53d1cde194433187bd210a1d2c37a875102f60bfc095828300b202847d0903b0bce1d1a00dc22d21ca031c2b081b90892006c4814449845a43942b081b9029611247a588c8871305440a58892845b0e24116890c8bb706dc25484750bb523762ac81ad06b23c0400f83e7176d15c628184a90ae110867a5803d08411abe305860f004516460478ae4845b15840dc83890f0608b427584050b4a189c357874309d6))) (q (q (ReplayFast.packedGroup 6 0xbf630d82fc87770dd437c43b981a6342484f404da256143c2f58684803b007402688f713ce007402684851c7501363c8801d229601341dd89e7091a1dfc1dc44098aaa467a1ddc01d009a0ee456a8b33165e151432188d71092185c59443b9891627ba1acc01b06b10e9e1dd83b909450d6621f89e683ef2d341ac8ab8807f2c244068aa6803b1e4400e91dd007e2b5456f801b13a22a8c10181e988ae203431f84f9081100fe00e91dd003607dc0f48545072615a4436886f10e63b4476b87bf074e142c2c88457145e2ca4372803f07122bb22c8c01d003647740fb81e90a8a15a443987bf072621b476883a70a162ac401f890707122a92285cb3113e22ae42858b2483ef006c00e877f0e3200fc1518153205a0e2487e80d30fae07dc040844483d307a44f9401d8ea2158400d803f0732054c81681bb003a1e0c1518dad19a239940b287431c99142e05882c2816702cc4e143bd877a2be2269cb070c5e2c2a21fc9f108ae270a1fdc6cd0ced0f6655b862f15750ef63178af48753028c0c243598c721ac2101caa301622b520f5d0850dee008a0f4cb5115c22aec7898b32839301447f1405f85060bfa00ec53d070a05f42aa80511fce06dc17f83eb086a0072022c1eb0092011417f40518076237a01fc05109d60f6c01f913500be07248bf8e3283930f6c02f84eb22ba44d201fc5610372014401f8561039203bc07483db0aaa06ec43f81a906fa1b24141874b042243f40e285030e4e080c0cb41c980a213ac1ed846880f329dc5408f1314c101462b081b9007e142c0e480ef01d2014401f801b0ac206ec43f807906fa14f414182110dea42e40cb41c9807e142c028817d003615840e481e90375072603c8051807e22ac02881c902fa11c41f3850b0ac211dc0c8878906fe03a4003801b037614f414184c9032e3f9c8eb41c980a2158401f83e70a1642142aa88b31dd20d1c0dd86f506fe0d6402a835d215634240e484370d7e0a0c887435d9f860c9a028c03f0a16133c45585a51cc900fe028801b0ac2414c0dd81b9007e0e142aa81e910fe06a43a585110db2027423c41e98a7a1df43c1855508d211f47a4840501221f8201fc56103720144455803f00be07a43c4405f89d6184402f913483d3155427591b307de06e438c819104120ea417c8fb102a2168c307833d0b9207a41ae8e611ce238b48c88e7886bb389c72883d91c950d3e2a2865b0ee907de58e8b25120e2baa01fc05100f21dfc2aa801b007e034c43f874b23ba144423c8675111e07da108c7310b2100fe02880790efe15840dc88ab0aaa11ec23e919b1e9219d43a581a523ba07dc47b8211011e00fc72f8e6719a20fec35d42118e621d0c81d40798ac206e445584bb0b4a1e2438c8209042221fc03c83a884231c6425d846900f31d0c39c808f10cd01464558e0100a20d7423b847107b6001c00d8561037606e443f81a900f21e0c29e83850b4a11d426984c90db2434c30f80550e761cdc735808f077a0bd4538407980a211dc2b081b90322034c32840518ac206e421f819107b638044558555003612ec23f843500a21e0c10886cb0ce237242e2807903d2023c4dd8e6719a2396420086ba80f301443c188ab07b61d0c73280791c7508463a0873f0e5a1cdc047834f10ce08444dd40518036155421f847f086a10dc1198eeb1a1215840dc81910376414c1ed80071c0222ac2d28789070a13fc34887690cda162418885c5032a1bb40478e671c9a38ac6688e5908020142376c7310e861afc38181a523911a4637686f3039110fe1ed8e011156006c33a88bd0d221e0c35e91dd03ee23dc21f808f1c5e2b943e5870e887f23dc3a18e6483ef226421f81f6917b11bc1ed85610376414c00388ab0b4a22cc29e84c91cc922ce1ed85a50ac206e44558789068e133c73247d78cde1f5c734465180360f6c8ee888f0ca207da447c8f71f76111404090888ca3151432885668f97223c3e548ab80360a7a35fc7310d7d0aee11482ba913327544e98907139d225e33f8cbc848701041e942139b0e084c6bb41dd848607747d948938cfe10fa248c4911401143e1ed850f07b6155489588931e921f823ded0e5018e1ef242ec5112315166e30d85e30d6e1a8a2b8c4e109b63f742b842bb83f60aec610836c85770aec0fe885c840301fc222403f8ab240b40d6803f02a208048f1403f8ab240b40d690d720ea00fc0ca859b1c99155e2ab90e2912b10d4855489387b622f23fcc1d3031605360a688fa88d3155423e847b207610d42f58fa284231fe410884688eb714543ad4875832a21d410c820b1c8921d6745820f1c6d21362c288988b7f145436c43bd81de229c1028e2f0c2616fc1de484182fe3cda00ac015206d1c3e38786bb94d22a3454586bb150d1fe61088cc68f97133c1f390370f951f8631086a28fb70f9c27047bd84ba3814131c2630b8a09723d5c00706d91b6628986d906d91d9e28b918d000d028600f81d301411d2e272872f09b917263a385c90e951d6e25386d92242008a3a5d1b50e8d1bbe09288410ac91a3e4088f268ccf28b45a88d01211519965148b3921322d32331cb4f1a562d4212cc2590c2d194e20d80410845193628190bc8bfb4264502405f9ade017a2e3c3cb0b8e1bba233c3b308cd0f1e24b889684c33734130437196662be41b88a2c840f) (ReplayFast.packedGroup 6 0x16544368ed10f5a21bc76b848d02f6028429082411fe6143c01f839905660cec03c8d0f1c42099c80b82eb05d2017c0094079891a14842ca886f10e21f2443987bf0f4e07a41c98e5d197a1bfc38286810152429c03c40a9923e2ae455880a914ad057600e87ef019602847f987830b2a21cc3df848d02ba087c15d84570b910aee24685210482143c2ca88710f92080e52b807f0672458a0f4c48d04062b7c0f48aa2843f087c03c8ab907562ac210fc59510e61efc2468521214e2a8c2428ab882bb2a9422b8af68197028400e8ff30a42159c4378ed70f061712055c9c3204e26c2050c521003a1fbc1208ff323d605ec1c080a1015612342ca886d1da21eb4065821f059e2c1c2698ad104520e742ae80f3212e180c0ae867503e63d9419f8bf7161214f413a415d84520a6c16b80730a2e057210fc38102f60cec159815f0e0e447c08a8399224201bc7a68deb00e605240e980591c4622940028820822b17ac3178a3a819700743f78ff30a4209048f580a1015616544368ed10f5a21bc76b848d02f6032c1678b0715ce134c8c08ad1161208a41ce80f3212e03ac45288f1022a007c369807300aa0a6c088c6270221032e00e87ef1fe6148412091eb014202ac3c880cb043e1e4c15d434f80fe160434a42bba3d600747f980a10fde148412080ab0196087c2ca886f1dae0aec53f8a6723022a0215dc229003a02843f78521048202ac3c883990b2a21c43e4848d070205ec03f80f3212e04dc0a7814902d605bc0e9811d0672065c57a8af70a0e18d418f90fb0a69087e2468521159e2b5c3778a60819712342908641077a2ce43778a7e815705ec29089b313de122c2b1886d10de3b4476b87ad0c8627744e8815f0f260f8a050c521003a1fbc12087830b261654436886f10e621c476887a70f7e1f243d6821f014229044a08b0901962b441a78e5d0d021a0c37f8b0114da02a6250848d0a4201fc0828445015202ac06d82bb023e18cc1d385830dc612ca15dc4a1096a05ac09e83a68143087c00e838102f60cec1598707223e1e441cc912100de03940a7814900b2388c28b8e1d0141087e00e87ef0b2616544368ed10f5a1e0c3c882bb16122b9c8ad85950a4221b4768848d15a20d3c10f8a6c85771e441c0817b07320f04114829d057618ec32c812d021245b21e0c01d0fde164c3c183c1003a14843f785930b2a21c43e4886d0f220e6443987bf10b212341c08393197a16dc5778a670cea01fc08284450146034c41981370b3205ac1ea811d233916de00e87ef0b26148424687830b6e2cec3778a808b77210409945b7872632f41d5821f14f1164e3c18521048226cc4f8859313ae032c4e88393211a1bf438489dd06760acc1cc8deb0e0e053c0a48269036e21f22c9c3ab13d10aee14e822907320e040bd88f3036602ec15d836d052203b42db45818b760412173c6f50b01076e1cc833b0566447c1bd817d224201bc6f58149029e04dc7a6807f02d604746ea82e70b26076c47e8e22890b087c7b943ad828a1212164c7090f4909be0748268843f159c4378ed706e61d7c2b188710f9221cc3fd807f0d2a0ce43d782c904de087a1a6c01d0fdd0b3e2a285210bd6122c16782410ac62904409886c859f29241678b0285970dbc19c81cf075a08ec051834d059517ae52682411681163619d86f5223e405c03782691bd509061ca82408a7f29445708b450a130e441204201a37606e202fc22f05c5007602f801d13ce1e448dd8aff04021df45999101212a21c43e48509212d080602f801b155e279c00e8b3104022cbc4848f530a8a2cca100c79100be279c00e8201201a23da100c05f003a1e448dd8aff0a7e2ccc2a291dd13ce15a443887c90b1a034c1008a768b1b0e747748509826e121453b44d7900e2bb2268ca2116662abc59485450a11121603f833702dd0d66028808685330cd42c6405f8f22007402f801b0efe156484b87f11e3a03cc26884d704b60a9c14c43178c722d3202fc35900be122c24689ee80bf0d643c8801d090a47ac02f8317016218245a786390ad62d3c29085ea8c1300743c88359090a47ac02f8317016214842ca886f10e621143df879f214e182453f431780be14844f989ef0a8a18e42b4886f108a46ec4ee8317071e19d469c86fd01e642ac4f484270a22113c1da874f13c9017e00d852113862aec2ca886f10e221143e491bb154e0c5c33a909701e604dc0a890ab084e10dc02f80a308aa189c348805480bf0e1429e819700be0474552833502d9121641383598f220d64242848d229627921acc791003a18443c183588907156407983e509050d66328861b0a4215142b4845706b221cc338c0b10f7e3fdc540465180362a9c55d801b138614842a2856910e21f24328833714ad19468b1807f14ad186e5a889f3016207a2308c791237600722f5c86f10e621143df879f0bd5182631c85eb88aa0404358842701a619d485545c9a14e2a022e2c7b313e116961cb8f9685970b2c17f45a388ae2adc4308aa48b23001415d4547867635d2287ca4f08ae28e227ac54709e9098e11486931f8e098c00288628a171f442fd42c38c120b0a284c6171e1a17ea0f4c52103d105360a9814d0389128e1c087bc81430164050417f82fe46c21d8c52d07610d76761835c85c70b8c284431986323ca221fc01b0fdd)) (q (ReplayFast.packedGroup 6 0x94e792835d0ce509060698138808b0e1429e8e7b008908fe1b0823d856e1ec20e7c1cf1bc508ae3b29172844f0e6c3bd4221885219e431582270c31087e1bb8ed8842b167c23f41f7816218e40fb828c840711fc23e843707be0a0a0fbc4f10ad907a6273913083af220413241ad82ba1df40048b31001206b42b0801d01ae2bfc291803f10e21f244f383ad14ed06d616a90ce835b05748f5879102de0df43a98e230e360d5c20990cf051643e20b7c15d0efa002400e80d523ba06b20aec0091666017e02f8009003a1fbc57f80a18a8a0e3c38481b509e6423202fc16f03ae1d440ae853d070a0d340f481f70142017a0fbc16f069a44040048aed165e07a401f886d10e23b443e4864315aa279c84b81370f2e29da0f4c009148a2cbc2f88ed510da15ac24b89e682bb0d340eb800903d2057405084d082bb0024206803f10de1f440ae41e983d2149451041e9848229120ebc82702df1e0c8ee816e836b1eb40a282c882df1e0c0048b3302de06d41be817b001200743f7803f048221b443788711da23b5c3e487ad148a253c5988aff05660cec1cc8b2913ce075c5578377145e023436e85ad0dbe18c46ea82e9023a0b8c80b81e90f1a2b520f4c4a1007e21bc3d384b510e21f2443688591cba1bf43828deb0c0204dc41a85991bfa05aa0ebc1db14ed06d6004801d0fde06b601f886f1dae22d20b7c40d0f060d3401f886f1dae1f444368ed1140e00240d68b3314422cc43d68ee315fe1b74009816e80331d341c98e5d103e1bfc3828018835b0d3401f886f0fa200240ae416f955e3d6c4f3415d89ae288208fc137028a06b41cc8b18822b05140a08a40819705143848eee80df1b948d6401386f605f41cc833b0566375480b82e92242447c171806f002502a638d8357082643e4867403f8a86159a004c0090a420074054848d0f2204543f785430aca21b4437887310e2216476b879f0f921df43bf80cb212e3c7486481370dfa00fc83d83ad14f1032e337848d0546047c4068b4d03ee18e4065411f95722adc31a84410197032c739411580121df429080a9087e12342a1856510e21f243c88009036a045458483ad1501045600480a90f2210fc2a18521091a159443887c90efe06d400e91eb023e057433a816f091a04520b7cb07075a29fa0aec3a1219e463c39384af02ba06dc0e2918908f905760958cc2823f43ac21f811f0dfa433c33a815c823f148424685430aca21b4407816f15be2c2408f8af682df148424685430aca21cc3cf886f1dae21b4407816f03ae07a42208af482df05bc56e41e98a4212342a1856510e61e7c4378ed710da216440781d7126a2b9c57a81450c6a19f436784c31dde1d7435a84a50b4e19141c341d78a86218408f8b06836b43ac21f877f0e36433c33a815d115a104a0aec521091a150c2b288730f3e1efc43787a710da21640ae897315be2d3459d8af70d9e12848d681250dce12d437786b30d6211347dd836901b63fd425f415d888205720b7d181159d057657a83ab1671047e0a28252822b18d429a40a98152002400e89eb0efa14842a1856710de3b5c2e2410d828a0a62054c0090a42007405487ef13ba150c0a2856710da21bc4398871101e3b5c3cf87c90efe27bc245877d13e218d475e833f068226dc19b816f0602085435a40cb8cea16ba054c0090ea6158405482b301963454473817b0369032e0048521003a27ac4e885091366032c2af839b0efe27bc24586350a6a19d43bd40cb8efa27c2054c009003a27ac2a189d70efa27c43bf886113dd0286159839902fa2294115837b2242163202fc6f502ba39ba01cc36106aa0baa00cc2b109ed004e22d80e48013148400e87ef1fe6004c4f9897b091a159443788730ffe21143df879f01422d3c06582c123d602a455d80b1214e18e422a84530d6a14d411e810505863c5c27e84290856174400c803903ae01f43f384e30012047c157805e815305ec29087ef1fe627cc246856510e21f2405440cb803a3fcc00980a1104e14844f9848d0aca21bc3e8837115f214847f989f3091a159443887c910e61efc1a78a8281431e0c290801d0fde3fcc00989f3091a159443887c910de1f445a8866708ae05ec55d80a10153032c585815f015214fa065c3ad150502a60ed8a8281432d4457c83ab1679017e09e810c802700743f78ff30a420904050801300be0b04054875106fe032c246859510da21bc4398ed110b21ffc42287bf0f3e1eb437a91eb00aa189c08a81e9059e2c1c55386b50162429c22a8453047a425c27e8d9110a507a637a805506fe1d440ae8790822b04540f4815d9c460cec30f8f2f21e5032e1bf8751003a3fcc3f785210ac2270c4d989ef02fa122c31c8ca70ac627444368ed10f5a27742d29097045e06ec0a7828305cd02a6009882680bf004c050801d0fde3fcc02f80a9091a165443688731da21efc3d680cb214e057453680a9091a165443987bf214e21bc3ff8397016212341538a6714fe0dbc31c823f0a6a3eec110880082bb1234853852102b907a62698ad082bb29843208a7e8197165443887c9091a14841208a39154a0f641018aa2815314844e189ef13ae122c31c857b0ac626c443787ff101601e616589b680bf017c24685950b4621cc3388ab880bf270c4f782f713e1004e3c191eb02ba0df400e87ef0196) (ReplayFast.packedGroup 6 0x323c2718bf301a61f9c0518271047203fc015820c809f10bc2a2820715d6001c0408493197a146c3d7867501a6342200cc0190ac206ec2af83a1009e006c05481ad00b70b4c8728129036e04ec0e2404f835a013c3be877f0abe05f402d853b085e0df43a983570676038c11384cb21e620748828bf280b7157c217817d0ea614ec28d82d306fa0e841b1836d00b60d1c0e2809d025206d202dc1170642477c256404f8efe0a8c1d087530ed606640be84bb003a0b9c0c886c901121c64169842f0a76082434b869b036e1f040e284c703d611446ab8e2d1cf239dc04980bd00b6177c366870b22d203843db88b68067034c2284021872614948468cbd0dfe1c143408032803300640278021145a06b416989f30a720dfc3a8817d0f0608b47378b4f0c4e193c24b853501ca03a407781a921a6105a072c55d0dd5025e33a81b707ca220a010c1ad009e14e43c1822d1cde00840b58a29012e03943f740218a8a27bc4e1867f04460084069855d04a50396169878302d60284072851f1671025e16985391cde193c330822d0f0615142ac90850d92008c04b89ef138619fc111802101a60f943394097872605ac59c81b707ca147c2828882809f06b404b91eb05a6209c07b8393035a436c65e86750a760b4c1be817d0aba10bc0858c8f111a0d8c09481970352068c08d851306da093406f870d009d03961c986411cba32f458386fd0cea0cec072826f191d042e0db8c8e812f06b42b08a2d05a6209c04b80d701ef421436480a58ab20b2204bc9f316a24794291803f10de3b5c55d822306ee28bc3b086dd0c4e21cc41d886f0ffe14ec169855d085e037c5f983b3014602f411c81cd05b603bc23d83d507be474c593405d8a2e45aa00cc01902b900ce2a285250ace21bc3e88fdf102a1514292856710de3b5c65e874d02e60de4046875f0382067a00cc0190396157421d809700ba1fbc29288b110de1f4401983751fe2061c0918a04806722c443787d101ee00cc5b480a5159503de4e68a05014b0ea484740338aba10bc0be85390ea2146c24f843b045a125c45888730f3e21bc3d387d110da21642a187590a4a05cc56189290246061416c8ee1096a00cc05283450dba34746b0810b0b0d017606a88b110de1f4402e85fd141d0176458886f0fa23b5c02e8b4f092e22c443887c910e61e7c43787a70fa221b442c88050a8614940b982fb13562dac2508123030a0b6477084b5006602941a1833f068a3474085827701a603dc08f410b8b66128433e867910121f0c4488825110e18043238f790d9a1ad425f85f9205101760858ff100ba283204bc42f0aba10ec292817302fa1d342a2839305aa060c3ac87510a72146c65e8e5d0ace127c340867f10de34743e887a704b21bfc16b8123030a3d5425a80970b660c3c21642d7845a0ba212cc43f1589060e1c985450a4a060c65e85670cfe21bc3e88664839715740be801b085e072c3a885390a36127c12c8abb04460dd429c842f0a4a0b5c50285fb02461f543e9880310aa12d425b83b30dba358441e846485af14e400d842f03060b8c7f886270fa221bc2b5876d092e2d745f98d9b1e621e2a12cc01b087614940b9874d0a8a0e4c16a82e9197a39742b38d1d0d021a0c33f886f1392249c3e887a70246061425b84b5014a1b342d9867a8397006c0c181cb04b20b5c5658ac3139a125c16f42d78306006c0e5825905ae2834502805d119a17ea16bc823169d09665078b7105ae125c22541cb803614942a281cb05aa0964174cac10c82271a16ac3930a8a14942b38fdf197a21bc33f87d10bf628020e5c01b0a4a0b5432081cb15910b561c988971415072e1c985251fe219043e787d11da221bc16a40198306072c174801901aa0bac17b82fb99fe2cf217bc525159a22c432f886f0fa21e9c5b584a10246061425a80a308cd072e2ae817d0cba072a175c3930e9a1a9421d852502e6035417b8379116232f472e808d10de1a0434186ff05d50bde06a85251162397443887090f922ae454089f103b62c2200cc55d030605f411a81cb01aa150c00c810b1fbe33fc502410b8a863f7c507401982fa060c2ae82350396035417b83930e9a088c1ba852502e622c465e8e5d011a21b443788790d021c2431e88170fa2070400c810b030d0bde06a854311623f7c437850b14050ba6174817d0aba060c00d81cb040e0bdc4e68acd157a2b0c24982de85ef081c4f98ff10fa221bc3b68b2685d315140be81830aba006c0e5843b07120ba455c82f704b22aa217bc379072615143a686a50a4a05cc65e8e5d0ace023434086830e0221bc175ced703821d7c2d6862885d305f41c485450306157400d81cb05d20bac7ef825913c50bae2ae854504460dd41c9874d0a4a05cc65e8e5d0ace19d44368f25100a205c06982fa85d33f7c4f842e7874240b42ab872302a60cba167c11d0316128416741cb8a720dfc8669143009e072c01d8fca85c7088c1dd42d794622b347f88a0e82d719041e3851d0c4e39ba08fc11f02d50b563b685450eea185c33a869d16ad0b260db82c91e4a19cc32b8326859f458423542cb85a61b24164c53b0ab210bc0db8bf308f60f9c1d142c399ba33841fe8cd885771cb486742b794c633ca158c04b079d0abe03a8158851705846c241d79b92075a133c0d304d20d1a065c5490195)))) (q (q (q (ReplayFast.packedGroup 6 0x298201fc00913a100de004801d15c100262b081bb006e15140048617021a1db43c8813d028600fc3f7914b163900ae2ae817d1c2e0f9c0154143827a1e0c86d413d806e15140048617021a15ac24b8b38801300dc2a2839310da3b443ba86750f2200740ae855d02fa00248f287831e4a03bc015813d0fdd00ae446853b085e1d9c1f583e50a360e8c253802a827b00dc2a2839310da3b443ba8675003a05743c8855d111a0f5479280ef01a6006486d86810d061dcc43887c910de3b5c3d38859100a043425d88e50dfe04f41b987610c4e1fdc4c8413da1b625cc59d8ab9024a16647aa82230d2a050c37382710b061fd42bf4009806e15141c9886d1da21dd434086830f22006432188710f9221bc3d387ff003a057429d842f0aba0434004817d12d62ce428f8907024a2d343a886e90a362adc24f822306de12dc25a86dd0dc21b9c02a86010c4e3cf411d82c71052380a086c791027a1e0c0868018827b00dc4f4851f112627ba01bc0370f220064053c907003a2cf201bc5610376007401b807d8f062d42019c125006500de02d801d16a21d4400e815d0a761e4400c817d0aba10bc374851b093e00dc3f78089169e00743c88019092e15ac43988710f7e1f2459e8b27024a20a4221833501a640b45854037803a00dc28f8b3c806f007401f886f10e621c43ff87a70f3e1f2459e8b4f1576049401984b5092e088c1b786dd0dc201f402a8627014e08ec35881830cf219f40b6813d006d016e00e89f28037006c56f890715ad007600e87910032212c0d6401d803a47aa019c51f0e921284354401d80b600743c881910efe1df41d0810d006608b459c40338a7619d424b856b0a6a21cc31387bf00662fca086c9f1017b241c4f4405b8f221fbc3be822b0a8605ec160877f02de06b429d842f00b6127c11c80bd02d6242455840bd8efa150c0b781ad21b6159c43887c910e61e7c3df886f0f4e2cec09284b5076602f40868b08817b14ec24b81cd0cea1ac4313846b018602f211cc53b02f6016c87280c702263d2c790422d920e2d32115c9f102d627a205ec0a3017a099c08040338146030c05e80330201083608a87ee841346fc02d407d80fa036c2224207a3d22aba0acc06702b107d614e8efe83cf3ad40ca821b19e5077658484f51675076e1a989b883af2c240378b00839b157c11341cba3022d4208fc529023d03fe38480fe838337d40eb41b58d3e120a037c52900dd05361cc814c835700140ee41318d1604c20cfc51f0ddd065e0be85da831315541a54187884204ca0c2c6e90f25060e16382c51dc105be0b78b3882e318fc18b416f969a05ae20c874882770e8c3cd411f8dca17747c084b8823b0e541c88ae0823734241ae8f4882232abc31a8ab8821707d431240ff860e1eb207bcb51028e2c22076d03b0bde462a055c0ab13cd024e049879081cf0dd4857818881cb01fc66840e3a0761192049c093035903862b9909681270b0400d91250125035e1fc8eac812f140c6d040938582006c2b08093012e0d5c0dd81a305a6133204bc1bb11521bd43c440938582006c2b08093045a2b1a049c2a70582006c42582c1003615848f5853b05a61e2437a8e6f045a1984071856123d61e2429d8e6f0cc2038411686f505a6024c160801b073a0b0400d823f06fa158425d84ef011e035c0f3833105de062c17f9169023a025c3a4856b092227da04bc86d10e23b443e4809702da05c40a2808313bd038e07380ed03ce0b6a070c2c1003603cc04984bb0582006c1ce856123d614ec1698e530f121bd4737822d0cc203843a1874103ce0b6c00b90972312335a070c6f506fa035e0f3822b21e608f2049c5610582006c3f78093037502a66db84bd1d4d025e4da87ad1381024e1ce86c905a606ac729845080bf16242c2872480bb173c656405b8ea6156c240400988760022027c8a70c2500ae02b8bf28043026400f401b8f2200660108019159e006c0048ad4803700ac00d8add0ac206ec3f785430abe0e844e8877d15be242455180a900b5006e4e88add092e006c0c8877d1546392433a8adf21b60d9a015cae102ba2b742a289d1092e01743f780a10ad62b44437833b0056285c7ef8aa3045a446c56f402b93a22b7424b805d0fde15ac43887c910de3b5c3d380a115a20df429d804f00561d447378e230c4e193c86980e50a69017656e854513a2125c00d908507122a8c32d8fa91f922b7c50b85391cde0b4c36486270cc2193c4518097004500863bf8019159e2b840ae89d10ac21e0c56f85230042035c050803f15a221bc43887a71dae1f24015804f83b62982015c33b05660e6456f85230a8a05f45518e491fbe17940468a170dba189c1be853b1baa01741678ad680431e0c56f854513a2006c5518e491fbe023450b8627059500660158019004247ac4eb816f0a76031c872801b0efe2bd424b842f0abe05f43a9851b022612b47a5871108d60444867402b803200843be89d7154a3f5c57b85230efe2bd424b89090c6e150c76d8af10cea0642010c01915f2275c02f802b087e013c57c86a50f062bdc01091e5143100ae4eb8af90056013e57a86410a3e2bba015c9d70ac206ec57c805f154a15741118393126a05f43c1853b1fae2bdc291804f15e200fc65e908d011a21b443788730cea1a0434186ff0c4e18f440287ff0f7e) (ReplayFast.packedGroup 6 0x3ee43558007032d05de247867f088104e60a5850c81b702bc0588a14813b062c7278282804b0094163405187921932022c42f0236366a008c2c700221dfc11e4011804a08ec006822b00221c640c882c9053219d41b98153192643f40178252802306ec163800d04561a940228253091e009411d80110f1209c427f805101270a8429e855d21fa0f6c275814b089246cc17f81df030d014612982c7047e02041da808f19c90116374825904e20094155823a801b1a94163802504760dbc0dd800d05320cd4022878903421d4447287ef04e2049402881b503ee214412987c5011220a411f405183760b1c012823b0d4a01143c4800d0532068447287ef04e204940538253016218e41998200808b0034163802504760a64008c2c9055609c2006c1bb121608d435282c7001a1e243a990c9012614ec2178045205a0fac0084045858e003412c802504760c3c3f7401181de0772006c1bb058e009411d82350d4a01143be81a1001a004402882a3036a19fc0e7820080a308d484b80f300a20a9c14a405184f60c547738200802300340dd83850ea20e640be836d0022425c079831f08bd00460dd838507321d440be836d055200343be81a10e9a0b1c012823b06de08d435282a3036a088c33f83931852090406d400d8efa06843a681bb070a1d441cc82c7004a08ec1b7823502fa19d400680d301e602740da836d04460e4c0fc82a909f604e2006c6a5046a0a9c1cc88330cea0b1c11a81bb004a011406d800d045e0044028820100f23c12006c6230019036e3be81a1205a1fbc2a48399106608d40dd82c7004a01141c28751121608ec1b7826702fa0c7c1b6831d05220aa40da85d9072607e40bb8179185e2fac14680db0dfe1c1431681d0801b08d440e823305fe00347dc41dd846a1a943be82c9044e0ddc411867503ba324c129853b0746402c7818bf2861f0eac138430787ee33e20f0c19503c233d466240d78806035a17bc351225d0bce17b858f05e6118a180c4c9227d0bee53b833715fd0bde2c782f707fe0fc467842f799d20fe474c42ef895204ca175c1990df50ba611e8785169909866e4826082df139c0b742e7885e154445d835d08fd0b8e299883f1c0d0b7e2c28c9885b714cc06f405d80ba36d2146c67f114603e4012828d06de08ea0d3c3b10f464602062c1b9004a096411d82db05321e0c09282df018a069a16fc02505c608ea16dc8e505bd069e11e8259037206ec29e802504761ba40d3825301e6149c24781b5235a1b743be80550342189c0c2c549194d0316012823b037609c416d8259018a094c29382e7235a1b740c2877d0f0601540da81a1047a189c2a4886885cf09c4012823b024a0b8e42b87cd0d2a080216fc2c903410b6e01283ab04750b5e31a82e085ab06d40f78298859f1d442658d608013002433542cb8012162a164c0091e350b1e00489ec858b002457442b780122c3a14cc009160909de0048b1684eb002458a427180122cda137c00916b109a60048b6c84cf00244b1425980122d22129c009165908fe0048b20847b00245a3423b80122bca11cc00915f508b60048aaa8457002455a4201801229f20eec009144d075e0048498836b002456d41ad8012294a0d0c0091695067e0048b6e830700245ad416f8a9a06820b6cdef1d1a083c71c416b984a086c5c4415d81e606c200dc6591f8e006a0a7c22923423bda0a1c5b91bd904f61e68df500823272096c0d5028e1eb4469879d0196291a093c7550eae008a086c3510af902f603583ec814311c4264409380122ad45a48b2d1e262b6a046c2b7011a3ad41ff8ea0811b100c718407980122ad48e28af280b722d42ee9181167100fe2a8851a806f0024302402580120092019c6370c6a2aba00ec275004500268f5801d02ba00243c89125003a15843c480930f22002400e815d006e016c0498033001200740ae8791007e1fbc050807915cd01f6217902a80b700cc04989d6807f007457c4037a376029a019c033001200740ae91250f2100ce01b85450066148c2b3886f0f4e0dcc0468627007e241c3ac8093003a05740048b3912122ac421f83810452031c872826511ca075c0248005072e16ea01fc0bd006700dc2a280331676049430b88710f9227c434a8a8080671e0c03e805b006e151400480330fde04345a68b0921b62cec0ee84970ad200fc527410d812600740ae80090f22029e2ac839d070a1d4429d817b085e022484b81b507d6146c1d28151024e1b4c1d184a7224e1704112403380fa016c01b801d02ba14ec0bd8009097623945848b0716021d4424b80330d4e1b7452080550c4e14d433a842f01e615743d0909680fb1e4402d801d0ac21e24004801d02ba01e619180f3212e394c0a7814904d20e8c02882a715c9016e02d803700f2151400489dd13d200fc30b407980b626cc4ee84f513d1016e02d80090f2246ec4f5405b803a057400489e900661d2436e886f0ffe202c4f8832300aa270c3138078806f029c00e807d00b600740048b4f092e00dc58588c514a22cf42b5803f90e21f2471f8298806f00242b0803704021fba01bc01d169e2cf424b8543003a067c541401b84520e5c31d8109053a08a41cb863b03ea07f42c8812d04bd00660a389dc801300643c18009003500660048add0f22006401f80370a8a002424b8ad7033e)) (q (ReplayFast.packedGroup 6 0xee01d80c38f0a08fa01dc03b155a2c944f2823f012a287c3c38823164500ee5928095143e08fc0568a430aa62c74003916f15d60dec09182e1221a189c36e803b0a6610bc5f980df0c960fac8278dcd027247c40e2403b812a08fc4f28787007502b61b58095812a08fc0d78a43005e2ab43c087870f0a2c9c5918b250b420ddc31b88bf0ec214a458e4095847e0254053c7871645025611f8095035e290a04ac09515a627948bd809d8f022c9a04ac9e502f6029c3c281af148602b41148007012a02740618aeb1a2a2bf409f80c50cea1a848948b26818b11f41f3807701aa0a6c0a3839f164d030e58d8b250a5a0dcc061847d07ce2c741d580d4818719d435085b5164d027604a817b0f0a2c6c59280ad04520e042478007013a2bac1b980c31d72411c58e82ab15fa226c53a867500fe0ce41368cdc8187154400385370146074c0d3842707d63e347e9847e813b05ec3c28b1b164a06bc52180ad01d615441148381000e14dc04e8d151d7200a457e80a303a60f5c1cf8b27229a04b43ee83eb108a109c1d8409582f61e1458d8b25035e290c05680eb0aa20e0424780070a6e034c07880c31d72028c0e980c515d60ad404a80d9164d03168c081a7117e109c76a83eb033a0352061c78516362c94247828315d6460446387bf0c9229d2056cb1b091e2c9455680b106ee203444d88c70cea1efc423855102020ec4069842708fd029e3c28b1b0c6a2c92052c339066e2b9a050c201067208ea04dcf3f013617d42f980ec80231dfc0088781037100463c08010813741ac707831503da04dc198809b0142108c05680a50a32029c04d8e0f0142108c056831503da04dc19880c3164e03fc3f740c381861e1458940c393be06bc50e85531a562c340d18672815b383c050842301361e0411f40a7814e1dfc3c0823c814f383c050842301360c540f681370662029470780a10846026c18a81ed026e0cc440d8787162203fc5ae40a584de0adc07f818281430c542b9409b9c1e0c541f7846d0101024e0438249011d02460df81d48113449414f4037806e1e0c11e40379bba09dc0d680370472022411e88e50efe067a044c01d04d1003611e800d04560b1c048875904e203140444091847a003414b822a8113007418940819ba6035c1838cee80fb049c11240558a6610bc01f405180a2015452f8a9480ab18dc31a8a5a80a32cbc52e863f153d013e0928694808b036c10380ad144100ee58d8b23164a34ac50f402b803a11f40d1857721c1007600e87830021007600e80250022452c11f823b04b209c41298125076a047a014c3812349007600881bb0a7610bc8a5855902fa001c01583eb0a361a2434684a700ae008c02880a4802306ec00e80110f11007602781bb004a15640be8751070a0bfc00e839d212e46ec0a58449014e13fc01483db09d646cc15f836d1a1e026c35780cd007622ba014c1bb004a00748dd80a709fe425c0a8804f05fe40dc014873f099e0642014c01d212e054402781bb05fe40dc01291bb014e13fc22480f30a7a1d442ac817d005240cc26a851b086a11bc34880550cda0c44046823e8053007484b8151009e06ec17f9037004a03cc1ce83850ea2156426c8731063a11f413e8d7a803b013c0dd82ff0efa14f43a8855902fa0074217808900fa030c1f583a5036e011200ec04f03760bfc1c280250ab200741f2871d005210141268091018211240a6874b081206a42df401d809e06ec17f83850ea200942ac817d003a02041ed84eb012646cc80182a30142054c0d281a3057e0db43da881d11290286275835923ad007602781bb05fe14f42ac814b02fe0af47f584350039020602781bb05fe1df429e875102fa05e40c384050e5e3f348db80810346028442e8188810306ec163902d08fa072404041878376013c17f818708d20f9c0e481d3054635ea0c3c04f03760bfc07781a3206e074c42d4179809e06ec17f87430e7601548db817901de068c81b91d682f30094816833c809f05e41cc8025067a013c0bc839d07320b1c0128811030e411c1ad8351037602040c582a481030b2c6658081047d062e165829f23ca070411f80810585013e0bc8187074206ec0d2818b0f121cfc188804e83170b1c0128811030e411c0bc8399073a06ec19e82cb069206a40c581ff0d8a0bdc14f418782f200942ac83db09d606943a584e109521cb40c34179837615640bc803d009606340c783db229622bc8d9860f0d5e1cdc39690fd032e1e2417c82ba832f15640e8418f831e08fa014c55900521cac453418f831a05e4025803d011a0fbc1638197031a05e4021803d004a06ec39b81cf07ca416c0c7805508ee0aec3c441cf858e1cb43a084e102a6073a0e8c1a3075e01520e7c0810596337a0cbc2c702f200f4025818d008606ec012808d031e03cc0408cd319e61b1414f8489218a094a0c7d02d067a0b2c6ae418d89d6001c2758179031a20cc267823f205a012c01e80250e7e0cf4165849c831b06ec0c7817d014213ac0bc804b007a063439f80f3054a0b7411f418d837606340d180f302f2010c0248025102215640cb86070e8a1ccc306820509ca411425385bf05961d6c011829f0c3e0bd411b822c832f13ac0bc804b007a0646179823e82f300948d381bb0ab205f47dc82ef08a2063c0bc88eb09d6001a0bcc02505de) (ReplayFast.packedGroup 6 0x702049c01d007a439429b802907023ae400e81af070202ec00d817b04520e5c31d8537012602742b784ed018a094406b801700e212b414d81f308de173428d873d0e52150206bc397070208a40bd81d305721eaa062d06f0525006e1cb822917ce006c12b8293052203146f684770b86027201ec01d02f608a41cb83810c7606bc29b81b900160304024803d0096068413291c101ae07340f18741011a13b404e818107d9078e00e84e90e42138404685e703c5073600e8305061a13a41b68513030e0234071c5b905e1035e00e804b007a002c0e6830501ae13a43a381e3109a179c07141e3803a07a482d41cd80160cac822871f031a1cb40c8418d803a1ccc276818c83730e5c1c0817b039a06e20e8c16d0432082c6d241cd870205ec0d2839706ca3ee416641bb9e6600720dcc1a51f720d9419241b5803a15dc04041a183ea042432c88f2833f1cfc3a0803882b300b4417820b042e32fa0a2c1ef1f5a1dda07ec08d1a9e0b42070cd2306920232062cf6b1a760972053ce6501fa349a050c1af09ce0f6c3c580ef01e6068c0cf808905b6381c17180470861027e59c878704e1022625482ec80f303140f1406383a22e6202fc38f0ee100de1c69086804b0094047841b0ca641d44358bb708fa1fbc0f2877900be090a012c08f0c1e2d9c20881af0e5a00943f7815903c900964508fd90d0a40ec83a84a701ea07cc8c6401d837606e4006c1af004a003401b801d035e003401b87fd00f200b2027c41d0e7e027201bc1af001a4394063853b02f647943748f2104121e2200ec089054d003603181f7035e08ec0d782530fde00340d78783061e0962006c0370fde00740d782c7047a123c006878904b2073431a852d06e6217a006c1af001a1df411e82c7036a06848af88d30f92013c138400d835e003201bc1af040100760d78201035e00740d780e10fde1a9401b833d058e028404f81f9028a0b141d58274813f456c84b80f30ae6027c05341f9858e01fc19e80a1228a0b548b88cc081c306bc163823d01c2123c12940e1835e028419e82c7040201fc0fb8e4d19ba038415241f7835e00720f6c5331c2505fe0bc817f165d06ae14581aa83d73a6c67981391d4d078e597817f13dd077e2bb8e5a83bb055c2bb8cfa83af136c396808083ab2ca42958a2083a331ac08f8c78807700ec0e8815702a6338201dce7f19ba00ec74541d199b2047c74141cf99f6053475741c98a9e412412d82ec838b055c75141ad94220cdc50d41ab9d6e3aac6588dba834f396c732815719a5069611483971a2a16ea0cfc42f231a303c450419d872e08a4125418f8a9e3b541dc8f22830f153c2748ccc8063151c01881fb031d01be02787c700dd02a60548eba83071c4c1ed91830d5e1a6476640cd837e015406683be805f00bc0d840a5814a29b419a8a6682cf11840b341819e6621320b3c6c30119059645c809c80c706bc012405380d640e2016cddf000315dc0d280011bb6103c65a805300e200b46eb816702ca35ac6c781a3205d00b602981ab1bb206940008ddb081e32d4016873f1bc216a40ca806311123c547d58f6f0306343421d81a5081e32d40ce8d8f1bd235ac39e84b11bc9018e02980630002376c39f8de1035637642d48195034a11dc3438de30ba2061a029c063035637640d280011bb6103c65a802d0e7e37842d481951a7e014c196888b0302069439f8de10e6a341c8b34181834a1cfc6f081ab1bb200046ed840f196a018c0ca81e3033e375a031c1a50002376c2078cb50e7e378410e81a6800306ac6ec81950e7e0f5404e81ad0006000469d8d0c80031cfc6f0844700c602dc343800080c71cfc6f08fab104a3ddc2ea81a51b8e018c0c041ad89d606920d5c1a5082a32d43a18dd702ca059c6c78d6b004a34420d2c73f1bc2069465a811f0329069e3a18dd6834b1cfc6f0819502a6050c6ec90231bb5067e2238d0d02ce05946b590071b1d06767d381611ad5065e6da8e85097a3a420c4c1891d610646046804b0071024e049808c831f056c1828fc50b6106361f6809c831717b4239418989363b120c3c3ef0bfd060e1f78ffe83030fbc7cd403b880200ea0bfc489007505e624a803a82af0ffc01d415387fa00ea0a8c3b7007505361fc803a82870fdc01d413987ea00ea096c3f3007504961f8803a823f100c01d40d181a23ab2000c3f7000103c614e80f0820337d413040ff8d6e050a07dc785004903e612781aa81e30e5c13140ed824e0a22075c5bd0561037e59c8af5169a45bc51440d98102027427383ca81ab1c4c48740d19b7e12f476040758e2a043c27680d900ea1094025801f01a2469c29b81af1f8a035c2a780d50e8d0366276808081af043c0ab87211f89035637b818107c213540f581270872146a066c4ab03e500e601c80cc80bb12ac23b87ea807300e402e40a7855a029c3788d04819b1fcc02e40cba39e33ca064c5f50bd20272046c08d084a00ea062c4870075030e5268141168100e60b181651949002601c84168003075c004884f00023c7a056c32111e20322053c0fb01f2326a041c0830075020621180810075027620f82f3007502561da803b847e027404a8a1f01862c941bc803b163e08fc58e82d90f9e21640658afd014e025450f8b1d024600ec58f80ad148627941d5910d10462bac36e80131559))) (q (q (ReplayFast.packedGroup 6 0x339c0928cee821307ac0a681571d2d041e0118109021502fe6a78881017e041a08ac0791f822cba06aced11d9619d406a410f9d123a040ab8cde8143028474d8e9702863a82050c0a11d4e04b475a40a1824a054c756401d81420072044c0890039041e0f6801c81e30b6c00e40e183be007206cc1dd0039035e0c3801c81ab063c00e40cd819a0072064cf8d0039015602a801c818b05bc00e40bb85ce0072052c40b0039022e2eb801c810f210c00e407d8fda007203ac3bf003901ce45d801c80db185400e40699d720072030d0a300390126703801c807f153c00e403b89ce0072014c5750039009629b801c803314cc00e4017803227ca002c01d0a6e10ca001c01d0a6e05ec1148381000601a421980051d72439401481d3002e0e5c31d81fd057201f41b6851320360c2c123802500da041c0d94025803a13b40034017905616141e980c8800b007429b838100d210cc00b80030452009419e800509da021c3a28164800b00741c0822902f604bc0fe81af2062049c002817b04520e5c1c0863b01e209941af80610b860232012c01d035e005c0348fc50a6e0e042198003045205ec01d80a5072e18ec0fe8049004a0c6c42081d3007e0384132403f803a14dc0bd806d00461874256803e80db16e42e08746804b0d94002812706521cb400384250702170c012826480930074001803b014a07f41cb81af002e01a47e28537070210cc11484ed010e01241b2818d0651012600e8003002e22e41cb8537070201a4219822902f6069442080c1009201d41329077013900ee00e8537070201a42198017000608a403684ed010e22e4039803b019220aa039cc35171604e4619403b803a0e5c29b838100d210cc001822902f621040d281d300ea01241329077007501b600e81af002e01a47e28537070210cc3f78003045205ec0368551209222e41cb863b2062038412e8265119e0a0438b847f034a1874357819080db065c2f9882b18720c6a034c811003a000c034807303f60cf41c081af1d7215dc0124017803a000c1c081af0a6e005c75c90e50052373c03681fb00e60cf4274802480db007403687f9105616142f480d880db412403b87f8802f204400b8133003a05ec0d783810006005c0e9807504fe153c03684e904520124132808b1e6a229428987550392137c26d91c1062a038c3a3408b803a13a42a7806d119e0a0418c8f7d08fd01d61c08229026101b62f987211055005e00180170952043c036882b0e4200742a784e909bd01b600e854f0be617d42724025a06200e2001c01d0036009404580750f0e439403680bb0006029406280d500f23a2206ac72d0d09031600e853700524394046808107b60f3203ac01d0116035428987550eae001c35780750189035600e8003035e1a3c00e80bb0a9e006c0018381045205ec06a824506da035c062c01d0116009400d80bb0a9e137c3968381045206bc81880c5011a0644070838281af01b41c08229022604c41438d0880db007405d854f0116006c0128003070208a40d7817b01ae01b406a8245022a0db41428155022604c20aac01d0a6e05ec23a82ec822b007400181af004a006c04580bb01ae01b428988ee81af00742a7853702f600e487484a910ca075a068ca450c6a2932062c01d035e40c400e80bb0a9e006c0128003070206bc29b8f3320161e3c0c183db0ae102ee00e801b004a000c0d7809302b61fbc06280bb022a32b2062c141195a03140a389dd00fe29b2062c9f300fe328205dc9b300fe28ca049c7810039022e001833c810f00742768381018a012c0638192804b00742bb8003014a007400180870aa20e0429b843300ca01ac3398024810f00742a88381045206bc29b817b067a023c5b3915d08660194035847b1c6611f428b87ef050e0db436b819680df1e1c00e403d8f0a0072001c01d0f0a000a00dc5770039000e00e803d07023ae405d85370052000c3fc815509d21c843ed4003803a1e041c0803d21ca3ae4051817b04520e5c31d81af0006021c712829d0036024c037808a8127279c4f789b313ae27c44f99181227a22fa045c07f020a1ee43dd8ed7011644f45a78af903962cca045ca4f147a29148c08a4c8037058c4db806f020a006c47c4087806a03fc149406f82fe006e11886ae800700743f78781070214dc01e90e51d7202ec051802904520e5c0d7801b012601ec83a808f010e21ac0ce806b05360a74128867501a2035c001806f011605048948a82811728d42478a3680df0074276806f03020ce40b68a470e621cec0c4808b0dca29520c0caf5091e28fa037c01d0cea13b40a0912903a21cc40458b6915ea01bc5b840d7803a13b43c08397020a035c0b1c7b9146644f454140d1803a0e0401e8eb90a6e00a40498087033a094404784ed00d641d43f780d1136e035e054873110e9034600e803d21ca14dc0148093010e067414e89ef07023ae4128886b011e13b40359075035e02ec00d87ef02f6000c7c68517136e022c12a81d102da058c109408b81a2083c3568e41011612f46d34093803a05ec0d7822907020e5c01e90e5012603140408d2303023ae405d801b04be0a743f780d7034229dc5988b2900de2bb20d0c48f1c3229fa0c0d1e1055e0ae4636836c81af08a41c0803d21ca024c0628d231c3226da03cc17f00f2279a062c01d09da) (ReplayFast.packedGroup 6 0x18d401d801b0142036403381f1206e06f201dc90b00de3f1c048801b005227bc01d84df09ba01e405088390e5a11bc7e040b780de235c3f188d11dae026404889e713de04dc7fc89b3001a26c4059c7950119029e0508eb6814b3454001409d812a006c74d409b80ba043204cc09313e5024600089b6811b00f44f840858d7206ea02dc75900b5020e19b814480ef006c889407180de2ada01dc03b0d55018e0378a7e80bb01bc152405b8582016a02cc9b3072a27ca022c0450166279a029c08f19e500c6594806f072a2cbc01880c500a500c64f3917b15aa0bac510837d02f60e540cc87ef16be04d457f86fd06760e5c0af803080a7279c03c88f9011e00ba028ca2115aa2abc4f38223008a075407340479216387423d4025804a01ac219403fa0ea0202017c01b19e500b601d8e32801f006c046800f23c223d401681e7021d00b600d808d23c223d40ca8731001601bc6558db91b7a391c10d85ab0ba626dc8b3888920621fa46a080a68023003c1068db6801f002c1ed821080171d04005801b011e0202005c01b005e00643a0802d00c60234008803f08c211644858839014a003c005913e807f0044017802d0e82006c0468063025d00be00d8741005a02340088798805b00443a0801b0e1a01ac05e90371fa606ec037803d109a06f408a4021961604fc528401180de1d04016803f003600640478063011a001c00883e700aa0f9425484a709aa00840298bf30746011c0d89041212e3f0a010c42f0032023423f80212016002415380348043011c010402d811e01bc05080d90e82006c0468d9500f200f4016833b209207842e38050805b1d0419e802f054e0a948dd802c805f036400d808d1b2a01e4017810100a1015e1ca80c4809f053402a404380860212020cbf1008204c2017c133032900b600181b0804f0de45a64023866e2c1a004c01900460d7c7cc4001801200b4017800b07be4104004802d005e01c4030870d01c6002c1ef804f00a60fa401383e70002172c5c0812480a7170c193404f8b124102017c90b001200b4071842f003200bc1ee83c3078a013c02982a5054e015c2cb859d01da1b4436d809080af008c1af823080a700b400480e3005e0f740138c2100aa014c0898117080e1c348eb4053805a0024071802f078a101c000870d1c5e03f42188059094606c2027c02d0012038c01784070e1a000402780530cbe03f2029c90b001200b4071802f00021c3402783c5085e006461083dd0786014c368802700aa1b5436d801f017e0b42029c057038e1b2a027c02d0012038c01783dd004e00641e283c3085e1b1c3608bf300c202647e3801f00aa12ac02e8107053d00be0038009005a1c3400d806300aa013c0178125227e003c6e2402f89aa01bc15282a7212e00ba027c007005a0024217890b0032308402784c90259013e004802d0e1a00d608f8e70805b002400c8f2100a6055c0aa80191e4203c400480010bce1b0c3a0905b082200d40ac4009803201cc03a800901e23c8401686551a76013a004c01b00e634f400c8fc700ea01cc00080810d7a1cdc2de85e30c26049c0498741078a0334152859b0d4605645f98623105a348c05f90c10362050c0d480ef001100b603980191e4234ec04e400182c6308405b85f501720004013c1270786001a000c0b7004e36642fa802d00ee02e47a383c500023cfc84b805502c602dc6cc8077036204ec089809a804f000405b807701723d1c0b1808319a5000605b807701723d1c0168741004e058c6cc842f0032101c00084c902a502e605b801900ee00b43a08f21003640e4046400182d60002016c0b7005a02e4071c06f04d502e601680b7003203c479080e31f8e015400d85b902c2058c05b90491b320e5c03b81670e5a00f408c83a30362057403080b911c641742184119822e046419441619a9202da016c02702c602dc03b8019005a3d1c81c8f20804f02dc0138154805b05840168217043233520b1c0b71b32242c46d416182c200b205bc073016e01d20b0c2791995042620e810882af006c04641438086050c7d3409ba3ae026c6bd411f99a6047c732415581e22f9c0dd4153917201cc1478074815f123c05782e50605053608991531f2a010c0dd4143a2a6015209cc30907a501ee03d808c816702cc4d8412d803204941848dc5025a003c00583008267334410d8e66826340dc0dd412f800e0492096c4591b91043e53d81411465036606c812d029a006c75b40d981b2043c755412d81b233dc087c01b039d0366087801b01b1043e7e3810f025e04b402480f1008e04c479c8ebe826303c4217801909920492097cc8318a216f4178412d825a04bc74f801b038904be3cc812d021e0f940978cb11eba3d646c581611b8504be7ac8ebe825b043c6758cfd0b7a0f2c2de91f50091043e087801b19f5043e08f810f025e04c43cc8fc7025904c608f83d51f8e13140988c7100a904c67ae83cb0b0a06aa097c11f1d6d04b663881258092015402390410b1216143f2410f823e3a7a06cc0d91d6d032e31a8b3280130dec00440a18036032c0508f59024903fe03780788197032c00d808f1b920232065c90b0052006c00385b90d8600f43a0866901fe18746e4808f042a043c7e3851b09aa01e406540a18036028428081b4824b023c084410b812a3a6a084c1eb0212)) (q (ReplayFast.packedGroup 6 0xd42de878f1af5001e0018009000e006c0068017003e02840138015010203ac0844015a08e005404d914e804f009c0359046804f03fc046802e803f05f402740178016001c00d817d00a603fc02a80130072068c039806109aa062a009c0130e1a0212009c07301de0102004c0930036000c00483db012a01340d180ef01d2022402f801e801300f4001800d0fde00240128a17145628b48af88d50f3e01f45108001142100263f7803d0076005c01380050012003c02c87cf0fb23b4446587ad1dc600b436e8013011d00ee01e802900762cca00bc03d00da2b7c8af88d10fa2005c0008a80802f00f45988017167501b6032806d15aa19fc8af88d10fa23b5c6a98ee315da1b740098a7701062bfa036c00100da3b448af8a60812b43f40d1804c8123001459d8b3102460242029c01b011a014a00bc579002d01be4858138804f01bc0134091815e005a011c06f0045023e03780de811b23e400b407f81b6005a03ec177002d01ee03782de80f301bc05d407780de05c2026c06f009901a60378fbc80cf242c8d940659a56005a02ec815002d016e841801680b3402400b405792161882025c06f1d85011e2478016807f01bc351403780de19ba018c07f002d00b60378b06805701bc57a402580de28a2010c06f0545003e0378b2e800b01bc5a640038362000c00280098002018a002c01700de000c5268093169e15341ca874d02ea006c597800502fe00f40108057169a22fc3f7880d2122051c55b87dd0fc62c1c46b909b0dfa002402d8af48013005c0378009165e00f45a6852d02fe0cec159807716721c1c1e984a11032017421e80e0801305ec023400580de000c174806f165e29340498b4f0a9a0e540ba801b02f6008445f880d156e001402b87ef018642440a387dd0fbe2c1c3ce8b3900de006c1d584a10ede2bd42608db7084e057c1ea8877019100160378381165e01f404e8b388007005c03781b1001223fc00d809314a20094522848f000a000c51d867f072600f452780d10a5a05dc1c58df9030a329c44e889f01a60d0c1b987ef09f23b444028221108a3b5c02682730ee2113c3ae91b90055001600d803d002e291451c80b1091e293c406821f0f52231c2fb83b30f7e01ec0824003948e024c001817b02be29045288b5f0fde01bc00b800301f6293c068817b02be0e04519807f001e023c002915d00ca00b2007c00f19a2095c67b402580120004519400983620024012803f002e45ec0008a60804b005c012803122f62b542478057002e23e402e808f19a100c60378017004a024c08e801b16662b8424780dd0062013407a805d10d603945414031802e2ccc00d800b11f2040c3dc8ed5006e066c58581370e42076c59e807d0215009600b80930fde152c0128b3315c2123c2f08a82804b005c00d917b15aa123c02e8e648013005c00d8009091e024c01e80251666008401888bf1169009600b809302f2009402b803a804b024c01d87ef0002152c0a085f122521f7c33a879d00ea0f5453c84a1098100260d88009004900fe049803b80022a0a012c06f00360a9c73240219daa03542f887ee802318e40884009802e006c0bd800302be03ec00491c701260044018863501ee1fbc007805701462cec47c813d021500460658b508013000c0bd815f0042242c16990e5018e006c008802502b6324483a803b210a075c08485bd0012025c3058dc4804b242c1698381003634b443580250ce5004600d8741002200ee648803e8043000c0bd815f0076008400d80a680430304049801b0042012c0ad83db1f1e02d2025cdbb04ae36b2010c02100ae083201dc093001f242c001838100d204a409581bf02f6057c00d800f02b6464c6488f4903ad003e00180fb02f6057c00d803b1a5a1d04007403b921601bc001838100d204a409581bf045205ec0478025040600b40a782870fde180c88c80a88057054404a83fa805301bc3318017811a01bc00d809113ce27bc31a801700f2029a00bc06f005627ac04c809113ce27bc7e38017001a26c401488d122be1eb44e889dd007a27c431a82d71aaa0484022815f13ad00a6037890b0122279c00b800d136214bc0b98fc70076026401589eb0a9200a43a689ef1dae1e544f887510a36109c40c84a113d1005e0378fc7012200ac4f580990ed6279c4f789b300b206c400b9091028200f43ee88851dae27442e2804782be000a01dc03b00de00ac4f5809913de011c45f8ed51da217c48af89b3212e2742023c06f0a2a144c01589eb01321dac04889e713de011c4d8800d1366005c0a0803d110a171405289d0808f01bc04889e7016627ba01dc90b00de00ec28a85130a22026401580290ed602444f389ef022e38741579189001a26c429780470fa23b5c40380ab0f2a275c4f882cf1a2a046a023c02b013227ac2a4849f00760f5409b853080771444015803b022e011a01dc90b00de144400d80990ed602444f3803b1e9211e40698675106226cc00680e9212e45547e18ec304860bf40de403b803602040848091016a012c0cf402b8036026401584a90076015c1ed89b31e92068c0db90fd00bf1cb4329403b80de00ac4f480910036279c03c809d1eba07c41e585bd23c21354040402b807602dc04c806700ae0f6c3a789b301ae00ac37e89dd0cea017a033c06f0122279c4f7803d13e2) (q (ReplayFast.packedGroup 4 0x16006803d001200140078b31155e2884019805a800b00f401b80cf00fe0014005807103860092005c0370022002a002cab9000a18e4005c0471a6500260068009007a024c59980291459002601e800d0012002c5158031007a0242005c00d0012002c510803104520e7484b80f3003600340be8025008e004c8dd83db0d0a44ac0a581d900ce1cb47e7873103e603e443a4013804a011c31a90970fde004c50c87631445004e3f7813702fa057c0d68a1b0ae63ebc5ca82a911cd002e0048031212e04dc0be887b0016019402e802b0fa6057c3e4802302d2048c04f400ba12e04dc004803110f605f4576815f05f60f440918b28801300f45088a8114ee019403140018006001c84b8137012603cc006808700e600f400e83d50fde00045418a111502152453c808b094214c2003c01b0006003400380210012002c0498013002e010c00a4017803a0064006817d034602b4039806102920f74025803f106e015a00ac45d2072475a009c093003200f4010801b001a05f402481bb201601a403c807b078a049c03a81a300de1c340a691d68017000c003800b007a00dc00680cf0042004c007807100fe01dc6944013808e2cc40198050801700340678021008a3492004c0070042006c00480ff1cc900260058003000e008400d8013034e) (ReplayFast.packedGroup 0 0x3000e000400280ff00a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30597 : (runProg 6 (evenMask 217) (s30597,get4 s30597 0) p30597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h32 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z4885 u72 72) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,(R Z6404 u24 24),Z1834,Z1834⟩,⟨(R Z2652 u60 60),(R Z7531 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z159 12),Z3771,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1180,(R (R (R Z5371 u32 32) u84 84) u96 96),Z1180,Z1180⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6648 u44 44),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2802,(R Z7690 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4210 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1381,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6887,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3012⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4552 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z5974,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2499 49),(R Z7241 u44 44),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5139 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1868,(R (R Z6466 u24 24) u44 44),Z1868,Z1868⟩,⟨(R u113 Z2719 113),Z7553,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5417 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z6737,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),(R Z7748 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4326 u32 32) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1404,(R (R Z5712 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u45 Z2331 45),Z6966,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z6012,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z7323,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R (R Z5247 u32 32) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1930,Z6533,Z1930,Z1930⟩,⟨Z2755,Z7600,Z2755,Z2755⟩⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,⟨Z1307,(R Z5490 u106 106),Z1307,Z1307⟩,⟨(R Z2211 u44 44),Z6807,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 Z2875 128),(R Z7821 u44 44),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4469 u32 32) u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),(R (R Z5739 u32 32) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z7084,Z2382,Z2382⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4798 u72 72) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z6120,Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z7380 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1144,(R (R (R Z5329 u32 32) u84 84) u96 96),Z1144,Z1144⟩,⟨Z1969,Z6580,Z1969,Z1969⟩,⟨Z2777,(R (R Z7653 u24 24) u44 44),Z2777,Z2777⟩⟩,⟨⟨(R Z322 u39 39),(R (R (R Z4007 u32 32) u72 72) u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1348,(R (R Z5541 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2239,Z6833,Z2239,Z2239⟩,Z2956⟩,⟨⟨(R u12 Z567 12),(R (R Z4532 u32 32) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z5800 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z7165,Z2435,Z2435⟩,(R Z3182 u64 64)⟩,⟨⟨Z929,(R Z4840 u72 72),Z929,Z929⟩,⟨Z1799,(R Z6268 u44 44),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7506 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R Z4896 u72 72),Z988,Z988⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨Z2660,Z7535,Z2660,Z2660⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1184,(R Z5378 u84 84),Z1184,Z1184⟩,⟨Z2043,Z6668,Z2043,Z2043⟩,⟨(R u103 Z2816 103),(R (R Z7705 u44 44) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4220,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R (R Z5661 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6918,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3018⟩,⟨⟨(R Z695 u16 16),Z4572,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,(R Z5984 u24 24),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z7275 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R Z5144 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),(R Z6477 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2736,(R Z7568 u24 24),Z2736,Z2736⟩⟩,⟨⟨Z251,Z3843,Z251,Z251⟩,⟨Z1254,(R Z5447 u106 106),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6770,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,(R Z7770 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z491,Z4365,Z491,Z491⟩,⟨Z1409,(R (R (R Z5718 u32 32) u96 96) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6977 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3081 124)⟩,⟨⟨(R u80 Z758 80),Z4707,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z7330,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5262 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1940,(R Z6541 u44 44),Z1940,Z1940⟩,⟨Z2762,Z7625,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u72 72),Z3878,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,Z5504,Z1327,Z1327⟩,⟨Z2220,Z6812,Z2220,Z2220⟩,⟨(R u128 Z2884 128),Z7844,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z550,Z4511,Z550,Z550⟩,⟨(R u29 Z1474 29),(R (R Z5745 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z7088 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1757,Z6152,Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z7490,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5342 u84 84),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6596,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R (R Z7662 u24 24) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4024 u72 72) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨(R u124 Z2274 124),Z6842,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4536 u32 32) u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5849 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7185,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3209⟩,⟨⟨(R Z933 u84 84),(R (R (R (R Z4852 u32 32) u72 72) u96 96) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1810 103),Z6352,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),Z7512,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R (R (R Z5077 u32 32) u84 84) u96 96),Z997,Z997⟩,⟨Z1854,Z6428,Z1854,Z1854⟩,⟨(R u124 Z2671 124),(R Z7541 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3810,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1195,(R Z5384 u84 84),Z1195,Z1195⟩,⟨Z2047,Z6682,Z2047,Z2047⟩,⟨(R u103 Z2821 103),(R Z7716 u44 44),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4270 u32 32) u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5668,Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z6949,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u80 Z711 80),Z4602,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),Z5993,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7310,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z5192,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z6488 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z7573 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨Z1278,(R (R (R Z5457 u32 32) u96 96) u106 106),Z1278,Z1278⟩,⟨Z2156,Z6777,Z2156,Z2156⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7779 u44 44),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4384,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5723 u32 32) u96 96),Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R (R Z7009 u44 44) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R (R Z4757 u32 32) u72 72) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7341 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1133,(R (R Z5267 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1946,Z6552,Z1946,Z1946⟩,⟨Z2769,(R Z7637 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u72 72),Z3882,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1336,(R (R Z5521 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2225,(R (R Z6821 u24 24) u104 104),Z2225,Z2225⟩,(R u113 Z2927 113)⟩,⟨⟨Z556,(R (R Z4518 u32 32) u96 96),Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z5752 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7093,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z900,(R (R (R Z4815 u32 32) u72 72) u96 96),Z900,Z900⟩,⟨(R Z1762 u106 106),(R Z6208 u44 44),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),(R Z7494 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R Z5359 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R Z6612 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,(R (R Z7667 u24 24) u44 44),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z345 103),(R Z4032 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,(R (R Z5602 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z6850,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2979⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4540 u32 32) u96 96),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1506 29),Z5871,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7208 u44 44),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R Z3233 u64 64)⟩,⟨⟨Z953,(R (R (R Z4857 u32 32) u72 72) u96 96),Z953,Z953⟩,⟨Z1819,(R Z6370 u104 104),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7516,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z5116 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1864,(R Z6452 u24 24),Z1864,Z1864⟩,⟨Z2705,(R Z7546 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,(R (R Z5401 u84 84) u106 106),Z1199,Z1199⟩,⟨(R Z2051 u39 39),(R Z6719 u24 24),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z7735,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4280 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5707,Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z6953,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z724,(R Z4654 u106 106),Z724,Z724⟩,⟨(R u93 Z1591 93),(R Z6002 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z7314,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u24 24),(R (R Z5211 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),(R Z6508 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R Z7581 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R u93 Z1292 93),(R (R Z5462 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u44 44),(R Z6798 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u128 Z2868 128),(R (R Z7799 u44 44) u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4427 u32 32) u96 96),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1427 12),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2363 109),Z7029,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4789 u72 72) u84 84),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1729,Z6080,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z7371 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,(R Z5317 u84 84),Z1138,Z1138⟩,⟨Z1956,(R Z6572 u104 104),Z1956,Z1956⟩,⟨Z2773,(R (R Z7644 u24 24) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z305,Z3886,Z305,Z305⟩,⟨Z1343,(R (R Z5536 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2235,Z6829,Z2235,Z2235⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4527 u32 32) u96 96) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z5774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R Z7112 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3158⟩,⟨⟨Z908,(R Z4829 u72 72),Z908,Z908⟩,⟨Z1789,Z6224,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z7502 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨(R Z1173 u24 24),(R (R (R (R Z5366 u32 32) u84 84) u96 96) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6630 u44 44),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2791,(R (R Z7671 u24 24) u44 44),Z2791,Z2791⟩⟩,⟨⟨Z357,(R (R Z4147 u32 32) u96 96),Z357,Z357⟩,⟨Z1370,(R (R Z5607 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R Z6863 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4548 u32 32) u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),Z5956,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z7230 u24 24) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3242 128)⟩,⟨⟨Z962,(R Z4864 u72 72),Z962,Z962⟩,⟨Z1825,Z6380,Z1825,Z1825⟩,⟨Z2647,(R Z7524 u44 44),Z2647,Z2647⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R (R Z4887 u72 72) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,Z6405,Z1837,Z1837⟩,⟨(R Z2653 u60 60),(R Z7532 u44 44),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z161 12),Z3773,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1181,(R (R (R Z5372 u32 32) u84 84) u96 96),Z1181,Z1181⟩,⟨(R u103 Z2029 103),Z6656,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2805,Z7691,Z2805,Z2805⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4211 u32 32) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1382,(R (R Z5657 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z6889 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3015⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨(R u93 Z1535 93),Z5976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z7265 u44 44) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),(R (R Z6468 u24 24) u44 44),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),Z7554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z5420 u32 32) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2090 45),(R Z6756 u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2835,(R Z7749 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4327 u32 32) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1406,(R (R Z5713 u32 32) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R Z6971 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3044⟩,⟨⟨(R u80 Z755 80),Z4680,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6016,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z7325 u44 44),Z2522,Z2522⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,(R (R Z5258 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1934,Z6536,Z1934,Z1934⟩,⟨Z2756,(R (R Z7605 u44 44) u104 104),Z2756,Z2756⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1315,(R Z5493 u106 106),Z1315,Z1315⟩,⟨(R Z2212 u44 44),Z6809,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z2877 128),(R Z7825 u44 44),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4470 u32 32) u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1470 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z7085,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7383,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,(R Z5330 u84 84),Z1145,Z1145⟩,⟨(R Z1971 u104 104),Z6584,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R Z7654 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4008 u32 32) u72 72) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,Z5547,Z1350,Z1350⟩,⟨Z2240,Z6839,Z2240,Z2240⟩,Z2963⟩,⟨⟨(R u12 Z568 12),(R (R Z4533 u32 32) u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),Z5802,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7174,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3183⟩,⟨⟨(R Z930 u84 84),(R (R Z4842 u72 72) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6272,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z7508 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z4899 u72 72),Z991,Z991⟩,⟨Z1848,(R Z6420 u104 104),Z1848,Z1848⟩,⟨(R u124 Z2662 124),Z7537,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3799,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1187,(R Z5380 u84 84),Z1187,Z1187⟩,⟨Z2044,Z6676,Z2044,Z2044⟩,⟨Z2817,(R Z7706 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),(R Z4228 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5662 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6946,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u80 Z708 80),Z4576,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z5988,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7278,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z5146 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),(R Z6480 u24 24),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,(R (R Z7570 u24 24) u104 104),Z2737,Z2737⟩⟩,⟨⟨Z260,Z3847,Z260,Z260⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z6771 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,(R Z7771 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z502,(R (R Z4378 u32 32) u96 96),Z502,Z502⟩,⟨Z1410,(R (R Z5719 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2336 45),(R Z6984 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u80 Z760 80),Z4729,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7332 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z5263 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1941,(R Z6542 u44 44),Z1941,Z1941⟩,⟨Z2763,(R Z7634 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R Z295 u72 72),Z3879,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1328,Z5505,Z1328,Z1328⟩,⟨Z2222,(R Z6818 u24 24),Z2222,Z2222⟩,⟨(R Z2889 u104 104),Z7846,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z551,(R (R Z4515 u32 32) u96 96),Z551,Z551⟩,⟨(R u29 Z1476 29),(R (R Z5746 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),Z7089,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u106 106),Z6192,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z7491,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,(R Z5343 u84 84),Z1160,Z1160⟩,⟨Z1975,(R (R Z6602 u44 44) u104 104),Z1975,Z1975⟩,⟨Z2782,(R (R Z7663 u24 24) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u103 Z342 103),(R Z4028 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,(R (R Z5598 u32 32) u96 96),Z1356,Z1356⟩,⟨(R u124 Z2276 124),Z6843,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4537 u32 32) u96 96),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),(R Z5852 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7203 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3211⟩,⟨⟨Z934,(R (R (R Z4853 u32 32) u72 72) u96 96),Z934,Z934⟩,⟨Z1811,(R Z6353 u24 24),Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7513,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z5079 u84 84),Z998,Z998⟩,⟨Z1858,Z6432,Z1858,Z1858⟩,⟨(R Z2677 u84 84),(R Z7542 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z194,Z3811,Z194,Z194⟩,⟨Z1196,(R Z5386 u84 84),Z1196,Z1196⟩,⟨Z2048,Z6683,Z2048,Z2048⟩,⟨Z2822,Z7725,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),(R Z4275 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5670,Z1393,Z1393⟩,⟨(R u109 Z2323 109),Z6950,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u80 Z712 80),Z4604,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7311,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,(R (R (R Z5197 u32 32) u84 84) u96 96),Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6496,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2745,(R Z7574 u24 24),Z2745,Z2745⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R Z5458 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2157 u44 44),Z6793,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7789,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4416,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1415,(R (R Z5724 u32 32) u96 96),Z1415,Z1415⟩,⟨(R u109 Z2357 109),(R Z7011 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1712,(R Z6072 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z7345 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z5305,Z1134,Z1134⟩,⟨Z1947,Z6556,Z1947,Z1947⟩,⟨Z2770,(R Z7638 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1337,(R (R Z5532 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2229,(R (R Z6822 u24 24) u44 44),Z2229,Z2229⟩,(R u113 Z2928 113)⟩,⟨⟨Z557,(R (R Z4519 u32 32) u96 96),Z557,Z557⟩,⟨(R u93 Z1485 93),Z5757,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z7107 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z901,(R (R Z4819 u72 72) u106 106),Z901,Z901⟩,⟨(R Z1763 u106 106),Z6212,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z7495,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),(R Z5361 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),(R Z6616 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R (R Z7668 u24 24) u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u103 Z346 103),(R Z4048 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R (R Z5603 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R (R Z6856 u44 44) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4545 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5874,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2474 80),Z7209,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3234 u64 64)⟩,⟨⟨Z958,(R (R (R Z4858 u32 32) u72 72) u96 96),Z958,Z958⟩,⟨Z1821,(R Z6372 u104 104),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7517,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z5127 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1865 u104 104),(R Z6456 u24 24),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7547 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R Z5406 u84 84),Z1200,Z1200⟩,⟨(R Z2052 u39 39),Z6720,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2830 103),(R (R Z7741 u44 44) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z455,(R (R Z4288 u84 84) u106 106),Z455,Z455⟩,⟨Z1401,(R (R Z5708 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z6954,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z745 u16 16),(R Z4656 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),(R Z6004 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z7315,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1117 u24 24),(R (R Z5224 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z2751,Z7582,Z2751,Z2751⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z5463 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z6799 u44 44),Z2189,Z2189⟩,⟨Z2870,(R (R Z7801 u44 44) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z515 12),Z4452,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u124 Z1443 124),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2364 109),Z7054,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z4790 u72 72) u84 84),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1730,Z6084,Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z7372 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R Z5318 u84 84),Z1140,Z1140⟩,⟨Z1957,(R Z6573 u44 44),Z1957,Z1957⟩,⟨Z2774,(R (R Z7645 u24 24) u44 44),Z2774,Z2774⟩⟩,⟨⟨Z306,(R (R Z3986 u72 72) u84 84),Z306,Z306⟩,⟨Z1344,(R (R Z5537 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2236,Z6830,Z2236,Z2236⟩,Z2942⟩,⟨⟨(R Z561 u76 76),(R (R Z4529 u32 32) u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5782,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7120 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3176⟩,⟨⟨Z926,(R Z4837 u72 72),Z926,Z926⟩,⟨(R u103 Z1796 103),Z6252,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z7503 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1175,(R (R (R Z5367 u32 32) u84 84) u96 96),Z1175,Z1175⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6632 u44 44),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2792,(R Z7680 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z360,(R (R Z4148 u32 32) u96 96),Z360,Z360⟩,⟨Z1375,Z5645,Z1375,Z1375⟩,⟨(R u45 Z2305 45),(R Z6864 u44 44),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4549 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),(R (R Z7231 u24 24) u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3263⟩,⟨⟨Z979,(R (R Z4869 u72 72) u106 106),Z979,Z979⟩,⟨Z1828,Z6388,Z1828,Z1828⟩,⟨(R Z2649 u60 60),Z7525,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z985 u84 84),(R (R Z4888 u72 72) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1840 u44 44),Z6408,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2654 u60 60),Z7533,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z164,Z3774,Z164,Z164⟩,⟨Z1182,(R Z5373 u84 84),Z1182,Z1182⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨Z2809,(R Z7698 u44 44),Z2809,Z2809⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4212 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1383,(R (R Z5658 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6890,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3016⟩,⟨⟨(R Z693 u16 16),(R Z4564 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R Z7267 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u29 Z1050 29),(R (R Z5142 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1870 u104 104),(R Z6472 u24 24),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z7559,Z2731,Z2731⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z5432 u32 32) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2095 45),(R Z6757 u44 44),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2840,Z7761,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4328 u32 32) u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1407,(R (R Z5715 u32 32) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z6974 u24 24) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3051⟩,⟨⟨(R u80 Z756 80),Z4692,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6020,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z7326,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R (R Z5259 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1936,(R Z6538 u104 104),Z1936,Z1936⟩,⟨Z2757,(R Z7606 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨Z1321,Z5495,Z1321,Z1321⟩,⟨Z2217,(R Z6810 u104 104),Z2217,Z2217⟩,⟨Z2879,(R Z7830 u44 44),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4471 u32 32) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),(R (R Z5742 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z7086,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4804 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z6140 u104 104),Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z7390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R Z5340 u84 84),Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z6588,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,(R (R (R Z7660 u24 24) u44 44) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z325 u39 39),(R Z4012 u72 72),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,Z5579,Z1353,Z1353⟩,⟨Z2241,(R Z6840 u104 104),Z2241,Z2241⟩,Z2965⟩,⟨⟨(R u12 Z573 12),(R (R Z4534 u32 32) u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z5803,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7180 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4849 u32 32) u72 72) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1808 103),Z6276,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),(R Z7509 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z4900 u72 72),Z992,Z992⟩,⟨Z1852,(R Z6424 u44 44),Z1852,Z1852⟩,⟨(R u124 Z2665 124),(R (R Z7539 u44 44) u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3800,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1190,(R Z5381 u84 84),Z1190,Z1190⟩,⟨Z2045,Z6680,Z2045,Z2045⟩,⟨(R u103 Z2819 103),(R Z7712 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z429,Z4251,Z429,Z429⟩,⟨Z1389,Z5663,Z1389,Z1389⟩,⟨(R u109 Z2320 109),(R Z6947 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u80 Z709 80),Z4588,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5989,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),(R Z6484 u24 24),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2738,(R (R Z7571 u24 24) u44 44),Z2738,Z2738⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨(R u29 Z1267 29),(R (R Z5454 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2133 u106 106),(R Z6772 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2852,(R Z7776 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4379 u32 32) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,(R (R Z5720 u32 32) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2337 45),(R Z6985 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z776,Z4731,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6056 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7335 u24 24) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,(R (R Z5264 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1943,(R Z6544 u44 44),Z1943,Z1943⟩,⟨Z2764,(R (R Z7635 u24 24) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z3880,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,Z5508,Z1330,Z1330⟩,⟨Z2223,(R Z6819 u24 24),Z2223,Z2223⟩,(R u49 Z2895 49)⟩,⟨⟨Z554,(R (R Z4516 u32 32) u96 96),Z554,Z554⟩,⟨(R u29 Z1477 29),(R (R Z5748 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z7090,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z883,(R Z4812 u72 72),Z883,Z883⟩,⟨(R Z1760 u106 106),Z6196,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2574,Z7492,Z2574,Z2574⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R (R Z5352 u32 32) u84 84) u96 96),Z1165,Z1165⟩,⟨(R Z1976 u104 104),(R (R Z6604 u44 44) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R (R Z7664 u24 24) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z343,(R Z4030 u72 72),Z343,Z343⟩,⟨Z1357,(R (R Z5599 u32 32) u96 96),Z1357,Z1357⟩,⟨(R u124 Z2285 124),(R Z6848 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4538 u32 32) u96 96),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5855,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7205,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3228⟩,⟨⟨Z936,(R (R (R Z4854 u32 32) u72 72) u96 96),Z936,Z936⟩,⟨Z1815,(R Z6356 u24 24),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z7514 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z5091 u32 32) u96 96),Z999,Z999⟩,⟨Z1859,Z6436,Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z7543 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1197,(R Z5388 u84 84),Z1197,Z1197⟩,⟨Z2049,Z6684,Z2049,Z2049⟩,⟨(R u103 Z2823 103),(R Z7733 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4276 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5688 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R Z6951 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u80 Z713 80),Z4608,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1569 29),(R Z6000 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R Z7312 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5199 u84 84),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6500,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R Z7576 u24 24),Z2748,Z2748⟩⟩,⟨⟨Z268,Z3856,Z268,Z268⟩,⟨(R u93 Z1286 93),(R (R Z5459 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u44 44),(R Z6794 u24 24),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7797 u44 44) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4425 u32 32) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),(R Z7017 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3088 124)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4787 u72 72) u84 84),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1723,(R Z6074 u44 44),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z7346 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,Z5308,Z1135,Z1135⟩,⟨Z1948,Z6560,Z1948,Z1948⟩,⟨Z2771,(R Z7641 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨Z1341,(R (R Z5533 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2230,(R Z6823 u24 24),Z2230,Z2230⟩,(R u113 Z2933 113)⟩,⟨⟨Z558,(R (R Z4520 u32 32) u96 96),Z558,Z558⟩,⟨(R u93 Z1486 93),Z5759,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7110 u24 24) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z906,(R Z4824 u72 72),Z906,Z906⟩,⟨Z1765,Z6216,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z7496,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5363 u32 32) u84 84) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2021 103),(R Z6620 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R (R Z7669 u24 24) u44 44),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),Z4136,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,(R (R Z5604 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R Z6857 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4546 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5922 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7210,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R Z3235 u64 64)⟩,⟨⟨Z959,(R Z4859 u72 72),Z959,Z959⟩,⟨Z1822,(R Z6376 u44 44),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7522,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,Z5128,Z1009,Z1009⟩,⟨(R Z1866 u104 104),(R Z6460 u24 24),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7548 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1231,(R Z5410 u84 84),Z1231,Z1231⟩,⟨(R Z2053 u39 39),(R Z6723 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2831,(R Z7742 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z459,(R Z4300 u84 84),Z459,Z459⟩,⟨Z1402,(R (R (R Z5710 u32 32) u96 96) u106 106),Z1402,Z1402⟩,⟨Z2329,Z6955,Z2329,Z2329⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z746 u16 16),(R Z4660 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z6006,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R Z7320 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1118 u24 24),(R (R Z5236 u32 32) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,Z6516,Z1925,Z1925⟩,⟨Z2752,Z7583,Z2752,Z2752⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨(R u93 Z1299 93),Z5472,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z6800,Z2209,Z2209⟩,⟨(R u128 Z2871 128),(R Z7810 u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4463,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z5737 u32 32) u96 96) u106 106),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2365 109),Z7082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4792 u72 72) u84 84) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z6092,Z1733,Z1733⟩,⟨(R u113 Z2551 113),(R Z7375 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1142,(R Z5323 u84 84),Z1142,Z1142⟩,⟨Z1967,(R Z6574 u44 44),Z1967,Z1967⟩,⟨Z2775,(R Z7646 u24 24),Z2775,Z2775⟩⟩,⟨⟨Z308,(R Z3996 u72 72),Z308,Z308⟩,⟨Z1345,(R (R Z5538 u32 32) u96 96),Z1345,Z1345⟩,⟨Z2237,(R Z6831 u104 104),Z2237,Z2237⟩,Z2946⟩,⟨⟨(R Z562 u76 76),(R (R Z4530 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5785,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7121 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z927,(R (R (R Z4838 u32 32) u72 72) u96 96),Z927,Z927⟩,⟨(R u103 Z1797 103),Z6256,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R (R Z7504 u24 24) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3767,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1178,(R (R (R Z5368 u32 32) u84 84) u96 96),Z1178,Z1178⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6636 u44 44),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2794,Z7688,Z2794,Z2794⟩⟩,⟨⟨Z366,Z4188,Z366,Z366⟩,⟨Z1378,(R (R Z5653 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4550 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5964,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),(R Z7232 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z980,(R Z4872 u72 72),Z980,Z980⟩,⟨Z1830,Z6392,Z1830,Z1830⟩,⟨(R Z2650 u60 60),Z7526,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R Z4889 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1846,Z6412,Z1846,Z1846⟩,⟨(R u124 Z2659 124),Z7534,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3793,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1183,(R (R Z5375 u84 84) u106 106),Z1183,Z1183⟩,⟨Z2042,Z6664,Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z7699,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,Z4216,Z406,Z406⟩,⟨Z1384,(R (R Z5659 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u109 Z2316 109),Z6903,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3017⟩,⟨⟨(R Z694 u16 16),Z4568,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1552 u96 96),Z5980,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2507 113),(R Z7272 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R (R Z5143 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R Z6476 u24 24),Z1871,Z1871⟩,⟨Z2734,(R Z7567 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z250,Z3832,Z250,Z250⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z5443 u32 32) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2121 109),Z6766,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R (R Z7769 u44 44) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z478,Z4353,Z478,Z478⟩,⟨Z1408,(R (R Z5716 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R (R Z6975 u24 24) u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u80 Z757 80),Z4703,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6024,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z7327,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,(R (R (R Z5261 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨Z1937,(R Z6540 u104 104),Z1937,Z1937⟩,⟨Z2759,(R Z7612 u44 44),Z2759,Z2759⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨Z2219,(R Z6811 u44 44),Z2219,Z2219⟩,⟨(R u128 Z2881 128),Z7835,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z531,Z4507,Z531,Z531⟩,⟨(R u29 Z1473 29),(R (R Z5743 u32 32) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z7087 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4806 u72 72) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,Z6148,Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z7489 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R (R (R Z5341 u32 32) u84 84) u96 96),Z1147,Z1147⟩,⟨(R Z1973 u104 104),Z6592,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,(R (R Z7661 u24 24) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z340,(R Z4016 u72 72),Z340,Z340⟩,⟨Z1354,(R (R Z5587 u32 32) u96 96),Z1354,Z1354⟩,⟨Z2273,(R Z6841 u44 44),Z2273,Z2273⟩,Z2966⟩,⟨⟨(R u12 Z579 12),(R (R Z4535 u32 32) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),Z5809,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7181 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3202⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4850 u32 32) u72 72) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1809 103),Z6350,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),(R Z7510 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4903 u72 72),Z993,Z993⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨(R u124 Z2668 124),(R Z7540 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3801,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R (R Z5383 u84 84) u106 106),Z1193,Z1193⟩,⟨Z2046,Z6681,Z2046,Z2046⟩,⟨Z2820,(R Z7714 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),(R Z4253 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5667,Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z6948,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u80 Z710 80),(R Z4596 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),Z5992,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z7308 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5158 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6485 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,(R Z7572 u24 24),Z2742,Z2742⟩⟩,⟨⟨Z262,Z3850,Z262,Z262⟩,⟨(R u29 Z1273 29),(R (R Z5455 u32 32) u96 96),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2144,Z6774,Z2144,Z2144⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7777 u44 44),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4380 u32 32) u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5721 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R Z6994 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u80 Z807 80),Z4732,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6060,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7336 u24 24) u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨Z1132,(R (R Z5266 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1945,Z6548,Z1945,Z1945⟩,⟨Z2768,(R (R Z7636 u24 24) u44 44),Z2768,Z2768⟩⟩,⟨⟨(R Z297 u72 72),Z3881,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1335,(R (R Z5510 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2224,(R Z6820 u24 24),Z2224,Z2224⟩,(R u49 Z2907 49)⟩,⟨⟨Z555,(R (R Z4517 u32 32) u96 96),Z555,Z555⟩,⟨(R u29 Z1483 29),(R (R Z5749 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z7091,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z894,(R Z4813 u72 72),Z894,Z894⟩,⟨Z1761,(R Z6204 u104 104),Z1761,Z1761⟩,⟨Z2575,(R Z7493 u104 104),Z2575,Z2575⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5353 u84 84),Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R Z6608 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,(R (R Z7665 u24 24) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u103 Z344 103),(R Z4031 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6849 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4539 u32 32) u96 96),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z5868,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2468 80),(R Z7207 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3229⟩,⟨⟨Z941,(R (R (R Z4855 u32 32) u72 72) u96 96),Z941,Z941⟩,⟨Z1818,Z6360,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7515 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z5104 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1860,Z6444,Z1860,Z1860⟩,⟨(R u49 Z2694 49),(R Z7544 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3818,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1198,(R Z5389 u84 84),Z1198,Z1198⟩,⟨Z2050,Z6692,Z2050,Z2050⟩,⟨(R u103 Z2827 103),(R Z7734 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4277 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5700,Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R Z6952 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z722,Z4620,Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z6001 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7313 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5204 u84 84),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z7580 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z269,Z3857,Z269,Z269⟩,⟨(R u93 Z1287 93),(R (R Z5460 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),Z6795,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2867,(R (R Z7798 u44 44) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z512,(R (R Z4426 u32 32) u96 96),Z512,Z512⟩,⟨(R u12 Z1421 12),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2359 109),Z7022,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R (R (R Z4788 u32 32) u72 72) u84 84) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1724,(R Z6076 u44 44),Z1724,Z1724⟩,⟨(R u49 Z2532 49),(R (R Z7370 u44 44) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R (R Z5316 u32 32) u84 84) u96 96),Z1137,Z1137⟩,⟨Z1950,Z6564,Z1950,Z1950⟩,⟨Z2772,(R Z7643 u24 24),Z2772,Z2772⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨Z1342,(R (R (R Z5535 u32 32) u96 96) u106 106),Z1342,Z1342⟩,⟨Z2231,(R Z6824 u24 24),Z2231,Z2231⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4526 u32 32) u96 96) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5770 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z7111 u24 24) u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z907,(R (R (R Z4827 u32 32) u72 72) u96 96),Z907,Z907⟩,⟨(R Z1788 u39 39),Z6220,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z7501 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5364 u32 32) u84 84) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R Z6624 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2789,(R (R Z7670 u24 24) u44 44),Z2789,Z2789⟩⟩,⟨⟨Z354,(R (R Z4146 u32 32) u96 96),Z354,Z354⟩,⟨Z1369,(R (R Z5606 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R Z6858 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4547 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5938,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7220 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3237⟩,⟨⟨Z960,(R (R Z4861 u72 72) u106 106),Z960,Z960⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,⟨Z2628,(R Z7523 u104 104),Z2628,Z2628⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1010 u24 24),(R (R Z5138 u32 32) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z6464 u24 24) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2714 113),Z7552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5413 u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2083,(R Z6736 u24 24),Z2083,Z2083⟩,⟨(R u103 Z2832 103),(R Z7743 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4325 u32 32) u96 96),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1403,(R (R Z5711 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u45 Z2330 45),(R Z6959 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z747 u16 16),(R Z4672 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z6008,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z7321,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),Z5238,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1927,Z6524,Z1927,Z1927⟩,⟨Z2754,Z7584,Z2754,Z2754⟩⟩,⟨⟨Z283,Z3873,Z283,Z283⟩,⟨Z1304,(R Z5474 u106 106),Z1304,Z1304⟩,⟨(R Z2210 u44 44),(R Z6806 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2873,(R Z7818 u44 44),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z518 12),Z4467,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u106 106),(R Z7083 u24 24),(R Z2381 u106 106),(R Z2381 u106 106)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4793 u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z6096,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z7377 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1143,(R Z5325 u84 84),Z1143,Z1143⟩,⟨Z1968,(R Z6576 u44 44),Z1968,Z1968⟩,⟨Z2776,(R (R Z7652 u24 24) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z314,(R (R (R Z4006 u32 32) u72 72) u96 96),Z314,Z314⟩,⟨Z1347,(R (R Z5540 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2238,(R Z6832 u44 44),Z2238,Z2238⟩,Z2952⟩,⟨⟨(R Z563 u76 76),(R (R Z4531 u32 32) u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5797 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R (R Z7145 u44 44) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z928,(R Z4839 u72 72),Z928,Z928⟩,⟨(R u103 Z1798 103),(R Z6264 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R (R Z7505 u24 24) u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3769,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1179,(R (R (R Z5369 u32 32) u84 84) u96 96),Z1179,Z1179⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6644 u44 44),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2796,(R Z7689 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4209 u32 32) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,(R (R Z5654 u32 32) u96 96),Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6876,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3011⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4551 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5968,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),(R Z7240 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z981,(R Z4874 u72 72),Z981,Z981⟩,⟨Z1831,Z6396,Z1831,Z1831⟩,⟨Z2651,Z7527,Z2651,Z2651⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30597 ok30597)
