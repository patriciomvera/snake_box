import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s35418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 9002947957855609290808) (lf 57349)) (node (lf 3825541157) (lf 1135017065582231568) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 139654889193596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1152999579059339272) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111941) (lf 100066497314832) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 12080021534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958091) (lf 828747553117241358) (lf 1958091) (lf 1958091)) (node (lf 17114718439) (lf 9076473701182937939980) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716439) (lf 882795697320525860) (lf 16577716439) (lf 16577716439)) (node (lf 1007723) (lf 6051207677487115059220) (lf 1007723) (lf 1007723))) (node (node (lf 10551960965571011592206) (lf 17046683715) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 7527136372163099492404) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 140754334285892) (lf 17114603743) (lf 17114603743)) (node (lf 3473689) (lf 8781397866791225835556) (lf 3473689) (lf 3473689)))) (node (node (node (lf 729663413244969092) (lf 3162467) (lf 9002947964452679057476) (lf 729663413244969092)) (node (lf 128105521160357) (lf 963856087935860764) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 1130511267736879112) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 8707601867903835865096) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 756694358065217564) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135019264605519902) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1130538755930636302) (lf 15101206733) (lf 15101206733)) (node (lf 7852679221) (lf 8707836057283482812428) (lf 7852679221) (lf 7852679221))) (node (node (lf 810733704834072708) (lf 1008905283517022260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 100067101294636) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 882796796832153638) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902529118) (lf 1153029266679037972) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 100059182252048) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 1062968269717995608) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 9002893903664964468772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8781623070961850581072) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 7896026204447548293148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 140754333794312) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 8560172030501967134728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 95668450738206) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 7084333443002902364200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482329) (lf 1130531059751780372) (lf 16443482329) (lf 16443482329)) (node (lf 8523800631) (lf 8781388847497343172622) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870385950048390) (lf 963875879145463872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897460) (lf 7896017207143898185774) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 882806692436803640) (lf 1826971) (lf 1826971)) (node (lf 1157564759124213952) (lf 8781388851895389683734) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412490009117514285188) (lf 810742494416699408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336097181701) (lf 9372080996614564446262) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 8781695104366632828964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 1153049062452035672) (lf 11208302727)) (node (lf 1433647) (lf 900812289282998302) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1062934733606715404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 8707908112678497615880) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 810740302842593320) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1130522263792844822) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 1153029266276384782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1135019264605519939) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 112161863598126) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 1144009971319816208) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909065) (lf 123158724870216) (lf 15503909065) (lf 15503909065)) (node (lf 7852564549) (lf 5460866824533992112136) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 1153035864956862502) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 1153040264211398712) (lf 548871)) (node (lf 57727112224777) (lf 1135019264605519888) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593320968) (lf 1130481580922486792) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040927463) (lf 7969660047360073564168) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 109955994902544) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461225) (lf 918834384642424862) (lf 4362461225) (lf 4362461225)) (node (lf 1826959) (lf 936833944174329870) (lf 1826959) (lf 1826959)) (node (lf 1144045712696983726) (lf 7674584201973245181964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 864786790463569966) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 7084333445201925619756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1130522264732368932) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1153003977911222292) (lf 2056427) (lf 2056427))) (node (node (lf 15101075613) (lf 756690501989793808) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7231952429390097743908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 8707836088069808390212) (lf 2483101701)) (node (lf 1044936279962468516) (lf 7379454319987958022172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 1130522262853320712) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 7969741112153366380552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 819744752848519196) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 15033171998) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1153051256375050252) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691241495) (lf 1144013272338382900) (lf 3691241495) (lf 3691241495)) (node (lf 466999) (lf 7896107278036934131756) (lf 466999) (lf 466999)) (node (lf 761939) (lf 972868789379727398) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 1153040261795479572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274378863047984037892) (lf 245776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9371846809433940754486) (lf 1581121) (lf 1581121)) (node (lf 17248821465) (lf 1130537661385048152) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 8560226089090658467876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8707908152260916215888) (lf 13221666949)) (node (lf 7315234853) (lf 109961632350236) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 698140415009931276) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 7969930263337716285448) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046286980775231620) (lf 112155286855710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 95668786282536) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449493) (lf 1130534358286712852) (lf 16443449493) (lf 16443449493)) (node (lf 140204310421719) (lf 7674593210272011567118) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825393673) (lf 1135012667535679552) (lf 3825393673) (lf 3825393673)) (node (lf 516157) (lf 7379517380278345973806) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1130522266074546232) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 9076545764274534137878) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 918828887084204048) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 112163071557696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 1108015261108060268) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 9076861023945032040484) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3441023) (lf 9076897081329353392216) (lf 1171591)) (node (lf 7449468943) (lf 1144006672784883742) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1098963530625744908) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 9076861008551869251592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 1144006675268616232) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 105564391079976) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822102) (lf 1130533258909286422) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986815065) (lf 8781587005880947834894) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 1135024764781297750) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 1130522266879852612) (lf 1810589) (lf 1810589)) (node (lf 3178765) (lf 9076770944255903072278) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707295297670) (lf 1144013269854748688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761415) (lf 9372081006510169096264) (lf 1761415) (lf 1761415)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 3539273) (lf 8707908129171172032550) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1153051259327840312) (lf 1204357)) (node (lf 57728185999369) (lf 15033171984) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495625) (lf 1130485978969063432) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 7674521149379438624776) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 117653516083216) (lf 1006739467) (lf 1006739467)) (node (lf 3020234769) (lf 918839882200645662) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395977) (lf 1044920335231418382) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 7969822179145682452492) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 1008901984982138926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 7379508371979579588652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1130533259848810532) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 8560027921910960783380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15033958556) (lf 900805692213133328) (lf 15033958556) (lf 15033958556)) (node (lf 4228309039) (lf 7896125296833490157620) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1130534362313244752) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 8781478931584518651940) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3506539) (lf 9003056050843736145988) (lf 4630618117)) (node (lf 1044936279962452104) (lf 7527046286976412385308) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906121) (lf 1130533257969762312) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541313192) (lf 7231952413996934955016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000834017446539126980612) (lf 963856087936163868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 6420241649148895789096) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 828747553519894548) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9076473702282449567758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 1008906378532118582) (lf 47832447049751) (lf 47832447049751)) (node (lf 466997) (lf 9298077842039919706156) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 1062940781927301158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099197104318) (lf 1153052356423565332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95119098552453) (lf 783718697226534928) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559295) (lf 9298077847537477845046) (lf 17248559295) (lf 17248559295)) (node (lf 876645) (lf 1062977065811017832) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 9076734923155465437220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 8781713142954398154832) (lf 1006706695)) (node (lf 130303739125925) (lf 9371864809538799108124) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 828747552983023628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944442740780) (lf 9002947931467330224136) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 17043571204103) (lf 286750) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443285653) (lf 738675561106538518) (lf 16443285653) (lf 16443285653)) (node (lf 140204310323383) (lf 7674674275065304383502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972860937) (lf 13423108168) (lf 5972860937) (lf 5972860937)) (node (lf 1007677) (lf 100067235512366) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 8707691947592964833302) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 810743593928343568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 138551351017536) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 9076626837863919976486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 85766403489808) (lf 9076861061328427384936) (lf 1122313)) (node (lf 131403384971431) (lf 11543085086) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 140747891376140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 6051171644292049518604) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 810742501865848876) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 9298059825442386935848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967054551) (lf 1107970730551590934) (lf 14967054551) (lf 14967054551)) (node (lf 7852597305) (lf 9002983963562884136974) (lf 7852597305) (lf 7852597305))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 9372080992216517935150) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 1153052356557783062) (lf 3244303) (lf 3244303))) (node (node (lf 22542605918217) (lf 1135007169977434128) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 139651667968076) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 5534662808028219293704) (lf 15906676933) (lf 15906676933)) (node (lf 3539277) (lf 1153052357631524902) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 7969930296323065118788) (lf 1335431)) (node (lf 101716168335497) (lf 1144052852273938448) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143177) (lf 1130494775062216712) (lf 15638143177) (lf 15638143177)) (node (lf 16577781927) (lf 6789140484234552836104) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 138546787147792) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180087848) (lf 13422362654) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1513254010118275088) (lf 1130534357884059662) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16309182643) (lf 1153029266142167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 11677491246) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 794713) (lf 1107975678689460260) (lf 794713) (lf 794713)) (node (lf 1153060609606975708) (lf 9002839851673342902292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 319523) (lf 92361661333520) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 8265105214304626065460) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 140751448268880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490079) (lf 7674728330355460833316) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 1153051260133146692) (lf 9463472261)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1130537656016338952) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 9002839845076273135624) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 1144003926019784732) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 7527046293573482151976) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352149) (lf 936833944576983060) (lf 14564352149) (lf 14564352149)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1135007172595253302) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1130537658029604902) (lf 2056413) (lf 2056413)) (node (lf 141304358772929) (lf 7231862349700968775702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905424130181) (lf 918826688060915728) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 9371909859828724056118) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 9002983975657512042532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1153052360450097232) (lf 2617368583)) (node (lf 129753983303844) (lf 138548935098396) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323595) (lf 972862741059141644) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 8707836055084459556872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879765196806) (lf 138546787147806) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1098979476296319140) (lf 9371756729744811786280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070428668052) (lf 882790749182656534) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1144050111280365750) (lf 9076626824669780443150) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1261056275651919880) (lf 963882476215304259) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 417835) (lf 7896107279136445759534) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1130537659237564472) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 918829986595848208) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878649892996) (lf 9298077857433082495048) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 7969930279830390702118) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 94568939094032) (lf 1153056760375722092) (lf 4899086345)) (node (lf 1071961176664260774) (lf 900815587817930782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827025) (lf 1130485979371716622) (lf 1827025) (lf 1827025)) (node (lf 1648386740300070958) (lf 7674512144379207122956) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 82814444134824463330082835) (lf 918828892922937388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 9371864816135868874792) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 747687708499165220) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 9076861011850404134926) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14832345229) (lf 1144037461594194016) (lf 14832345229) (lf 14832345229)) (node (lf 4362575901) (lf 7896026217641687826484) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1130537660042870852) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 7674593222366639472676) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 918844280247222288) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 139652339056726) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 7674485120582419595272) (lf 15369543845) (lf 15369543845)) (node (lf 3293521) (lf 8560172056890246201400) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 1153035866164822072) (lf 90117)) (node (lf 2751766537) (lf 1144024264971190288) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 698134917183275016) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 5534689829625983565832) (lf 7986864231) (lf 7986864231))) (node (node (lf 92368171745412) (lf 100060054863888) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154485289) (lf 1144013269854748702) (lf 3154485289) (lf 3154485289)) (node (lf 1663119) (lf 1130504671069667342) (lf 1663119) (lf 1663119)) (node (lf 140203773452463) (lf 1153003977374351372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1144008874291871788) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 139649252048936) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038103) (lf 936838892849070116) (lf 14967038103) (lf 14967038103)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399830) (lf 1144052854756982908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 105565196386356) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 972891879123910736) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 9002758795676143108132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3195235) (lf 9076734940747651481668) (lf 1089541)) (node (lf 128104447385737) (lf 10469228572) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 936833943771676680) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 1153011673687425032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888523) (lf 774708756574732316) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 1008923970718318622) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 140747891392526) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 1153040261258608652) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 1008905279020490804) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 1130511269750145062) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 7969930269934786052116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 105557411479568) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 1130533263338471512) (lf 17248821469) (lf 17248821469)) (node (lf 3260709) (lf 9076680879959936892964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 9002983999846767853648) (lf 11074117765)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 698136016963354636) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8707745983091911983112) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 98966985670686) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 7379481348182792060968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836757) (lf 1062934734143586324) (lf 14832836757) (lf 14832836757)) (node (lf 7986667575) (lf 9002749776382260445198) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675913) (lf 12886237248) (lf 1543675913) (lf 1543675913)) (node (lf 101717040857256) (lf 98967723868206) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728715) (lf 1130511270958104632) (lf 1728715) (lf 1728715)) (node (lf 1157564759124213952) (lf 9002749780780306956310) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526037914533249156) (lf 819749693805658128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 109964048269376) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 9003056033251550101540) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3359103) (lf 9076861052532334362712) (lf 1122439)) (node (lf 3154468903) (lf 918826688060915742) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 1130533258238197772) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598572) (lf 9076842994153359736840) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 819747502097350696) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856315822162) (lf 1044920335768289302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986913385) (lf 7969930266636251168782) (lf 7986913385) (lf 7986913385))) (node (node (lf 253979) (lf 1144026463994478659) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 9298077843139431333934) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 936856485035114564) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8707800033984021921814) (lf 3227913) (lf 3227913))) (node (node (lf 127005338427527) (lf 864790088797028368) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430052487) (lf 9298167929425630068808) (lf 14430052487) (lf 14430052487)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517)) (node (lf 3375433) (lf 8560262118987189125158) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 9003056044246666379320) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 1144026463994478608) (lf 3825541129) (lf 3825541129)) (node (lf 14027399365) (lf 698139315229851656) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 1153002877594271752) (lf 16577798375) (lf 16577798375))) (node (node (lf 109962438189190) (lf 112155286593552) (lf 109962438189190) (lf 109962438189190)) (node (lf 3154452497) (lf 963870381587218462) (lf 3154452497) (lf 3154452497)) (node (lf 1958031) (lf 1130517865209397262) (lf 1958031) (lf 1958031)) (node (lf 1990771) (lf 7969732107153134878732) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 900815593925050414) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 7379481350381815316524) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1044925283906158628) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 1573020) (lf 774704900767711248) (lf 1573020) (lf 1573020)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 1062963871671484496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 7674674287159932289060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 9002983993249698086980) (lf 4630585349)) (node (lf 1044928033423917192) (lf 7527028272577902870556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 1044920334828765192) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542568) (lf 8560036922513145774088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42334217707533) (lf 864780749122306076) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 16912449566) (lf 16308936883) (lf 16308936883)) (node (lf 1761491) (lf 1130493676355878932) (lf 1761491) (lf 1761491)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838725143) (lf 1144013269854871604) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 109962706092076) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 1130522264866586662) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 8707908119275567382548) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414891845003001860) (lf 138546786844688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 7896125297933001785398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 1108004265991782488) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 8707800041680603316260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 9003056057440805912656) (lf 13221798021)) (node (lf 7315234829) (lf 7896125283639350624284) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 738675560435449868) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 8560226073697495678984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 117653516083230) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573477) (lf 9371729708147047514152) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443482309) (lf 1130537656821645332) (lf 16443482309) (lf 16443482309)) (node (lf 140204310421687) (lf 7969741115451901263886) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972877321) (lf 1144019866924638272) (lf 5972877321) (lf 5972877321)) (node (lf 499763) (lf 7527091332868290822190) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1044936279022436408) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 1153012774138593302) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 963864884028997648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 9298077853035035983936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 1130538762238869612) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1153052357497307172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 1153055659521900632) (lf 11208417415)) (node (lf 25841409253391) (lf 900814488306286622) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1130537656284774412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 1153051256106614792) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5435957263) (lf 783720896249823267) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 7896107275837910876200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1071941933532561430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986815033) (lf 1153035863346249742) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269899) (lf 1135024762163740739) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 9298167915131978907694) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1044942876092203076) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1153040261929697302) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 918834384642424848) (lf 1384489) (lf 1384489)) (node (lf 1892487) (lf 117661435084876) (lf 1892487) (lf 1892487)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 1153049059096592422) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 9076870042139403075640) (lf 1335429)) (node (lf 101716168335525) (lf 1135030259721961488) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564335817) (lf 738675560167014408) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 7969669054559328321544) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 123151745310736) (lf 9597722763) (lf 9597722763)) (node (lf 4362444817) (lf 12885426206) (lf 4362444817) (lf 4362444817)) (node (lf 44535388905489) (lf 1130531059349127182) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 8707691942095406694412) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 1008901980485607470) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1071946881670430756) (lf 5973401673) (lf 5973401673)) (node (lf 114852565098911132447113276) (lf 7674674278363839266836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1835200) (lf 1008892084880637968) (lf 1835200) (lf 1835200)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 1130537660848177232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 9002839860469435924516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 9076843027138708570180) (lf 2483200005)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 1071941932593037320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108407095464) (lf 7674674271766769500168) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 6641602578033813061672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 1153003977508569102) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 12214255651) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 8265105209906579554348) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 1130533259983028262) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 1153055654958497812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 810740295393411088) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559289) (lf 8265105215404137693238) (lf 17248559289) (lf 17248559289)) (node (lf 827427) (lf 1130533264412213352) (lf 827427) (lf 827427)) (node (lf 3178801) (lf 1153035864822644772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 9003074071839315427408) (lf 1543577607)) (node (lf 130303739125901) (lf 117658213859356) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1130504670935449612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 9076734907762302648328) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 1335326) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 7527082322370501181480) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854691524) (lf 747682760361295894) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310192311) (lf 7969822180245194080270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155861) (lf 13422362691) (lf 5973155861) (lf 5973155861)) (node (lf 516147) (lf 7379562416274619760686) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1071957876786708536) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 8781478923887937257494) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 819750793317302288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 139650862661696) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 1153022670817132582) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1140924423) (lf 10938990608) (lf 9076897090125446414440) (lf 1140924423)) (node (lf 105015105872015) (lf 1135001672419213342) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 140754333827084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182190) (lf 7674485122781442850828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5435957257) (lf 810742495423397932) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 9371846801737359360040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 1130538756467507222) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 9076770939857856561166) (lf 7852466233) (lf 7852466233))) (node (node (lf 10478164998020038606868) (lf 15033172035) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372394033306) (lf 7084369478396991160372) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8523620447) (lf 1071964473856475204) (lf 8523620447) (lf 8523620447)) (node (lf 3293455) (lf 1153056754604359702) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241189) (lf 1144014369366392848) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 6051171642093026263048) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 1153055656166457382) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 8560226106682844512324) (lf 1204363)) (node (lf 128105521160359) (lf 774704900767727644) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270217) (lf 828747552714588168) (lf 14564270217) (lf 14564270217)) (node (lf 1892519) (lf 7674584199774221926408) (lf 1892519) (lf 1892519))) (node (node (lf 13624270987) (lf 139648916504592) (lf 13624270987) (lf 13624270987)) (node (lf 1369119578441187344) (lf 1135017065582231582) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1513262256791027728) (lf 1098963530759962638) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9224480056519836713138) (lf 7969930265536739541004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 1135002771931029550) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 9371756731943835041836) (lf 35737953558581) (lf 35737953558581)) (node (lf 729161) (lf 140754334023716) (lf 729161) (lf 729161)) (node (lf 1153060609606910172) (lf 1153022669609173012) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1351843) (lf 94560953024528) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 117659824472116) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 140754334384208) (lf 17248821471) (lf 17248821471)) (node (lf 3522847) (lf 7969876235535350530084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 1153052359644790852) (lf 10000343173)) (node (lf 15772000427) (lf 7527082315773431414812) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1107970729612066824) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153022668803866632) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 1144000075715338268) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 94569274638376) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400389) (lf 972862741596012564) (lf 16443400389) (lf 16443400389)) (node (lf 7986896951) (lf 7674584203072756809742) (lf 7986896951) (lf 7986896951))) (node (node (lf 117659959222418) (lf 1144014369366499382) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107974313) (lf 139649520484396) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 1107976778201088038) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 7674584207470803320854) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 11274616848) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9076770951952484466724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 1153055658985029712) (lf 2617434119)) (node (lf 129753983303820) (lf 139648446742556) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886871749) (lf 1130522263121756172) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 8781623031379431981064) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 139646432993310) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 7084369471799921393704) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269451923604) (lf 1130511268676403222) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144050111280234678) (lf 1153022669206519822) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1261056277933637652) (lf 1008918473160097859) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 417819) (lf 8265042160611307880494) (lf 417819) (lf 417819)) (node (lf 8389369885) (lf 1107986671322202139) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8560172038198548529174) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 963865983540641808) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761481) (lf 117661166649416) (lf 1761481) (lf 1761481)) (node (lf 7852630117) (lf 140754334679156) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 8560226090190170095654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899282953) (lf 94562496643088) (lf 1153055660998295662) (lf 4899282953)) (node (lf 1071952929991475342) (lf 11677319198) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958097) (lf 738675560569667598) (lf 1958097) (lf 1958097)) (node (lf 17114718443) (lf 8707529812508821061644) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 117659019165736) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650899) (lf 1130494776941264932) (lf 16577650899) (lf 16577650899)) (node (lf 1693417238545760312) (lf 1153051256509267982) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 121506572181645) (lf 16912769148) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 100067638165556) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1107993270875504708) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 7969741127546529169444) (lf 3375385) (lf 3375385))) (node (node (lf 31338833174537) (lf 963880277192015888) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9372081014206750490710) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7969633025762309292040) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 1153029269094957112) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 9002983986652628320312) (lf 90119)) (node (lf 7046766629) (lf 963882476215304208) (lf 7046766629) (lf 7046766629)) (node (lf 12101460473106039078920) (lf 1130480481410842632) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449927719) (lf 6789068426640514777096) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 105564055535632) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362461229) (lf 864791188308672542) (lf 4362461229) (lf 4362461229)) (node (lf 16040681615) (lf 882790748645785614) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 810743601377476654) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 9372080988917983051816) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577650839) (lf 1130517866685792292) (lf 16577650839) (lf 16577650839)) (node (lf 2089211) (lf 7674521155976508391444) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399822) (lf 1144052852273938499) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1130522267685158992) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 9076545771971115532324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3309923) (lf 1153035866970128452) (lf 872488965)) (node (lf 128105521160329) (lf 1144000075715035164) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 1130517864806744072) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42333143932939) (lf 783715955829489692) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717969971) (lf 14362001438) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 140754333843470) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564533) (lf 1153049057351761932) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563219) (lf 12080930868) (lf 2080563219) (lf 2080563219)) (node (lf 3825655849) (lf 105564659515436) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687688) (lf 936839992360697894) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544365527102) (lf 8707800032884510294036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 109955994861584) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7896107283534492270646) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441489) (lf 1071975468972752984) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 1153029267752779812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 9076770976141740277840) (lf 13221601413)) (node (lf 3020251173) (lf 9371765730346996776988) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 698139315498287116) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 9076680864566774104072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 98960543219742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 7895990182247599030312) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 1130533258775068692) (lf 16443449541) (lf 16443449541)) (node (lf 69826975260759) (lf 9076536752677232869390) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825393685) (lf 12885450816) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897448) (lf 9297969756748374245422) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056403) (lf 936849887965347896) (lf 2056403) (lf 2056403)) (node (lf 141304291655872) (lf 9076536757075279380502) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8412526040113556504708) (lf 864785690750451728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 9298059838636526469184) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1099008061853302892) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 9076843009546522525732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1153051261475323992) (lf 10134610055)) (node (lf 3154436111) (lf 1008898681950502942) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 1071941932861472780) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 1008898681950724136) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 100066832859176) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996333166656897046) (lf 1130531059885998102) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913369) (lf 8560226076996030562318) (lf 7986913369) (lf 7986913369))) (node (node (lf 221203) (lf 1008923970718318659) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 117659421818926) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 1130517868833275972) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 9076734915458884042774) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 900818886352863248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794311) (lf 138551887888456) (lf 15503794311) (lf 15503794311)) (node (lf 6778560549) (lf 7674476113383164837896) (lf 6778560549) (lf 6778560549)) (node (lf 3424585) (lf 8781623047872106397734) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1153049060304551992) (lf 1106053)) (node (lf 7046897705) (lf 1008923970718318608) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1130484879457419272) (lf 14564270277) (lf 14564270277)) (node (lf 1908967) (lf 6789077433839769534472) (lf 1908967) (lf 1908967))) (node (node (lf 109962438189188) (lf 112155286855696) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362461201) (lf 12214255646) (lf 4362461201) (lf 4362461201)) (node (lf 1071978771065159822) (lf 972862741193359374) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 8560027917512914272268) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 918829992434565166) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 7527055302971760164908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 1130531060825522212) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 7231862348601457147924) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1835164) (lf 783712100156669968) (lf 1835164) (lf 1835164)) (node (lf 4362592287) (lf 9298059832039456702516) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1130533262801600592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 7969822192339821985828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1153040265016705092) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 92369446043676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 1130531058946473992) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 8707610875103090622472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217805837) (lf 864776894858919964) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 17046683678) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 747682760227078164) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 7674512145478718750734) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 864791188510081078) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 7896125292435443646508) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1044926383417786406) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 1153049057888632852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 139646432690192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 8265060179407863906358) (lf 12953575609) (lf 12953575609)) (node (lf 9445746397716005191888) (lf 1130538760896692312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 8781587017975575740452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 9076843033735778336848) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1130493675819008012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 8707800026287440527368) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 123156241842206) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 6715425583125804515368) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832672917) (lf 140747891441684) (lf 14832672917) (lf 14832672917)) (node (lf 135805995245751) (lf 1153012773601722382) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155863) (lf 918844280247222339) (lf 5973155863) (lf 5973155863)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1130531062167699512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 7674674279463350894614) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 11543085072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758963909) (lf 117660629778496) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 140754334613612) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 7674674288259443916838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3539327) (lf 8781713156148537688168) (lf 1237127)) (node (lf 61026049777679) (lf 918828887084204062) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 1107970729880502284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1153052355618258952) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 8265042157312772997160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384979) (lf 1130534358420930582) (lf 14564384979) (lf 14564384979)) (node (lf 7986683961) (lf 8560262105793049591822) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286173) (lf 1144031961552699459) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 138550143057966) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 1130531062973005892) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 1153049058022850582) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 963870381587218448) (lf 2751782949) (lf 2751782949)) (node (lf 126458200129670) (lf 123158993305676) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638241445) (lf 1152998479547695112) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 8781713119864653971494) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1153052358839484472) (lf 1138823)) (node (lf 92919941079177) (lf 16912449552) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638077641) (lf 1130493675550572552) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 8559964864919107715080) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 1335312) (lf 11476770955) (lf 11476770955)) (node (lf 4362412049) (lf 918844280247222302) (lf 4362412049) (lf 4362412049)) (node (lf 53331750395921) (lf 1062934733740933134) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 11677319203) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8264952087519248678956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729175) (lf 1098968479434702884) (lf 729175) (lf 729175)) (node (lf 141304224719085) (lf 7969822183543728963604) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15033958556) (lf 10469212176) (lf 15033958556) (lf 15033958556)) (node (lf 8523341879) (lf 9298077846437966217268) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1107999867945271376) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 9076626836764408348708) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3195245) (lf 1153049061109858372) (lf 4630683653)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 7969822176946659196936) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 10469531676) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 7084324435803647606824) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 882790749048438804) (lf 14564352197) (lf 14564352197)) (node (lf 16443547829) (lf 6125057700878335901710) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 12215148598) (lf 118209782145159) (lf 118209782145159)) (node (lf 532537) (lf 117659287601196) (lf 532537) (lf 532537)) (node (lf 1810643) (lf 1071947981182058534) (lf 1810643) (lf 1810643)) (node (lf 141304359002337) (lf 1153056754470141972) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517145063557) (lf 864783491727163408) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922744) (lf 117659958689846) (lf 140750441922744) (lf 140750441922744)) (node (lf 876647) (lf 1071984265065775208) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 8560262117887677497380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 9076861048134287851600) (lf 2617319431)) (node (lf 130303739076749) (lf 9371909845535072895004) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 882790748511567884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1153035862943596552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81604190059559036492267526) (lf 548894) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 990910679371776148) (lf 1130494776001740822) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 135805189939383) (lf 8560117990604973473806) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5973155849) (lf 1135017065582231619) (lf 5973155849) (lf 5973155849)) (node (lf 516123) (lf 105564793733166) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1130534360702631992) (lf 6510321693) (lf 6510321693)) (node (lf 3416479) (lf 9076626829067826954262) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 864786790262095888) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 7896125307828606435400) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899020807) (lf 4496539664) (lf 9076870070726705397868) (lf 4899020807)) (node (lf 131403384938639) (lf 1144008871808172062) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712331) (lf 698139315632504846) (lf 1712331) (lf 1712331)) (node (lf 1648378493627318318) (lf 7969633027961332547596) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10035389073414974177288) (lf 819749701120606252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 112161460944936) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 140747891458070) (lf 16577667287) (lf 16577667287)) (node (lf 7047159865) (lf 1153040261392826382) (lf 7047159865) (lf 7047159865))) (node (node (lf 10478164998020038606860) (lf 1135030262339436640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 6789149506826970382372) (lf 3457297) (lf 3457297))) (node (node (lf 3825541159) (lf 900825483422728208) (lf 3825541159) (lf 3825541159)) (node (lf 44535120437257) (lf 9371954913417183887446) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 6124958618387998687240) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 7674728341350577111096) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 8707800059272789360708) (lf 1335435)) (node (lf 128104447402121) (lf 819740897712521244) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 1130504670667014152) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 7969732104954111623176) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 139646432993296) (lf 13624500363) (lf 13624500363)) (node (lf 1369129474180055056) (lf 963882476215304222) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12396644407632368042000) (lf 1130537656418992142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 864790088998453300) (lf 12147990677) (lf 12147990677)) (node (lf 3825655861) (lf 7527091331768779194412) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 828753601303609382) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054703836) (lf 7674728321559367811092) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 95660598870032) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 123709890961617) (lf 1044953871208480856) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 8560262142076933308496) (lf 11074084997)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 1130538755527983112) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 92369915805726) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 6641611585233067819048) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 1130522263658627092) (lf 14161584277) (lf 14161584277)) (node (lf 8523800679) (lf 7969732108252646506510) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 900825483422752832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719529) (lf 9372080991117006307372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (node (lf 141304291885280) (lf 7969732112650693017622) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 125906229502117) (lf 1144006672784883728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 140753058881640) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1153040262869221412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 8707908156658962727000) (lf 9597689991)) (node (lf 1062944631225090188) (lf 783718697226534942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1044920335097200652) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 9002983960264349253640) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 7379517376979811090472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269854576788) (lf 936833944711200790) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1112522164304265398) (lf 7674728318260832927758) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261056277933637640) (lf 13690830883) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 94905178124558540946620442) (lf 109962840309806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 1130538758749208632) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 1153029266813255702) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 11677319184) (lf 127005875314855) (lf 127005875314855)) (node (lf 1892553) (lf 9298122893429356281928) (lf 1892553) (lf 1892553)) (node (lf 7315693637) (lf 140754334695542) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 8707800042780114944038) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 95668450738192) (lf 1153056760509939822) (lf 79791760605864921497911300)) (node (lf 1071961176664260750) (lf 900818886352863262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712271) (lf 747682759824424974) (lf 1712271) (lf 1712271)) (node (lf 140203773485231) (lf 1153002877862707212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 123156577386536) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 828752501791981604) (lf 14430134423) (lf 14430134423)) (node (lf 1024123) (lf 1153052356020912142) (lf 1024123) (lf 1024123))) (node (node (lf 990878240020267148) (lf 16912449603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1130538759554515012) (lf 15101321431) (lf 15101321431)) (node (lf 3408153) (lf 8560036937906308562980) (lf 3408153) (lf 3408153))) (node (node (lf 57728185999399) (lf 1008916274136809488) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 138553498501216) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 8707502788712033533960) (lf 7449944167) (lf 7449944167)) (node (lf 3408215) (lf 7969930289725995352120) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 9076770962947600744504) (lf 155655)) (node (lf 57728185999397) (lf 13690830864) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123517960) (lf 698136016694919176) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798631) (lf 7674512142180183867400) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 105557613084688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154485265) (lf 900819985864507422) (lf 3154485265) (lf 3154485265)) (node (lf 1958111) (lf 1130511268139532302) (lf 1958111) (lf 1958111)) (node (lf 17114718383) (lf 7231862344203410636812) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 6641611587432091074604) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 972867689868099620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 7969669061156398088212) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 85763920461840) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 7896107282434980642868) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 1044949473161969744) (lf 2089183) (lf 2089183)) (node (lf 3375389) (lf 1153012775078117412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 8560262135479863541828) (lf 1409359877)) (node (lf 828755251310133384) (lf 6346436651858344083484) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502109321) (lf 972862740790706184) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 7674593206973476683784) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 783712101566103580) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 1144031961552699422) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 698140415546802196) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 9076861010750892507148) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (node (lf 3825655849) (lf 7527172396562072010796) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 1130517866820010022) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 1153035863748902932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044227608610) (lf 112155286552592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 109963377180726) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 1130534362850115672) (lf 15101272273) (lf 15101272273)) (node (lf 3326245) (lf 7969930278730879074340) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1153040265822011472) (lf 11074183301)) (node (lf 3020201997) (lf 7527136358968959959068) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 1153029265873731592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828892453707914) (lf 109955995164702) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 8264925063722461151272) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564237461) (lf 1071941933398343700) (lf 14564237461) (lf 14564237461)) (node (lf 69826975031351) (lf 1153011674090078222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972877333) (lf 1135012670153392192) (lf 5972877333) (lf 5972877333)) (node (lf 105565532881064) (lf 9371756733043346669614) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728667) (lf 1130517868027969592) (lf 1728667) (lf 1728667)) (node (lf 141304157438144) (lf 1153011674626949142) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368103) (lf 900814488306286608) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7896125303430559924288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1153049058962374692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1153052360986968152) (lf 11208351879)) (node (lf 7449468967) (lf 11274616862) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 9003074032256896827400) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140973577) (lf 1134999476013858856) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 9371765736944066543656) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1062934734277804054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 8707800029585975410702) (lf 7986913337) (lf 7986913337))) (node (node (lf 1286299) (lf 14362001475) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 9371909855430677545006) (lf 1466539) (lf 1466539)) (node (lf 2072797) (lf 972885282054144068) (lf 2072797) (lf 2072797)) (node (lf 3326217) (lf 1153035863883120662) (lf 3326217) (lf 3326217))) (node (node (lf 8486322021408760414342) (lf 12080021520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1892567) (lf 139651399532616) (lf 1892567) (lf 1892567)) (node (lf 15906709733) (lf 7969624018563054534664) (lf 15906709733) (lf 15906709733)) (node (lf 3457353) (lf 1153040263003439142) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 9076861034940148318264) (lf 1138821)) (node (lf 7046766601) (lf 14362001424) (lf 7046766601) (lf 7046766601)) (node (lf 15638012101) (lf 698140414741495816) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 117658683621392) (lf 1138699) (lf 1138699)) (node (lf 4362444841) (lf 1144014369366392862) (lf 4362444841) (lf 4362444841)) (node (lf 1712209) (lf 1130522263255973902) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 7674674273965792755724) (lf 7986896979) (lf 7986896979))) (node (node (lf 3557007381) (lf 963865983540813870) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 95669054717996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1062939682415673380) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675216444) (lf 7674584206371291693076) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15033958556) (lf 819740897712504848) (lf 15033958556) (lf 15033958556)) (node (lf 8523358271) (lf 9371846808334429126708) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1071971070926241872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 8560118002699601379364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 8707908145663846449220) (lf 2483134469)) (node (lf 1044936279962468488) (lf 6641602571436743295004) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 1062934733338279944) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1153012773199069192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 80999653353768227677749252) (lf 918820090991370268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 1144052852273938462) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 1130494775867523092) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 6051207674188580175886) (lf 16980549861) (lf 16980549861))) (node (node (lf 30238650327059) (lf 1008906383028650038) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639465) (lf 112161729380396) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 1130531060959739942) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 9076861015148939018260) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 774711497837576208) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 112162400469046) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 140754334449752) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 9002947946860493013028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1153049061915164752) (lf 1105927)) (node (lf 95119232770189) (lf 9298077833243826683932) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 747682759690207244) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845393964) (lf 8781587002582412951560) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 17043571204107) (lf 123151745310750) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 7084360464600666636328) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482261) (lf 140754333892628) (lf 16443482261) (lf 16443482261)) (node (lf 140204310323415) (lf 7231952417295469838350) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825377289) (lf 1008916274136809539) (lf 3825377289) (lf 3825377289)) (node (lf 499739) (lf 8264961095818015064110) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1062950677531951160) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 7969822184643240591382) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1135001672419213328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1089999768121016482) (lf 1099009161364930670) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3408193) (lf 8560118003799113007142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 89620666875920) (lf 9003074085033454960744) (lf 1368199)) (node (lf 96218744414351) (lf 1008900880973791262) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1130538755796418572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 1153056753664835592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 783720897659125804) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1130537656955863062) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597337) (lf 8781623034677966864398) (lf 7852597337) (lf 7852597337))) (node (node (lf 10478020865789331144716) (lf 15033172003) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 139649654702126) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 1062957274601717828) (lf 16980353181) (lf 16980353181)) (node (lf 3162383) (lf 9076861016248450646038) (lf 3162383) (lf 3162383))) (node (node (lf 31338833174565) (lf 12214255632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 5460875831733246869512) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 9076861025044543668262) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 9076897063737167347768) (lf 1204359)) (node (lf 128104447402149) (lf 17046683664) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399305) (lf 747682759421771784) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 1153003977105915912) (lf 2023655) (lf 2023655))) (node (node (lf 13624254603) (lf 548880) (lf 13624254603) (lf 13624254603)) (node (lf 11215908652483279650832) (lf 963880277192015902) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53331750363153) (lf 1071941932995690510) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 7969876222341210996748) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 11678277678) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1130537657895387172) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131228) (lf 8707691946493453205524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 1144000075715018768) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 9371864822732938641460) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 1130538760359821392) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 1153022670682914852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 9076861041537218084932) (lf 4630814725)) (node (lf 11745468587) (lf 7527055294175667142684) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 1098963530357309448) (lf 1679563) (lf 1679563)) (node (lf 109412288176133265261412394) (lf 8560117987306438590472) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835723) (lf 1134992876326379548) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 7379472340983537303592) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449555) (lf 1130511268542185492) (lf 16443449555) (lf 16443449555)) (node (lf 1135041812513980596) (lf 6789140487533087719438) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100065692762246) (lf 12214362166) (lf 100065692762246) (lf 100065692762246)) (node (lf 466985) (lf 123156845821996) (lf 466985) (lf 466985)) (node (lf 1810635) (lf 1098969578946330662) (lf 1810635) (lf 1810635)) (node (lf 141304359002305) (lf 6125057705276382412822) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229469349) (lf 900812289282998288) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 9298122883533751631926) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130534363923857512) (lf 843843) (lf 843843)) (node (lf 3244337) (lf 8781623046772594769956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1153051260938453072) (lf 1543626759)) (node (lf 95119165653132) (lf 123155772080156) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724082885) (lf 936833944040112140) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 8560262102494514708488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448974183116652550) (lf 138549404860446) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 828761849185206420) (lf 98967321215016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1098999269854691476) (lf 1130504671606538262) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144050111280365782) (lf 9002839848374808018958) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1261038683465875464) (lf 1144024264971190339) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1007679) (lf 7527172397661583638574) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 1098979474550980664) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 1153022669743390742) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 900815587817930768) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758931077) (lf 112163608428616) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 140754334629998) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1153029267886997542) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602697) (lf 92369915805712) (lf 9076897092324469669996) (lf 2751602697)) (node (lf 855780147877691534) (lf 864786790262095902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040730827) (lf 698140415144149006) (lf 16040730827) (lf 16040730827)) (node (lf 1648386740300103726) (lf 1152999579327774732) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1543675923) (lf 864785690951942188) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 9298077839840896450600) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 140754333909014) (lf 14564384919) (lf 14564384919)) (node (lf 1693418338862694456) (lf 8707908115977032499214) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10537312397) (lf 1135030259721961539) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 7527091336166825705524) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 1098986071620747332) (lf 8523604055) (lf 8523604055)) (node (lf 3358995) (lf 7231871364596804927524) (lf 3358995) (lf 3358995))) (node (node (lf 2751782921) (lf 12885426192) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 138552827412566) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 6789041405042750504968) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 7969876246530466807864) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 8781587035567761784900) (lf 1335443)) (node (lf 101716168319113) (lf 918820090991067164) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 882790748243132424) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258185) (lf 8560027915313891016712) (lf 7047258185) (lf 7047258185))) (node (node (lf 7453250302387237781643) (lf 89620666892316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474045837328) (lf 13690830878) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 14027432137) (lf 1107970730014720014) (lf 14027432137) (lf 14027432137)) (node (lf 8389566579) (lf 1153035863212032012) (lf 8389566579) (lf 8389566579))) (node (node (lf 12147925125) (lf 963869287243235380) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1130504672680280102) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7969876226739257507860) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 98959536406544) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 138550545711156) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 1130531064315183192) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 8707745998485074772004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 8707836094666878156880) (lf 13221568645)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 140747891343368) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 7969876220142187741192) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 94568939094046) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 6715398561528040243240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836805) (lf 1044920335634071572) (lf 14832836805) (lf 14832836805)) (node (lf 8523800663) (lf 8560027918612425900046) (lf 8523800663) (lf 8523800663))) (node (node (lf 117659959222406) (lf 918839882200670272) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115288703145) (lf 7527082325669036064814) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (node (lf 141304291885248) (lf 8560027923010472411158) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 8412526040113757855906) (lf 783720896249823248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505183301) (lf 139650191573046) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 8707908128071660404772) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 9003056061838852423768) (lf 10134560903)) (node (lf 129753983254668) (lf 864783491727163422) (lf 129753983254668) (lf 129753983254668)) (node (lf 130306155323589) (lf 1130531059214909452) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1153040260990173192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 783718705078321192) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296204436) (lf 7527091329569755938856) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 1130517865746268182) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 9076680867865308987406) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1261056277933621256) (lf 13690830915) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564851) (lf 9298059828740921819182) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 140749837656120) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7969930271034297679894) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 1135002771930857488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646727) (lf 9371909869724328706120) (lf 1646727) (lf 1646727)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 8781587019075087368230) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261111943) (lf 98966985670672) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 918833285130780702) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730767) (lf 1130494775464869902) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 6051207673089068548108) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 11543273516) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 9371954888128416448552) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1130504672546062372) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040507) (lf 1153056754067488782) (lf 1040507) (lf 1040507))) (node (node (lf 10551816850382935736334) (lf 17046986878) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 7379562419573154644020) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 140750642962500) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8707610890496253411364) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 13422362640) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 139653010145376) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 8781289765007005958152) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 8560226100085774745656) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p35418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb425584cd08ba140c2a651ed80560f228f5c3db0dad471e8f28fa70c1a471c8ecd1d91f15471e8f291c6a3d31e243ca51e7847e0dca8b4d1690fb54796306841907da13dc27a8f3b1f62014c8ef876510221ebc8f28f790332181c17481d0a3cb183420c83ed09ee3cec0a48f8b23c7086c31851e18c1e44b2339c6350ce5477e03e814300563c3c8eec4c71f31476e13281cea3b344b40a58f3aa3af05547c551d59f6613d42d48524a39b473429251d382a23c3a8e8c06d02923cea8e7c6db0dba184422a51cd8b523eca279c5c90d1113be27984ef0a99472e13381cea3930edc2f083c8a38f05547d351c58956141a8e1c6910bea173a8e0c48b1f5946fe02091bd82ee45da8ddc2e9233d46e601480251d1146de4088764a36b017c04451b38c2e0c5603183ec86270c4c1af8314a36300e48c051af8bd218ba8a6c197229946b6031861309e20fb28cfc199233d46ae01e8063011146a63d691a7908e1dc28d2c4f707d9468e008800d026d46860068138a33f180402d81d0a33b08948cdc4310115433e03790cea1b70e9c86d466b884204fe2f58628827704fc00b813a8ccf03ec09045bd8cd616f43335199894a157c23951978bf2071225ec4bd0a99465604980c0a3271a4435b51918d2217d435b518f87460c328c6c5cd0041462e07d8138a31316ec2de8688a30f1f2c41750bf8be242fa0d4c197005e09340d45185823a0b6a8c1c09301bd460604980c48dbf1c1438187408db71b6c2e286dea2ff06740f4c61903d145f61cf90e28f9321b41ae87d70f9145ee17788690f83213c3e051798c221ca436c51778126030a8bac16b02ce030a11cc19f04720082834c7290d11405e17281d0a00f405c37886ef200d405e80b86f520d145ce1538372a2e30db412b516f833a18542e7516d8faa1d7a8b5c05d01311e7e03e879f22d3214c3b047b7908e1eda8b3c623039e45963ea88288ff320443fc516390a21eca8b0c6e31b2d457e11b82769997356415b8ccaa2bb173c38386950a99456e2128628a2b318243154857832e431c0d6475590ae1d5440a858e909b216c37b87578eae21328abc3b7078d455629d854b08d9454e0cb81a88e1b1bf4386515180be02128a7c3b70bae0fcc1e3514d856e176401981aa813308dc04c80de81971acc38c40c7818e003c065514b8aca0f3423651498e0a1614369872ea28f058c1c981290305451635786a90b9d450e37f86bf0e4145061c2864b0e2144fe40d881d0fa51c6e38283a10b021ce439786110ac21c6c295c6390e9d11562c0913e88a311442958454a27f1c1439c913d87421cc289dc57902c604ac0c0913989ce44de8648796a26b15ac38d474f8e061c6438d86910bde173a046c19b007a17dc168821f0385022e046800d01151d36005874f0e9944ce2c88725224b1e3c4095121902e1dfe427877e9de7169c27b91209de3187430d8ed5224a3bcc769850506161b7437886911de1449630d86f50dde3b6476b8505224944c61d38732a25f17b410b862ca25b067417d821b03cd44ae2ec81a8a25313d41f651278976132c2a6512586164402137c09904de037a891c1930ac6062a890c4130a49447e1578372a23b1594237511b8c1a0fb288cc2a7061d445e06f801b027144562d4819282fb059c0be4eed81f604f276aced51dda1bac7694ed58dda1ba476a47338e0a1cca889c19b00960082888c4ab0a99443e2b2854ca21b08dc12b510b905220ee428883a88f311d423c910989fa153264ccc99192e1532883c5f900960f623efc8110fbd441609b801b01bd440e429879ea2031a4436e50ff856a0d0287ec4f708260fb23d3c0fd06e51d4e3a987a6813f05ac04f50fba1860f2287cc0a9015628d287bc6130c3609e287ac55f086e128423650e988fa43c23c9d0e90f2543ce336827c8ebb1e4c3ae88130b2143c623d827ca1bb1a1c86e50ef833a07a2876c101026d43ae07d8136a1bb10dc86e50e990ca204a873c11b022a0082872c5c90d6d438e11b827ca1c3159426a50df86320ed286ec49f0919436e38285870d0e1cc286cc19d0c3607a286bc55f094a11b23b6c8470ed921065f6873917911de64208778906f211c41b50d58abe11b2869c7030e35434642987daa19f186c0f34009801200042ee864d078e20dc42387dc8ff721943fd50cd8f122052865d0871029200e40e8802a1931d5c3ff50c78fbe20443d250c58f76213c3c5472d8e0a1cb2861c7db10a620aa860c6a307021c3a85fc6390cc542f63dd884f10b542ee11b8278a173182c31450b7846e19740d982588c6716ec36c46318c6216ec31950b58eb2217a859c0a10c8642aa858c78f10a942961bf90a4a15f0d9c14050ad833e06841b950ab846e096a854c9ff05262caa853c7030cbe1c72846c6fd2119429637e855b0d461c3a851d091075542863e7878990b21e2284fc1af04ad1ee642c87b8a13b02f40dd825ca1370b1484a509982121a7426b5097854e425611b8372a12705842ad8172a123421c3e7508f8eba1fec273508d8ab61c3a410c79d0fab21443d4475b8eb61f523a5c74b104216e2845c0fb0041422625584d6a10f216442b50858f9a420e432879290c721ac3ccc81d0f311e3e43288628eb31d643c7508182c215541bc81728b2b058c2ba838d0305164e2ca85270b2541fe320836d0a99) (ReplayFast.packedGroup 6 0x478e076807ca3bb18648fa51d58c7615323edc13f0c3a08c411587db1e760bec8e9c4f7027546f612983728fb704fc30e82310456386c107805302863c3c037861b21f60fbc2068f990bae07a427a8fb10bfe188c1e3c02b027e175c1db820f105620b442988110fb61d941e3807d088603b48de8e8883d301bc30d90fb07de07a47d8813f099216ce3718fae83d3067409f820f05fa1b6c0f486871f5a17f42d950fb827e083c1f684f51f6217fc26385b307f63e622d9c13f098e16cc7cc8623076e00ac87d51d1805647728d2c13f081a3e642eb83ef0bfe188a8c3c767230e188a7d4d1870ecd208e3439130827f474409f8e1b1f520894928413fa3c607dc7d4860d027e0fbc6828d0310463cec03683ed234a160c27e8fa707f23e642f591d29047208c8f182e91f6247548ff45018a0248428eac82305c23ea4306813f07de490a411c13f1f5249842f58f9907f23e9c4118f3b1f5701b48d24823827e3ea493085eb1f320fe47d383b70bce3eac2f48faf0ba2478c02a81991a0a340c91180691d7609940e587ab10a6208c0a18f0f098647547d886070d1a16e431a8fad090e120425cc4b90a9947567d492610bd63e6409f83f91f4e0fbc8ea5223827e3ea493085eb1f320fe47d383b70bce3eac2f48faf0ba2478c02a81990c1a0fbc6828d0307da44a42c184ed1f62181c34681d10f56214c0a188231e1e16e426186350a9a12047d651d3a446474a931c4890a99498609f83ef1f5249263068628a48f01b428283eca3c7478c7bc52358cea16e441e88531045478e7d491d1027e0fbc8f152338aca135a8e8cf8b23a2018c9198fa702a6492401d8f0ea4673ea48e88063234a491a911c04907b2133492b51d19f16386c8e892231f16386c7d4813f24663ebc3738fb122523e9c1fc8f99044e4822919c13f07de3ea430692230bd2089c31751338ae644ca911c13f07de3ea4306806f244610a410e862f0bd248d47d4813f07de3e2c8d29232a447386c7d4806f24463e2a92fc16d24bb0ea40c5525b82f2030292cc3ef0c5120d64298834a4af10dc2a65255807e0222929c0d70edf21443b7483f908e20fa910c24b0bba112c9105251827e0fbc3188fa8a49f1ea414d524d898e3c3c925c1431e75492609f83ef0109458e0cc9162a48b00ec04451df8cea210e3d887cb10851dc613281cf0f5a211c3b8924501ae02448ef52479f1604fc1f792311e75491607191dfa25a3a223e1c8650f860d72239c56508e504fe7d4813f00d23aec0318e1b00da3cec0378f79009e47fc20c81990c1a07dc073826523be1d9440887af23b6072c30382e11f62490e27a86dd0b7e18a28fbc60d23ed476e0cc81f723b549062bf85aca47f1a4436b523d8766436a91dc1eb011548b62f391f8827f3ea409f922d1c3548c69188084a47306748675233a4663cea91bc03b010948be8d480d6a45b183420e922d234a48bc7c58225235e482491ac08900761362917c60d083a0fb491685051f6246943768fa6a45b10749158f3b1f1648b4894922ea4670224918c03b028a3c3a917cf3b1f163ec40a286e71e1e13762648fae89b3136429a84dca45b05347d3521d828e4872915c22501154876787921b8076020a903c5e90c1618aa8ecc0390105458e0e7829d0f53458c3d4512d80720212214c60f043a10a4903413f9f5204fc90e92231f1644b490d8f3b234a3e9c0a88f0f008248ac8ec8faea457176c2f08fab242e3e6290dc0e724363aea914c2e303a1485602292148b67131c26485b31f31489e19f818aa44b10dc24650178332405a911c14902aa3cec8d28fa6a44318d4326521f82ee030a896c07700e644b490ec0ed1d1144b6896921ca41f05dc0c5512da41e3ec48968f790c0e06646828d0324363cec8c18261090612240e787ab10a61f6c8d28fa723e205447cc8f0f0bd6011420783d908ce12f28d2c60d2349486e3068d051a06052c0a18fa71e1e10648de83ed086e122427684c30a9944b6306921b225a3e2c0aa8fa7234b10648d2521d81ce3aea90dcf3b029605247d38f8b0832478a90cc5c70041485e2f38045081e485623483d8a427119c22e854ca3ef17ac8fb521189f61532907d1291f4e475c0a58f3b0a0a0bfc09d52018b0615328fdc5970a4947be1db83c8a253182c20c9128a37b010407391bd1d750c260bb8041018504fe7d4813f0612480418481eb0ba2471e307862a8b6717847d743098ba216cc2d791fb1f4e0c242e891ef23f63e9c30691c723ad47f6349837286133de402a91fc86070c0c1848372a3f7183420c8628a3df16cc2d78fab0bb617747d78f99241213147d391ef00aa483c7bc51efa3de1d9440887af241e47ec7bc520f8436475a8ecc17705a6199a09fcfa923b204fa906c853104616e2905c5e7240b07ac31541e7833a079a8ecd201240a3e9c306815523b14826306840f240f17ac317520583d6480e20c8630a40307dc7bc51ff82963e9a8fed1ef0eca20443d791fb839e099c1328fad09163aea8e3c5e7238d405e3039016a3f318e433251f7881e18a28fac2fd03cd47ce306841923cb179c31451c7843618aa09fcfa923ca3e9c8e38f7900aa47bc3b088530fb604fc20791f11f3104fe30691f1027e3e628f8c3b723d947be3068d051a0601f40a58151004600ac8dc8f3b1e1e3e6420785eb07b2)) (q (ReplayFast.packedGroup 6 0x11b2914c43708d9488e3fb87dca353018c88d91a91f360fcc7da521d8be247d288ad1151f2a1ba47c751eb80c6446a21dc43b013d478622391569d0f450c74351db9d0a111c7bb51cd80be45440088138a187430c8a151c19d1a0fcc74351a987fa0fc47ce51978f9a0eaa8b3d1430bae00d48adc82b229b43448f7514980b2099430081cea287175c31151418c260fb289ecebf07e63ae289acf7d07e63dda06cc05904ca073c8d480d8a25f111c8a7512b805a111c1e251178be20f6288ac6ed0dea3f12882c1531e21430606b91a9039d41fe10681f51ef93a2630a81e490cb20fc33a48598c360fb2429c0411d1121463009166909f174c9144847884a4952422c065220920c60329116904f1c2483f482580a2488a40ec05523b5206e0cb912a90231bf48a040cb8e06032a38dc71b08a9203e2bb9142901b17ac8ad417382c205ca0bfc16302fd06160b181848e271bf438941a7832e069a0d6c197035906ae0cb81aa82eb05840ba416f82c205ba0b8c16102e10f0e1db83c2878b0edc1e243cb876e0f2a0c3c163030d060e0b181828303058c0c041d38332074a0e5c1990395073e0cc81ce839b06640e647278dfe1c9a391c6ff0e451c8637f872090131bf4860470f8dfa1c3a388c6fd0e211c9637f87248faf0fdc930479b8fae1e6a3c8c7d70f211e163eb87848f97207440d4783903a1e0a3b3c7cb0ecd1d4640887508ee720443b947ef908a1fba3f3c8450fcd1dd642287748fcb213c3f247bb909e1eea3bbc8590eed1d2642c87488fdb21643f647c590ca1f1207cc86501f11ef643287bc8fef211c3fb476b90a61daa005c851001518de41886368b73209c2dc4807904a16e2298c80f0a611f1e40685308f8b201c2984777901214c21aec7c706b91d263e2835c81f31ddc07c400b8e92002a3a8c751001543f60cd91968353177c0d450d98e0644d2853c20722994236382913c9f6701b487e4fb18c1e44ba137c06704dd041e0b481068d371c1c34d4241833e0902395c7050e551cbe382872e8e631c1439841e5833a07920e2c19b0389070e0cd81c2837f066c0df41c183360702320c7090c811c6638187188e2f1c0c38b42b383420aca38ec7030e393ebe1c3908c9047161c4114fad8c2e491a7d3c06b23c13e661d291489f1701bc86c4f798ad6429a79dc46107b11dc61b38361061d04fe0808771027e3e9c20d91cc9e1f16c433a4ebb84321d9209fc771027e1bd437486ef1f163ec47d785050fb7185c17f91008ee3040479d877100c21f6c7c581451e1e48dc3ed8f8b1e7605347d3841b0201340e29b848c8fb704043ed8fa70ee2086420d808a8fb704043b8821900c2487479d47719e763de402d8d03222a3e9c0a38f0f23823aec3b8813f0c0204041f784111f32175c8b386e90dde3eb47d88faf1f661f6c8f551c180b6040401d8063027e180404283ef08223e642eb91c0a3d71a4439491eaa383459c8e04771827e07e4080805b00c618040cc87708fb704fc30b87daa22b3ecc1d991149a073cec7bc805b1a060fbc7c592310201340e6818fa71e7605347c5526b807e104404452678122035a930c03507913a260bb81211a0b006c0604d03820204fc6828d031d12496c7d885ff24c21b8c7d98faf235a3eb49338f7922cf07e48b351ad8836018c30991ad07da13b4240926989821532933d25b0836018c0ce82190c360fb40f284f1104616a41d983470d661d02932c2190115498679d8f8b0202106c918c0632461496e20d84f52365494631c8660a49b07ac04152158be2485284bc3a3212d3a26744813ea497018410c91d68f631f2c3d852438e521b6a914c20d0c45433e0fe90cea4230bd41b951f5886e11ba8f6c05d0109386e3088e1aa2cf06641339166a2cb45943114427807e109c8da51dd8c2218e42e751d7833a47728e6c4f72399474638a86b687930edc2eb83c8a397186417e9100897b133425e51a5833209b40e750fb876e175c8f641d183320742867c1990c0248a2744c5d51f5e175c2628f989c371ca436b482f81c201f20f4c00300f9040670d810103d204fc0a58f3b0a0a1f6a405c5b10c451ffe0bb812083d304fc70d810103d2052c79d806d02a23c3c77682ff0fb71ba47d84765833a490a1e3c0db004107a670d91d7020104f60cc91ca82033e9c70d813f02020fec7cc813d09ee493209ecfa702020fbc8e641019f4e386c0f48f0f020213dc92541019c363e9c3ed81e91e1e053c7c58765004e04fc10781431e76473408083c71f6204f403e476580aa49440ce8f78878f01b46828d0301ce03b475d8e89222e024c09d813907460bec00881030906122c24482790a9a08dc92d413d878e1d9a080c06d0c2e0bfc1a1813d2202040416e43c78f9620bc1e345b3833a0bf486744dd89c614c43ff884f101507a67d387db09ba3e2c0f484f51f6204fc3718faf1f660b4c1d9834683d33e9c26e8f8b1c3604fc0f48f3b00da03ec09e82ff0b650f1e09f820f234907a609f805303d23de41e386170b6713242d98fb0878f04fc10791d10eca01f40738ebb00d2484487d83c7081a3e623b2c13f0c02083c3b387650f96204441787af242247d2928c05500a63de479d924385f6433a911c60123b513767d3813f0de21372908c069027e0fb4206848b1f323eb48ffc5d70bfa188a8fad1db1d75) (q (ReplayFast.packedGroup 6 0x3ce27d0c0631ede3f04753803920c644040414f919f823a9c01c805d01063f047538f6f20c6442c7c88fef043208747d051d18dea41c27c8c3ef1f223f240f58411083a40dc83886011ef946c62ec8622a2173f04753805d22593f0e30486289e7b099c79e4f91843e3e427e0cf6f20c63f0c77c910b1f8144be01e80849f8301747e05123807a097a88ac5e522a6431c8f7510b8142442c2088417206e41542398447140d442e078841720a94416881882b0c45440610c8f90a19f183c2f6907983ce07940e1909703813f0e7e180e301223dbc02b9078a18717e40e150798142104420e8417206e41c482a8473076e00c42238a871116269c3ec8fc5824a002a7e1cf6f20c6018c7e0c0850076051c7974fbb8bf207027dcc41d01153ce62088f389f6f11ec83a4fb58b0648927d1c4c7206d3e8677890709f27440c0d54f91829a403a7c6c03d01053e262d290789efb00dc2ec862310564344881915722a6110c12191b09e7b122c83a4f39a06e07e475e8ef89de31bd48074ebf806e47ba75ec60124f13ade1f7840d228640da757c60103fe073a755c80b01bd09d613a861521dd3a2613a8e889017075409d47dba1862a1a25cc4c30971036640580d90fb6018475f8eaf08363af475b80830076051c7554eb784323ada75fc41d1d7e106c7784eb7829a3ada778cebb1de11f6e3ed841d10153cde28c849a812b094c31e80949d6b0e741da4e8b8b1e1ddc40a4e858b623dda73fc61903c91f6e405841b0fb527ee3fb84988fe705dc16f47db827e03643f9821900c24764075880b07de486c041803f0c361d940f282610fb63ce47428e8b1e7a0244543805724a61f623edc0eb0fb6283c7c489a90256126c9118e7e8fe7036440583ef0c3627ec06c87f300c2186c405841124363ad47be4f01847e173a75ac0d900c2486c0f282611e6e1bd437786871d693ae629e854309191fce06c861b10160fbc09f87f313f73ce47428f8d0bae3ae23f9d1150fe63e3c37980eb1f863f1c4fd86911f821b7413481d513b91fce88a86f50dde03ac7cb8f931d6a14644fd871f09363e443f985fd04d23c027cfc3a903253e7621b843f243d3e262878a0e9e6f1bd43778f911f123c2c75a85fd1e6e1f5a7bed1051f1d3dde13486748c7f170c33042418c7e025604a82409d73083437586f11f763ee47de869113f61b5c7db871f0bfa09a433c910b0c453ad688a923f1f253a1620d841d1f6927b654384471e7d0366405813f01b23a1475a83ef083a018c2088ebf1d7218040fc89ed22853a1e2c481929d0b036440583ef027e3a1c075841d00c610447be91d91eee476c742849924462a1a743c13f101603641f7841d00c610448ec8e869d1b18040fc90c09d0f03ac02c8e8d0c0207e48a490c10faa02444148e869d1b099402c8f9d1d1a024422380d70ede1fcc24c4f9b8c123e162f3862a9f07018c0414f81888a453a79fd22309313ce620d84111f353cde38f87d91e0320ec33c4e7f9cfe44ac7804f118aca3c3621b846a9d8b0e941b94ec18b120632738c05f01051c5e2b08716941b1e2484049ed9056434454391d91ce1276e02d90ce911f0b4c26947db9e1a3ce206cc80b083a202c03f808107de04fc11487db1d7e3df420d84111f6a3e7450680d90c0a181c7e08fc50902121c7608d0b1a1a0cf489181930a9a16b434a8e1a81b33cfc0f58f7d04ca03ac02c8f4101b243043d5808f0006024486891c91d1a3f0c4478fc50c2e440419e818b02ee44ba447cf3f1efa1ae417484e113da223c4ed814700420e8c78880fd062d28367da80eb0272462c08185190a2a2834761c55d09a93b069218fc68fb7202c3ed8f371d6a016c1f7841b08223af475c86e90dde175c7628ec31d8e21444fd8ec09e6f202c11481eb07de106c2088f371ef63ddc37486ef1f0a3e0c7c386170d2227ec36b8f810e3e17f413486792216450a79bc1eb0c0249ec30081eb0dd21bbc8a487d51052450c3118fa31f423e942e885d30c2e44043488f9f067647423edc229101607ac1f7841b08223cdc93b8eaf1d7a1ba43778ec50fb63b0a79bcf371ef61ba43778f850fb63e0a93bc60124ee49ee93c8f9aa4ef180437486ef24ee49e62eb862310521f548a452779e723e8c3ed8fa0854b0a9490652758abe11aa8d4c4372295202e93a880aa25f051c7884f0d9e1a051c7cd4f43822e041a543c031225d27ee3488e1a901747ac405486590ca2a5c0948ba490cb04b40958a869017202c8e68eb51e863afc757806303f2180402d91b322823b1476091bb04ce21443d685b110c9202e045806307da17ec8a08f43239a04fc0f589fb101544f62eb885093f703ac4fd812b13493d0613281ce90173cfc79b8f4100b209b40e787ad0faa20fc414880b0ce93d0e7a1813f235247ac75f913d2366131476286e31d85491e10e808a9e8749d47a151c1807e44d62f583d893db04ac4f64f43811604fc8e691a900c646cc88d914107da17ec7a180570b7607ac8969247238203ac0489135218309948605247807e0f6421b91fb0919036607580d89e87491c79f8f45098a1b8c7a1527580c22162939c60b0c5d46a609f91a924e300fc937c063010949b601a91c8812f025c0615261843a0184043507f8c1648fa7bad07f1f1e07e47ba52558b5e455a923cf3f07e63ce2918c4d50a86) (ReplayFast.packedGroup 6 0x1edc416829b2286188c12190370baa43f416a9076a33709b47574003884e39a46e58dc90002000c014802b004e3f2481b8f2f0bf24a6482a929b09123be483a808f20e217f428184271cd243044dd89ff1fde1034109919a8913120c24484bca537109c0798e68a533102c79d5297859e048294ac1511e5d3e8e2f291ee811f109c7348fa301e6415423e808ea4ff17ac2108f3b808a3cea900c4530fde1f1a7d1c4271cd23e8c02980551ede48047f74fa39f4649fa946c24705353e8e047847d20aa01a42138e691b9637247d1928d005200ac0128fc9206e3a9c20791072236133422e8f909f47109c73483ff07ea3e8c831528da0ea023c23e905500d2140c2138e6900fa1d843af876321a21f543db87f7027a3fbc0ce92951d4e024c020928d004203ec7b75295a52a011c0248fc9250a40da94ad2950931433e10b90cea52b110c22390370bd63cf2946c12320ea140c09e8fef033a023c23e905500d218340498041251a43bc0f28021042e0ab410d817706220d8412c849908860322931c48324c504f6302813ca51b0104047850304c20a6c121876982ee4652047d075084e39a477c805104d2039c929900f0ed21f543b792871fde183c10d80d7011e0244753806f2472079417b827d046e4a340bb804101814a3677c9253201e109c73490750ed21f549438fef1f4e49f23b4d253201e4a4c2138e6901ce0144281875f0ed21e7403e88531d4e024493f88531d4e0fbc2138e691b963724946903707ea0fe482a90630b4e1494278847509714a3694985eb00924a441ec8fc90886091c058485387de4a4c2138e6924c23cbc02092911f92214c81b84c720c60ffc2f5928c90a7498479785e50356454c15a824310a54a4e2138e69004600a40138fc91e5e4a4611085ed251f0b3c0e1528d9e764152943c605103919e615c92868cef17a431445b58cee16d433c5253884e39a40aa814924a54a2e22192898bca455a943c5e303554a162f291e0887310e43205283854e0c42940c60d081e46ba93fd2611e5d442e03e916d039d140e281910b20e2109c73481f70416080c7f7900f1f923e9c023927d88523dba93dc42b0c6149e682a927788fa3be2934c60d083218ba930c4271cd2050c0a892539ede3eac8315201884e39a47d38fab2337403c0aa9062a217109c1078e689e7b103c1ec49c38c360792281c4271cd2140c1018fc88a07109c73489c3201e140c0fb8fee9387109c1058e688a0707ac2138e69041e41c42f68fa703863dbc167842982863cba213c503084e018c20d912c884f270c0f58429201e08647f784271ede016c11290710c02087c7e48ea7005e091c40d879d0faa3d0477c8f3d039d3e2620d80889387022c20d8502884f3a9c28189c3084e40dc7c483ef085a10c482a90711f6f03c44f64f899d4e270c0454ad5891e111c2398ab8938710a480781eb043e089410c8fc920e23fbc2ec824724861e743d087d50f6e452477c847d20aa03c479e829a8853140c56a919b08523eac7b7442982463e2482a84291d4e03c456a8319044608747e4825f1fde0c4c12382e3138510a62818ad5086200e48a88f6f085240dc2638fb688532b5401c919b04463f2401b85e50a0610c49308fef221610a491287ab2206454c91d81ab04863cbc15a8852a2172b546e58dc9040207d47e4910b1fdd466e281919b15a946b62d385249f13140c7c4850315aa10c46e58dc90a4a160c7d584751ede12e47dbc1451e5d2b567db8fef00c241c42818ad520aa10b437890771b96372442c84ed09e211d49344fb780c641c47db8ea715aa4154106842908fa3be47e0c05924013ede281907115aa4154216912c95ab140c20d820d0a061bc483b84c5206e10a41f987db1d4e2b547f7806122592b5610685030de241dc262903708520fcc3ed8ea700723af48f68ef88853140c6e58dc9085241c437885fd20ee46b483a44298bf6140c2188ad520aa10a40f582010c5e17b47e44ad58a0610c456a92471fdd2b563028fb68853140c7e084291fde181483a8fab09163dbc77c805b05c609940e544298a0610c42fd85af0632372c6e48061085208748859037248a46bc7e480371e5e0b7c91d82b715a21e943ef83cb10b2124428e8ad49f83140c21885af1b9637243d587ad2206469c7e08fef00c210a410e910b206e49147e4923b1e5d3f0628184310c0a41d40318fab09163dbc77c805b04ca03ac06b912d1f81490e017824722a548ee01a82b70355489602d82e303a1487e2ea9037098a41da900c09101c643028edc4c71e5d47462fb81c2a217088c01e8061219d44062f681c09f2312ac9004f398fc21d4c0d54ef1848e445275dc4d120ed140e7c8805f20c63aec011803f007a00e481b8fc91d4e091c7788f3920e2446c27e85032476091c2f28dcb1b9244548a983f10f4a41543ef847507961534221855d094d3ce610283f722293bc61f7841d222a08148384ebb9f22418c7788ef91d7607ac7384ebb80be3aec7f7915107de104420e8417206e41c482a85d70c02188c3ed882b1d4e43440498f7d0fae3f24797819b21153aee02f80851d76403c20e91d09de33e4483180cd22a210748388f391fde3aec7784fc181223a9a7c8cfc11d4e00e40318f9120e210740424fa182ee06327c8c0631f223f0475380391f423fbc0428f3987de)))) (q (q (ReplayFast.packedGroup 6 0x4b9e2598106a5cb14d428352e39f5a216418752e1873615ec39252bd863e4af296fc43f013d4b762f981c0a54b042495252db8e76434a279c5c509e54b6616986b68f931bfc36082a30f921c8a96bc1d703be0d0a96ac7051f21213634b8e688e4f21347d741878e4e218c0c350f3819a43ca969c58721194b460ea8278a0e317dc2f9871c902315cc83843598aae204215fc359048a0afa967c1d700414b363a88806a56315dc95852cb871e1c8a964c80309cd4b1e0d782d6a58b0a9c16d52c38d72048c18952c18af641da95fc5610e314af615190bd870242f438752bb872615e409886c3030e0bbc95cc7c10f2d4ade3c78724a56b12bc08352b3a10e1c3a958c6bf0e454abe12b85f303854ab60d792a925571c5412c52a9835e0b62953c3e70b9d4a9634e82da974b1b045d252a380ce00822e4c5bf0b914a8603690eaa53f0e6c391929d90c6061294dc10f02e54a562e18628a17b42f4160529190ce49f68438808a4c30d9c12c52538cda2d44066917ca3d712dc2a651b18d8e1c8a845c12d05dd41de1ca90718d821c8a831c44f0fde1e32401c80310d51bee42d87570df5217642e87ef08a541563c4877ca06f095c807c23b0cc13fbe02491169f9317bc35b85c98b9219827b7c1230d720c4277cc1d504ed3aee2f292429d4f10748f5408f80ca422a001c0030916023a744c5af039d39a607e82b2899b00a4076879f2299121e30091b0885317b431544278bf2107c79d40ef80ce3a22047c4271cd203bc7f78429011e07c426680471f91023e04784271cd23be40288487206e00ac753807d0ebe1f540778fef1e82023c2138e691df20144243903700563a9c03e876121a216bc8f74ea79df2109c0738e68811f121c81b8003084e39a41fa808e9b9704bc3a644878852121c2639062899b10a40778fef084e39a40f881fb03fe3f24807929120e1121e2438ebb20e1121e2668ea7085201240018dcb1b9217ac79e845d090e12f275dc4290dde3aea266c429099a41c426890771ede1bbc8314f6f898e10a2266c5eb0852012479e8437085217ac02484cd1e7a000c050847b08dd3cbe01383f923dd214e02181c088533cbc930907101de3fbc2138e6903fe009c77c80510006039c8a487af236e01f40a1815108023dbc83190550c263eca077c4271cd203bc8389253201e3e9c7b7842901de41c4929900f1f4e109c73492931f92080c429927d206d4a4e0239290a4fb3dbc2138e69098e052c831485381de41c4929900f04364a4c2138e691df2039c02888530f4a46dc03e83ef0c61214e00180ef20e2494c807927d20ee178c94984271cd23be4073805124863a9c4299074a4a703bc9299070a4fb17a410d9158a4f30dcc882c693056541e62fc804b20f112fe02385f705aa070a077c0ef084e39a477c8051041e039c25f9105206d49de2eb8eaaa3b727fc1ed8a0e897f000c0378dcb1b92476c831840d10b2120425f8f90a3b7109c73486ef20ee134494a40ef8006109c0778e68a29b176492151058056175c83ac07d1d5745343b045038f6e0a6a077c401011f11ec82a4003a0ea140c047907100063a9c75580ef1f9220be2ec85fd220a490a07fc02500a220ba077d1db20c603fc07751db81de1d7c3ea90750a06109c73491db1fde48be02a813ca3b703bc8db882d1d5641d404790710bfa140c8a18623206e17442ea86f5009641dc80782d10426070a8c3c2130ec903be0778f6f1d56000c7539075011e41c42fe8503084e39a48c3804f00aa01447f78ef908fa41543ed9037243e476c831521f89ee103442c51db884e39a40a881551e5e403c17d90eaa30f3aac2138e6900063a9c012850323c503be75584271cd2000c75380250a06014c8f191b7105a1d7c3ea80ef1f92109c73480531d5641d404790710bfa140c07f90630c46450c2e885d50dea40dc83b900f00960b440e18213027a3fba07fd1b7105a3aac83a808f20e217f428186232286487a077c08f20e241d42818eab0bb2109c73480031d4e014c07780ff20a903be01285fd01de461c03e40ff884e39a40018ea701fe023c83885d9084e39a40298eab00063a9c012850300fa1d8488192429d573aac8ed8f6e9d57000c753808f20e2109c734840120aa100c8318eab20ea3ecc30d847d1fde3be402a826d012248bc8cd51db811e41c42138e690806418c1fd90370286476a75bc47509db13c4276854c9d57109c73480ff81c249da001c08f20e2109c73480030802100c1fd905520c640dc94c85bb098e3ecc93e40738886455a001c08f20e203fc7e485d920ea17f42818073230e000a039c4271cd2013c029805500a201cc7b78fef1df2140c8c189bb13fe202e1ed880a8007000c28184271cd201f407380f324f105ee02081770cce0ad479c91ee81ff000c28184271cd203fc77c805102f63a16073807c82f703fc77c9075011e41c42fe85030ebe46dc41d882d1d0a188a07fc09301fe3cbc0019075011e41c423e905500d217f428184271cd203cc4dd89ff07b605448318eb7105a46dc03e805300aa3dbc7558fee81ff109c734804303364a7477c80690126008407d8f6f00a6000c281929b00fa1d8c3fb80ff1b96372423e926320aa05ec24c844322ed4a6e94d847d20a94a760218003084e39a40289075011e41c42fe850304d2039c03e8763236e) (ReplayFast.packedGroup 6 0x1d8e07980ed21d2315a004c04702d605a488982610046002447f8763161a092c14d87b5106a488465a8143029e32ee66c8d41163b0bec8d1476382d605a4889807d0ec21d8c86887b70536092c62a8c450bba3cbc8e4915718b231a4993931518ba085c307842b235d23fe6328d730496112c55c81b503aa084c5898b1d063e354a004c16b02d2444c47f805302d605a48899313001204e40298009230e4cc427b814f02aa32ea004c6351892002466c53318c6a31446a080098496112c004531380a6331c675814f230e354a47fc00511fe2c3297ec47d1b1d2c3662a83f508fa315a47fc24b05361ed43b580b111e711f499347a9a632312c68980ed05361ed441a92211a021a2e0248ca902d2053c0a18cfd19a20bec09b429991f20db412d931326324cd414c868b11e6304c07688ff161a1ea467c4b0da6260a6447988ff0d16304c076836d04b623e499a9319135e186c8778b0d0436328c67e522f8aea4bf2651c1550292341c7d58cd0961b008c60980ed0462342c17d8cd100a62c3403e83fb028634040248ca8961b174c31a87610ec620d43db864d268a112463d847d027d23fe60981eb264a083c0f2860f1a1523ce14c931311e607ac9928203040a07943078c2a91e71a2c14c836d04b623e49899335263205ac0d487a10f6e4d1447980df180d23ce345836d04b623e498993350c6a4c642ef81a90f4220dc32684490f6e4d1491087a502d603b414f934b032e4c6447c802306da096c0b3804911e632e451a80a511fe0fbc207882f1b0d23fe47f8167146a2cac08580750ea123ce0b580df0752059c0c885ab19451a2e14c836d04b623e49899335263214ec2a0854b0a8e209c0118c4b1806177c10191530f3a1f54586868b245e313a345c6351896177c011820322a6440c415879d032e004c1b4933118ba183c10d90ef18a223cc62a83b726821d2c34585cf0bd231a416c82b9162d4d063018c6d22524c72479cc511896065c0098369009217ac62282d70b9e0adc34588f3160e1d2c301867118da1b2c58d53318bfa188c1fd840318aa3164024921f263731140a18c48961b0db412d816b26622ac214cc36d04b623e4989933526322c34625829903d608140f68c5d2636313a14cc5df0046059c8a987a10f6e4c84621826924ba0a62586c53b0a9623e401f847106da096c9899335263205ac9a08b0d03521e8441b87b724424d149a5c0df19094d1613480e305352c3601f816b1a02112c586826901be31ea9a0c03f268a34042259340a68b07ac01f820503da4d042258d6b263634829a0d34116194cd698c854b0a7631946899345269630cc01f84711ae6112c55c820503da4cd29a5d34518ca03b410189aea68b177c632854b0a7607ac0d487a50fbe4d1401f80491866331c076934708de363c9a4c44913914d1e0b48167029e05440a18d531b4a33ac2d38137067a063a9a2cc65004635cc99dc44b07954c4e47c836d04b6152c0b481670a7605ac889803d008e11c49898d7318ca30cc663844b049628c499d81b52687043c589533b957207dc10793359a6a36d498dc60f03c94c4e29d854b02d605a4889847111f200f41b6825b0c6a4cd499d8c032636313c0f285fb0c1e31741079312a63707dc98d533b84964cec2258b0d15724d0614589c8a677092c60f80ed267634840f2860f1ad6083c4d7533b84ce07dc5585335808e00f40b581692226008c0f5933504964cec60f8cb501da4d0469087a984ce181402a829b0f52073a9a0c16b02d2444c109814f1a814cfe1b1836907de10042018d631ace3e2c42c861b1f664cf627a8310a677112c2ee9221267320e499bc7df07954cd60f58635007a300c98d8c4f042e31742fe9312a637099c302805523bf477c0e748f9a65a23e41b6825b02d20d8c0b5931b263e09e298dd31926364c840b4816b263e4cba998c26901be310a98cd33126323182998c2470496343a997d32f04d2099469a532f8a96150429d854718fa099c64c532182d6037a47cd32d06c60db412d9321091609dc47c816902d64cc49978020a66734841328c84a663313c6218c4b04ca092498d532f86da096c47c824b11f94cb60b4816b265545b68b6807ca657066c0105329871a0eaa993d3270892111462a532798ae112c6b15325a64a07b41018c16a64b33e40fb8c12a6474c8c10281f919f14c8e68581ed1a5923e61b6825b02d205ac0108c610336343c123816711464c8c47c80a910f14c8e630819b1a1e091c2a5853b08de11fc43c80e319294c860b4816b263f0674010531d82aa316298dc16902d623b401053198492312a98ac19d02d205ac98a820f18064c5e01e8020a62b05ac0b485fd033a0084989c16b02d2444c62a803d008e300c62283fb22cd4c4609581808197159c06550798c3601bc83c41bf85a206fa987c0ad02e94c362f885ef09a54c2e2aa929aa61312ac28f84d48d630b5413f46ab8d561ac42e753078ae62044892858ea60b155497c4811872a2042981c55525f243342c753018aaa4be4866859088e705f42688472a5ff02ec0be52fd830a4bee3c9858ea5f30e0c0538174a5ef10dc23852f583aa09ea7bfc56f21a538867108fbf03fe3dfa13fc5f7038909ee13f836104f54bce03483eca5e3075418952ef83aa4bb63b88278a5d71d6c29852db8ac24b6a974c5531011)) (q (ReplayFast.packedGroup 6 0x20de1728acc884b109431741ad835a4cdc3d2410b87de20dc42b915680eb03c422389c8800b00141b6825b11f22c4c6b78075185e00f468785e50076330c98c853b0a9611c4630810b09163254071883908f6362c2238b2711e60fc46d04839882e27242238d8a8217001447c8075185e00f46879319162635bc63080231b8220e475d91150f421edc0858db107e6362c9a2847d1929042e00288f900ea30bc01e8d0f06da096c5898d6f18c220e498c803b198614ec2a3810b1b162b5658684d4821714ec2a58471088e042c56a483983d608147dc8db080eb001447c8b131ade318401180751a1e011c6588db1041e0fec940848b1b8217f43ed8838a503001447c8b131ade008c63080751a1e011c6588db107f6083c64a80ff0ec246dc868882d150e362c8ff927b88f63702658ccb119853e9e0a78d4e996305444e5c1431396368203ac2031d761e943ef91b70f3a1dbc03a80ff250a20e464a407581da0fd403a8d8b08f611f46e08c951947024413480d6962700fc0248c2f198605446d0814319ce28ce0b484f70271272e7d58ce6907311f46c540a582a23682002c8f9107200142a3853b001300fc01d84d4800b0db412d88f900120014052847b139528c604880e30161272e125836d04b6152c29d89ca90730db412d88f900120014052824b0a9614ec5188839139711bc6118449139528c6052854b0a7600fc2388a3114662c360b3881a946700fc12593271396358a518c53b0a9600fc238803b0496177422588f308f632e44e5c0f1139123ce0b384291037169c0c64429807a19ac55c84290862272499180e301e203bc644466b82ce28c401d803d06d2043c589922705ad10a62148b27007a059c51880231572043c1e587e10ea618840d68d0a885300fc01d84290c1246bc085c167146200ec01e8369044a0b5c9a140a58046152c29d8369180600fc01e803b08e2315498c8c4b014a3174304842902164c9c0d48431235e089462882d706622c4a0d4c53b0a8e1352085c609085e19da052c20510361e943ef8f8108f6315a002c009000a23e4011816902d611ec62b80f3014a444c62a93270bba0fd479f9156814b001462b80f311f2008c0b393191896177c10180a50f421edc92e829e814b4c648a98c4a800b002423d800501da092c00488f906da096c2a5853b08de19ac22493271b0e012c107813f032e45343ce848b191201440524005801223e40d488390a9614ec23782030bbe490c3d0876d0f3a065c076824b00460db412d8005014b008c0b389c9131621ec2249327014a0124005810b1971001600280510162112414c483988f60022335c0ed04960db412d854b0a7611bc4e44299891632220dfc6090cd506a6004824b11f20db412d854b02d214ec0b581bf053206a48898047036a08842388839089635040a78cb490732c4c41b8331196120de0b3810f146110a629d854709b506a6125802306da096c29d8cf900aa06a438e8d1508521824038854b0a7620dc41c866b08e120e6598866b0d46013408f8b12906f152c29d846f165d06a60f580ed049617a421481a90c1219ac3148d0107de1774413d1570ec745a403e44298c12112c2248d010cd604fa14cc1bf01da092c038836d04b60a6499289ae853310a400441bf801206fc14c8ca3085317b48ac4299842e328c0dfc1bf042e086c67e41bf80121824076824b085233f47d38cd1035249ec0a58d0683530db412d854b0a7611bc9a4813e801323e4009836d04b6152c2a083630a76151c413829904f200240f581a90406083c105876306d2151c6258c5d18a217b430791d7037d1d8e29d854b11f20db41b1829904f200240d482030ec611c413e825b01da23cc12589c88f5320e43ef9156837f173c0df869a8ec7012c34541a9801207ac1b68363053209e429d85410a96151c41388f900260da40d48763077a1ea410282011856306c30785eb23ae173c940869a8ec706a4601824b06da096c14c854b0a7611c460f844b262627220d4c8f9007a4c6429d854b007e11c41b6825b06c60a6413c80090352059c2a085470ec61ea462a8205040235ac6a0924b1f4e46746bd8cd91ace141c2708a33165a02a44e5476386da0d8c14c88f9007a4c6429d854b007e11c401d800904f2008c12d87631896112c4e480f121d204fa3b1c1eb0a76151c10282010ec6112c9938c5d18a210bc30791af233a135a3b1c5dd0c6a4ce432641a998662c3401d82050402331c6da8d531f4e33ac8ce81471b4900261b6829904c223e4011825b001206a43b187a90492177c8a987a1106e4c54619803f1ae54c563d485df04920db41b186350c9a4c4c01f90e9264d4c4e1b6836326291d8e1b6825b04c206a41b1827d0ec64c4c98acc0301e243a461153138a76152c1de8471007a4c64625844b165d2c36619803d1a251d8e2ee80230492454c3d087a5106e1f7c3b1933b18c91d8e2ee83bd0c6a23cc32641a980461d8c0d48c03007e00f462a93191896177414d915311ff440c3da41a984960a6c3da8835220648840d487a98f52012c01f8c128f53307c01e8d008ec7152c29d8c651866092c01f84711ae6112c4e4400986da0d8c14c827904c223e4011800926321ea42ef91530f421edc14d836d06c61d8a004c36d06c60a6413c827d11f2096c2a581690a7605ac88984710012) (q (ReplayFast.packedGroup 6 0x1eb43d787b7236e0a6c03e824707ea342c8898d6a809b02bc23d87db18ba36d4615804d21ca34b40fb8055027a1eb48d38ca2a1cb36d40b4816b033a008402480471ad6342c1018ebb0f3a1dbc651cca31f8b11f46484ca381da0144651404d815e1f6c6158c5d01da11ec6da836d02d20d8c0b5847d04fa3244134804d2226095c6858f37848e26fa026c0af0fb630ac1b6847b06c611f413e8f3718ba32446da8cbf02d205ac8728fc51a5a0674010804d042643ee0a78d4a9f8b024402880ed1f89439605787db18560db423d836308fa09f479b8c5d192202446da805101da270c6968fc58c0a430279bc1eb03ee270c6964ef1804a080c7784da582d2059c023929699d7082c6a54c8d963a338a3edc60d06da1f6c12b80050bce066c0b4816b082a00840d8862c960f00940158c548fb71f6c0b38a3189420632477c9dd13ee23ae14289cc90f7439433147db882a00142f392950cc91db602384da8d6320840e7468b8052009462544cd84063aea14cc48b192109d602386b0815f02bc23d8005015e18e413a83ef06da05a41b4854702d60a7c2f8911304ae0a646018c131846091c0178205229a0ff407887a1184e1db4309848b2282301c27a8a3110f2110c2e786690d521a6a14cc36d02d605a413a829f2226095c05783ef0806083c2008fb71b06315c8dc813f032e091c8a6848b22821e7464484f710f6266c04880511f8a3372057c27502d205ac057829922260a7e14f83fb0802358a14fcc2307e6307a14cc0af04ea059c14c8c031826308c1238205229a0ff407887a1184e1edc14f83a9031e16a461f429982d205ac201820f07f610047db8d631b06315c6c7813f048e45343d087b70536099c692819d243e008466e8049021b050c65c40af84ea0fbc002836d0532095c266840307f602bc62c8c5508be3fbc90c40af841e0da40578d131b4a35cc123845f1fde331c2628dcf05ba4d1c15e8ab2815f11f4107868b015e341c0868c8c8d1734040868c84815f11f410783691392117c02484c505ba02bc6548c75021b091c8a688ff268902be1b6836308fa09f40768167015e091c63d8269131a02b40878b3e815f03b4012820f0d161dac8818ca718f602440288269015e23ac4778b07021a1d32345c0ed0f6a050c9a2829b18ee487c99744cd8532300c6198c13048e08148a687a10f6e4d1423e8c06853309d41b683630532300c619847d180e09f4071826913b90a660b5816922260db41b1820f07f631546b980ed0bfa11f413e8c850122014413490c113623484109933e84eb1f6c14c82750d16133479b816b02d2444c0cd8021008e03b4107836d06c611f487490fb0ebe46dc3ea882d2502104c98a8c97104a34d430d8fb319d54c568ff8b5d04d23212675ccc7028633aa940cda523fe359a8e5c05100a632347d98c76a1f7009407f807d191a014c5198c768fb711ec34544cd8d160a6410782751e6e1f6c2668d069e6f316410787db88f63cda345c299041e09d47db868b21f63162345c54b0a7605ac0b4868b222611b400285f303360a647db820f00421f6c31c8665036226ea3edc54b0a7605ac0b4868b222611b414c8fb704ea18743ed91cb1ace10cc93bc44717ad472e14c8fb7262a1a2a3edc16b02d2444c6c192811ac51a2e14c82750d1649dc266468b8532083c13a861d02d205ac683813f2396344c2fe87db1a0210344a88aef00421a2c11551cb827e09d468382991f6e083c8e5876121a22a1c680840d13fd133610784cd105e01446d2848b19194c560b4816b0336444c010804725024b6665a8a3302863362940c20f25b220ac8689281150e050c5198cdca5b347fc4f68d8ea50305a40b5819b222600840238cb9150e32d28e5c02501fe01f40298a33239549de10784cd105e01440298a3319d6472e2458c76a1f749dc62585d90052472c3b091b721a220b4940862318aa17f42ff840d18ca43ec27a9140a503312c01485d923dd472e03e8053239549de0b4816b033600840239219988a050c8e5ca3318913ede07980ed18ad3cde23e841306da0d8c1b4827d1e6e26dc4eb932f0c3643bc42c8fb309ea0c44109833d04ae27d414289c69e6f039c0768c42853309d46138b0d0532307c6018fb71845355e22380f1140d329e102914c8533300c002836d02d205ac88982571826091c102882f186618e414c43cf89ea472a14cc5f102d205ac3328b2b11fa0f3c0104275800a0db40b4816b053209d46018c1f0be2444c12b8c13040a20bc61986390dde30dc61f87150cc531a6024866684eb083c284800502d205ac37a86ef0dd23cdc88990fb194e31a46ab8d15099a20bc02a80511b9e34dc64d82fd04e943ee1078c6d1a32133441780511ba6122c64f4ca789a243ec6538d5ea1f71344348816b02d2444c2f883690e2a1adc16b8ca782d2052c0a88ca705fe04da79bc53b0a8e35046bb8d7f1e6e35ea14cc509000a0ef437a86ef0dd243ec1078298a1f714ec2a38c1b186e30fc61d8f378bde1a4438a92d909a90a6690c90fb21a220ac8ff87dd0fee0a640798f36a43300ac93b4299a432315c6c780ff0531486623d847d18ca03fc64b518d8c7245ba447c16902ce14ec2a3888f024132c60dd8256962705a40b5918c939317c420f88f988be0f62479c16902d6486242bc5c30cd120e62f3842b0c51) (ReplayFast.packedGroup 6 0x674668854b02d2059c2a0816b004202044c8848d01be098467e807507e62d2a4fccc571ac6363c6c38d45027e20bc1fb8d8324b61bac6ca4503921a152c29d802f01460674668846d06da05a40b3816b140a27e462b8d8713860084130803d04ae04fc1028ca7144e2ae43d080a90a0527e601780a3033a05a40b59317005e028c4868a050a9614ec0ce8cd108da0db412b8a0b0076270c13089f901e201d467ecd6b1a0233c48a688ff194d27e662e8c5507e627e2678cd6b040a3402505c16902d60082502ca050eca0674668829914160fcc62e8b4b848e342a505c19d19a20a640b4816b0042008c01d89f901e2091c2238d0b1e7e453a4fccc4b18ba31946228205137317f48b3490d805e028c10e8fb88ecb315c123813e85332d2c62a40a3903a0db45058257053200bc00289f901464cbc3b28773048e229465387a50fbe24345439332921b03c443c8cd0914b32441328d2c8ee733e41328c7a8ecb1d9491640a3853227e4078836306da09dc505825702ce26e447688a5048e02b40518cf918f6243402c915501ae1dcc3d791f719f24c8c8a48d0a93730a644fc80f106c60db413b8a0b04ae00bc002854b0a76334423689b919e226fc1238d0107e6342a678c54b0a82328a668c16902d600fc01049b9853227e4078836d1416095c01780050a9605a40b385410a7605ac236802113724c8c651d22d091927e61b68a0b04ae0a6401780050a9605a42a0853b02d6313c6218c4b03da12346518021007e11b462a89f9245a3af462e4ca385320d8c1b68277189e310c075826510f927e62a5853b08da315491683f318b926e64c4899193f2264405689c6931302044c489b9015a26ba5a5c2471a01282e0178a0582d205ac0cd93168533315c40e8c8901c60a6240ec36d06c605ac06f87b3891609e2266c16902d6237401042999a4a315c017836d02d20d8c0b582771912099443e8021007a095c79b813e815f179c7e1404d8bce471a017c0af005e0a64615804d02d605a40ce8021009232fc0a18ce3243e05446ce404d815e013414c8d87185631740b58169005e067401080231ad613346858047197e1ecc0a18ce28f6705ac0b4819d0042008c62e8d87099a342c0238cbf230e43ea266c3f51946133214cc02f009a00141b685e7053218e47cd821704ae19943b2d1f722a90a6600285e7005e01342a585410a76151c14c846d0f66086c3b289c324d2475c283911b103a3edc5028d8302963372502c3ef140a359c6bd8a0b19b128162a085470a0e0d8c3998b4b18b236ac2238a0496970d8c2a087331696052c6784b4b87de28142238c49141713848ed4a05940a1afc505481d8a82151c283854b0a7611b46018c23183e303c9898c271876111c2708a048f6700142f3802f0c36496402687b308320d8c40e83b50a7615042d68b0b82ce063a40ecb0b0f66106440e8b0b0f6610640268b4b1a8a05546c14b4b809a2c2c3d984190a9614ec14c846d005e186c5a580050bce0db42238cd1240a2bd410b82571a0e091c5974cd1888e00142f3836d0c56085c12b8b2f0b7a091c38a8cfd0de63452585c54b009a14ec14c846d1806308c6ab8c1e8f67152c026853b053211b43d98c03184649dc60f47b3805e3ec4026829906da095c3d98fab103a2c2c7788b4b9a8205546b34b0b99fa0554683481da63a31423d9cfb7138e1ecc3edcc49029231423d9c2470f651ed62bd929e8f6733f40a48cd08533001414c802e8c5b0d8c1b491291f560c4214cc40f0bce186c314402f809a0db40b4836302d60a6440e8c031846305c07890e5161618b413c8c3304ce18143ed9113182600bc123829b0f6a1ecc881883b1e1e454a3edcc171846300c2a583630a760da42368c1f07e2111c61391291f5630ec18b8c0f05d22d2a316cb0b07de013414c860d0c5a1f6c8aa4b0b809a0a64306854b02d214ec2a3816b161644ac0cd9113004211b4023862d08321352895c00505322c2c31c804d0bce152c1b6853b04ae47dc23686649617207460b804d18060a641b6816906c605ac13c8c3304ce44ac889840f04ae304c1238b0aa257308c601854b0a7611b460f844716c1439640e8c17053200142f381690a76151c0b581eb03ea4c9460d9113252649a426a481d800a0a642f3881d03d607dc10593251a3a4a4c9348cad1a530544694481d809a3edc14c80050bce152c1b681690a7605ac40e8c4f00aa44ac3ed846d160e01f43af87d5027a4394632512b903a013462b829907ea0ffc62a8c59098e3eac98d481d903a0a64306912b000945369468d00a2570fbc8f2462d800a179c1b6816902d618e4332862d04ae06c4995481d809a3edc14c80050bce152c1b681690a7605ac3ed846d103a439631c866504ae066c01081b11f352076012816902d620740cd8021008e439402a807d0ec21d7c86887d5027a363c6b9912b198d439640e816b02d2066c0108047195a050c0a88cd31f5634a240ec025103a34946908cf91d76328e8639284903b009402a807d0ec21d7c88187d5027a344c75d8d728fb70a643068005081e479214cc04d015e0db40b4816b18ba30ac6c38d2d01da07dc14c8d6b2226095c685822b048e26ba14cc7db1b6a01540fb80ed004a111c1fa807d0ec21d7c86887d522ae16bc40e82988fb701540fb80ed004a05a40b58267027a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3ce4c65881e00346364abd881e01b467385ed0292353c11092688fb3018c207c0050fb236c406a8d8b157a35bc2eb847b1b82103c0118039008630bc68783fb041231948ab84431395319606a8d8b157a35bc868882b23fd103e3ec8db101aa362c23d8dc10bfa2af46b785d702d2059c0b580c11896008423e82431a62066c64a8d0f00b209b401b81f3081d31464109152957b0114230917493970db40b3816b0186031c02182588fb300143ec8c2f18a231923ecc0050fb2272c69881f701aa362c1b6816906c60da40b5847d08f6183464a8dc1050209b446f8021008601048d78d0f1986371416e82bd1579272e3ec80d51b160db41b1860f21d207923ecc00519a2330c3ec8d3104363e9a3ecc00519a2330c6788d0f03d603546c5805513961f643ea813d24f5272e06a8d8b24fe35bc2f28f2f139533c61108fa699a30db40b48167008231b412c81af024131b60b3816b0181319601c808698a30db40b3816b044600bc12c80390181312e0b4816b033a01bc010479f8bca00dc3cf9152881f1ac48a940d5881e0354630848f06da312612c8c458a96059c29d816b018e0304022846a881f0354630848f0a9605a429d816b0086103c62245b78296330c2638da0881f013c2db8c511a62018c034806d185e325467380e9081e35bc015826503ee3af403e8db10ebe17b430687d503960b8c6a782210c55103e0368ce700d232540318c2f009e16dc6288d3106da0d8c207827704ca07dc561840d02963682207cc9501d2339c2db8c511a620354630804303d6103c6d881491a9e099441287ad0f5e1edc8db829b00fa090c01390fd059e330a207cce7192a34c41b6836306d2103c11082771a9e0c3413282e3169116de6248c2f07ea0ffc2db8d6f1b42339c2638c4a9893018c6244c5580864cb2628c06f1891312e0a18cc298930354630816b0086123c29d854b02d23116889846b22e9035606a8c95014201a400240d581aa30bc05080630009035605080d5180701bc017476f89a2330a06acd3103ee028406a848f0a9614ec237840107ea36c46b785eb1e7a003400240d5812203940288d3101aa339c01280ff025f1d7c132800a81ab34c4012805101aa16dc07f87610ebe43443b787d503a20b84097476f8b5e18043038db11b923eb420791e11add16de20083ff1b623eac6d0412f82d201b409b40d583ee34c2005c1990ede1f540e781cb01aa16dc097800a969709944ec4ad58af6061255cd22322ad289e2e981ff0c45282e6c7813d1a4928162ad83870e2127e684283aa93db0fec2018d66938701bc4e149b382ce062a4c8c1f7041e34b24c5c54b0a8212324c4c57b2582218c8a3490d994e23fe47f829a8533099c927813c821700bc14c810a8ecb090c91381c48533300c03a802f009e02440378c1705323a346154299805e01bc0368363019a0db413b8c1704ca1d944c88c0f180600344c482990bce24344c582569323303c60b836306d2306c18681f505c62afa4c5d2692526309c0a38c0a921b440448649898eca00bc0378c1704ca0d8c066836d04ee300c006825b185e4404125890da64a2ac23b2c02f00de305c1328363019a0db413b8c0300ea1d9412d8c2f049626fa3b2c02f07be1d9447cc5e724911d960f5802f00de305c601809100ea013c615860121810a6612182988d17059c0c64299848e4b74609407580ea0a6407180e718050a6603a802f0532300c6218fb700ca31240b3814b10363162281c16902ce009c345929718890a6603a802f01da042e0348c0680eb018c017c075005e0a642168005099a042c040816706c614ec2a3818b031a16ac1da888f09a910a601b85e508523aea14cc075000a00bc28184cd053119ae02c90c08a07021401744cd8be200fc21188f8853300ec29d854715a9042e01780750a76151c586921b09a9028e1d9818a80eb00bc00280a30a0601d40858d87043a3e6a085c02f014606740b4816b262e01d40518503021600bc0ce8cd1000a18e42a5853b08da0db42a382570eca04fc10284cd007619942f784da821700bc051819d19a201d462b854b0a7611b41b6816902d6086410a82570eca008409f8d4502ce0da401d8cb905ae19ac15b8a2f0152270203ac54b0a7600bc051819d19a211b41b6816902ce0da40b5890d01e2042c10e8219042a095c010803b01020b5c4c8807507e60a6465a898b021e270203acd6b1a16091c03a4429a18e455a085c10b000a028c2a5853b005e0674668846d0a063e6c48680f106da05a40b58021007a095c21489ed007a059c14c8cf113122ada214c3f3053233c455d410b800a028c2a5853b005e0674668846d0a063e6c486836d02d205ac6b584470062008401e803b04ae342c65f82470bca042c2148b2707e23672486c503000a24344d98f9b18b926ce0518503121a03bc017819d02d205ac98b819d19a231541f98c4301d605a40b58021189608140ce8cd118aa00ec62289b323ae31b42ff9166936700ec6228c4b06d2314416b82b71365243601780a3033a334462a8369043a086410a8c5d18a2312c1f98a0b0076020462282d7056e2e2a281c02f01460674668890d0a0607ac10c821513f228146258c5d18ca315401b85d907e6456c8ff4a05805e028c0ce8cd1121a140c0f58219042a27e41b682570a9614ec23680f1042a) (ReplayFast.packedGroup 6 0x1cc648807d1a161d843af825521a21f540648f4108864952281c101001605a40b585031a16066c02180208a07002c1e781011a5a028c02a81a31ad600ac281807d0ec243447d143cf8202002c6258041197e140c0a783cf1a96014c646450381e6039c7e28d86879f040400581a31ad6312c0218d0b0bca00ac051907480e7068c6b585e50056028c002816702d60f2403e879f0ec2090c868807301910f2607980d51b0d068e002804508d245d2080c00b00e200140b3816b03460f24011802b0052009c62587650ede0324412825502010f260d1800b07920f3c4c88c4b008a11ec6b143cf80160f2405183cf1896011402080430ecd0f3e00581a307920f3c051800502d205ac2819113104a04fc6c78d250bb21f62281cd21103a015464280e70a0601f2412c5f12531140e9978502879f00143b2800d22e90f260d1800b014600141e783c9001a013c03480d5104a34921e4c3cf03460f244c8c47b1a4a0154051847b0916209664480e722da20921e4c3cf0bae0ef40d180a30791229606a80048793207499783c900a23a14281c75f236e1f544168eaf0a050f2663e83c90fb3015442843cf8346002c6258041079e039c3ec8cb908fa31d23ecc7d90146039c4dc83c88fb3122c23d848781ce32221e7c00b189601042eb81a30146456c1e78cb923fe11ec66343cf8146175c0d18eab0bae456c30d807d00a205441e7848b23fe0f221e7c051239632221e4c54b0a8214ec2a392fd1931068e00580a30fb2068c00680450082010c24380f30792122c3b385d722b647fc8a18d13198e17fc0a78dd31aa60bf48bf8261079e1f743f087b70ea60a740d583a921fd0f3e8ff91c90fae373c1e792808ecf340465a85d91ae617f4311882b2206429c0a18cba8793011407980430082028c00283c91a0232d464285d900a201f43b091b7220620b40d58623057a17fc2fe8d771af622946b943c981e6028c1e487e121a21d9c415807d2286014402985ff18ee327c18591a2914b18e434885ef22dd121e079800b0346010400687d90146121c03e805500a632b46698a331a51121e00581a30086011400987d9014646dc41688a5090e46dc416876121a2028c0028d210a0618e430991c9228634dc2ff85ef1a761a442e74487814646dc4168486914b340467c88778bae107e300862283471f6400580a3000a05a40b58c4b114a110c23480f3034621dc03e87610ebe43443ea914f1a0234840cd8825004201a420f487782d205ac02780550042066c67c41a380161f6445280f3189601c405181a30456264443b807c93230014234844301461d848db90d1105a453c2438d2090ef05a40b5804f10ee0082452d17500151f660058071000a059c0b58023005600a40138c4b0ede11a490a80c9081a09546838ca909a21bbc68a476f9a0232d42f9817b04aa0714167822e8ed7090c064476588c611a46b1441f82ce05ac6428c7b08d2095406440b1883e02c43a7441f8a820d8c1b485470d361c5439740ff8bae455a058c63920d1002e03a802f00e2028c037800b045626ea005c02f00d201bc036804f001a01d40388005083e08bc005847b021a028c05880ff192e324463e913d190903fe07f875f236e1f544168503104a4a1c6da45039a5a34d48ff8d20821b102c3ec40b1800a0fbc3ec80b107f633646d281431969002e038802f00de107c117806d00ea002c03880b108020a7c2018cdd1b06131c08640b199c636943b7400b80d201b4037804f014602c462e8ce3192234b4452800a8163028c006804f00de01b4034812f0a961504058848c825f322466e8c571a4a03fc0128091025d02c600c80050c7217cc30985cf00d201b4037804f014602c463e8c7718861804012807d0ebe46dc3ea882d2376188c64f85d50d22326a058c06f009e003405180ff0ec21d7c868876b0faa4524627802501222a1c69080050be600340b387650162110c1ef910681ff01f407f85028fb3117c883441f805e01a403780750146107c45287d907be26da3ecd32f080211ec69282651911107e1b1802f00d20db4037827700ea26c2051c00503d6107c05189910fb205ec60147d9841e080c68540a3883e028c0f5810b185605ec1028c128edf050c65f45b7841e33aa20fc60d241505ee021817a881f103c6158c1703fa306a207c40f1a9607fc68e440f842207ec696417b8be609540e040d588c645d2051c0a3014b00e4006802e8147018c926408d82ce028a002c40f01aa362c0028417185d001620f8d6f011a343c2f28037081e0fbc06a8d8b082610546d08db104120294661814b19ce01b40bd8004814b03546c5840f08260292046c08d001a010c002408d883e103c06a8d8b0a76151c2db8c2f085a134c20780d51b1616dc617842d1b4202346a7876f02a6330a3b7c16902ce0b5409045b78336103c06a8d8b02d205ac20980211b4201b40a58ce6883f03546c5840f084236c420f8da10b6e1bbc6e245b78ede03546c5840f084630bc20f80a4881f103c4eb840f00c630bc3ec8d6f028616da4ebc06d19cd002e01280ff0122002c3af47d9881e01bc69887d9185e2af4207836d06c601a464a827704ca039c4eb4abd8fb230bc1fd802b07f236c46d08abd1a1e1794207800d189634c468781f100da339c0348c95009e0db412c80e704ca319463080912486)) (q (ReplayFast.packedGroup 6 0x7962f981e481fb0b3407e4b0d80963eea583c56f0e3121660378858957b012c87e4a87874242348ee872e94670e6c841878f0af6262c0c186b90246141a505c559261d27ee2aa837f0a32163c866930a93db441c90a825693af16ac25349b982f617cc0e18991823605f24c5c39b0e45242e1c3855b0f12421c0b992a51f5d22960ea918e911f15dc8d8488b8b020e943974847886e128424642f18ab20bc2412c5730b1d207690e846c8fb70aa42a047d98e8e436a3e3c5710aaa163a3b9cc5b18b215323b7c55f094216b23b1d13903051d862bc812b03051d7e2c791250e4518b61d18ef88a8f0d9c0d782588a8309e413e80932545140e93082d8890f156c0ba4465886e12842374415825205fa1e7c1750f22218438843c98a3a16b214fc29f09190bce32f90d885e302a40ba429f80d2460a14dc1af046107960218255038906a622d84650a99068e179835305e105061a8834f0f8d03f607e910482170154757410180c2087442340d59d4e160c20e91c10aca12ac92b40c98aca10dc7c840b180be3bb2052c4f50db5028e15e81aa80e70f342194023a2ca073a005c00506da05a41b1816b0016008c039810b184e050460380d51846032490b8c1f07e2029460b827704ca02c4051890b11160082051c141014a032406a800502d205ac05880a30336068a051c00b004601cc064810b000a485c0a080a5180e305c13280d5016206a405183df06c60db413b8101111e089a0d1c3df004102c62a5854101621232064c023001601cc61380d5184630ac1fe8141180e03ac08580a3000a059c0b581a31896305c1328ebd2292307c3d684690f6e0324121829a8347042c29d8547082903560a0836d06c643c4011800b00e6068c06a810b24fe14ec2a383cf189503560d1800b00e6008c613810b0146001461580d5186617f462588250082307c60583f722cd035600580731856068c06a810b000a118c0118c270a820d8c31c86150d12079487786ef186e17bc8fc866104aa1c5411882fd0e5d068e00580730282301c0118c27000a305c02c8c170216209423d8c1f18660a7c0d18c2a853f175c1fb885081ab01cc005810b000a003406a414180d22074052c0730016008c085853b0a8e10546254073814a05a40b58063263e018c40e80a302820fbc00280a500c600bc06a899122ea110c234816b02ce0304121807302d2225401040738a0601cc2434141814a49ba039c5e50ec1008e011806308361d8a011c00b014600140b3810b00e60fbc2098419081a308c6158c1f0bae050462580230082010c6058c130ebe30dc2f7829f105647fc3118c330bfe18e48b7869118750a7e8689103229e04bc2218243018d05062068c1f083230ac2eb83ef182e180475e9143180e20a43ea848b00d2305c30083ef02d230cc428826700b607341ed8c0f05c20502057c3111f1501ce039800b0216001490a88f918562c3414f40738016042c00283690ede30ac2f38fab181e02bc0349129103a30ec6258073114a010460d862d1826302c16b83c8815f2c342a58541015e12323b7c00b000a042c90a8c1f014618743b785d7001a1dcc41591ff0c4630cc2ff914109ea30ea3b7c00b0216028c0028c4b0edd1dce86885d7004647ba3b7c99104562bba3b1d12d005d1d8601b87d88ebf472415e8f388a07358c0758c84890f04fc0758c7a825f00dc2f29152820305a40b588df00410146034881c801701441f7800511f2002a028c0050016179c028860d020101462818c4b131620742818c4b025e01540288c7c825f0d8c2818c4b06da09dc243816b02d2262c010819b162604bc0058005242e028c3ed8761190a348468082650052242c03e83db0ebe35fc3ea8e1b1e82181c6bd47618336002c00292170a06312c051802b00fa1d843af90d10faa1d8c3b784432512455c3b98e888edf028c2818c4b0016001490b819b0ec600ac03e875f0faa18342f3816702d6032412186290f3e0f6c3b981cf0396181c17086dd1a311d8e0b3816b19f21d8c3b7879e9317002c002888b8c1a179c1ef86288fb7121c44587db1ac6282c015916c9117059c0b58d131ae600a43cf807d04861d8406490d125151f6e0b3816b0fb6090c06484430ec604f44fd87ac8ec733e469080290ec64a223edc29919f21e7c690412f800a002c2a58541005e26e4034812f22e2328a097c0a30a0600bc03a812f1372013c002800b0bce0db41b18c4b00da01a479e8277160e01f43b0898b0fb60da41b1830d13ae34846698c7d076e111c048888b134e372c4f549d793da052466c89d718ed262e00282211f36262a4f6cd411902275e2238b4a825f013c625806d00d2337409781491a8926e68aa91f7001526460b3816b04aa0302452c21702f5121e07984868fb3455c86391528edf110c3b540b18c1a0034017836d06c602c43b3c48b04ed02c600985e70a7618e42e786890162198405e86628a07001400591f30a051d962f2923a8a07151c29d800d005e105602283cf808213521e4c2b705ce2dd20d1c60d0bce040620a862880e7086c934400b80e20014005807307de485408083fb053e27b4452800d00824b62080c073001600141f792151ad60fd46c380d507f236740068041197e050c5198ce280e704041e78d2d00aa002c0d18d6b0056028c002816702d6140c00680690792) (q (ReplayFast.packedGroup 6 0x45fc5dd8b6917fe0ca4360901304d23b62281c72d05960cfc0d786b30a05103e11482270c4a0212169c1af067e0d7c1b08bac85970b2c1d98d18858b1c0c2b78b071efe0b4c16391bd02f90946162825085971cb43818dd3073e0ed439b868b212e29946e9839f0e5a0ed439b8d950e06103c15581a11a4a08dc0c6856f1df2372c16582590cb64632165c2ab037a0b2c8c6871c9df306ec6214dcb878e45f26cacaa910c62ffa479c1bb1b49103e692823706e6002c03a86431396096405e819b037a23cc2078dcb0b6d103e85d9159081d23ce6ca806111e6079a6cac16b046e09dc02e80209aaf1cdc0654d1981961cb2671c6150d1132c62c387310e5e19ec3684c7b8d72048c6ab4171815205c2396c72d1a320e7c0c94c57870e0bc260dc20b041e07dc7e74aff98f61e5a3ecc38721251cb639687d9179d1cb668c8aff18360cfc19c818d02ce365467186190c2a078c307872d14ca08dc19f8cb102ce01dc62b4ce3867e0ce40f382371986018486d867f14ca338c0de82591f3601dc73282051c4536561d98c1a98af31047329095040a0b147114c1b95fe067468c8237183606bc84f81d718ae063260dcd19076a06340b38d951a322bfc1da82371de21cf22dbc5b71856083460d4ef18d0e208c30c8cc29b1705dc12b4ce399c645ba57fcef1067e0ce477c8d19046e09dc06e818d02ce08dc85d8cb10d0e362c532ca6515fd3be61d98ef19a320ed485d86870e79218e1cd88629b1701dc6c58c4121353af671781f91cc92b8e153830c94cb29944c48ae29d7701e428d815c9a331f6468c8bce9b6302846d84eaf99ee050c6674d199a320cfc6e94eab85162da26c5ce2f03da388a1e7c3870ab60f3a69bc1471c151c4e430871284a309441b94d199a32362c0d78d371f15372e3078dca9d1b30741068c2c9b97372c3154d8b938634666e981af044e08a40c681af1a32362c0d083670552151c84f85e7017e02cc33085c3004201fc3144e898c161cca742c0992306096a6e9cb6905162bf26e7c6c10f69362e0d7803b0072362a6e5c1bd0bd20b626e4c60b0db1371600780de9aa715e41cd888f0262354a6e0c399256136d63de87869b631d642434daba0123dac0a48e5e98af02e462b4da58072095a658ccb101053686032809890c708dc13b90bb019a19b44318ad49b2b425c6c7c7050e7932c68ec8cb09a6f0a9c16b811d0319338e3838ce298af05dc0598ce705ad2eb616b8fa1213d2d3e00a80c2958f1cf41da486390c64b823ecc3a917fa2b1c11b837b032a1f641c78b4f06320eac3e687cf0f1e421c63e81af0676096462b864317592d3e3ec838f06f6065463e8b4f023a34da61bc56d186d315e66c80bf059e095a5d6c7110a4e155c39186c11759310e05c825696d704a41774ac7958e0a345b54ac78fb20e3c1bd8ac7169f21843ad8c56958f1f641c78ac706f606546bd833507561f343c7828d169e41dc293811d1885362e84f8d7f86ce0b5a6bdc33b035e35de1538d1898871c4438786430d3a310a642c569190935ce2bd914686470e2c191465186f61c3a327c6d30e6516c632885b10c9d1a0e34191308c8308fc3204d6f9046330c30c82789ad706d416b4d678d72208a6b1c71505bd31b61bc82f08d63016c358486d98da21b23edc35f06ce1f6a6abc98b1aa7218c0c14d4f93163dbc0c14d4b8342339a6a2d2e121e62b526a0c49317c134ee1af82d6995315ec6544d37835e34da66cc0bf19b134de16b82df0a8e1a7469ac6430e1934c602e82269a5b156c3884d29872e06121e3c0dd078d34960b482a9212934762ad83871a3a05ca690c11925fd3196069839718c9347685a8fae9a33047416b4d15879a4c22689c11302320082687c36704f132462b28c909a170e3419a89f90ec11f663ec8cfc9a0f18e412c4d0186ce0b2412b4cfd851a2da267cc12d02b533c61d285870e5d1f663ec8bfe99d70d9c16c497192e2173a320c43d0c81339e154802099c7425485682ab0b9d30ee2b283cd1876134a66ec691104533662b6817c99a705ec16e4cd18d3a0b7263dc77f02b91b463688c7a998f15942354cc384f232ec13e4c4582ce0a9c661453b8a76152c622846e99870e9c38286d10d9632fe8568f0106e532ee03381e699730aa408992b4996b0e9c8714cad85560dca654c0d30309328e2df85bb0db9327e2b4817c99370dcc856823b0b9d2b1e14a828d158d326634a85ce992f161c3954c9597da02fc52b4c91879a11aa646c293166d322612c82c506e5321608e817c99031a0c2e74c7d852a2bf263dc6cb0b9d31de11d843898eb0e2c8514c6d8eb60eaa632c579030931861c6818498bb127c8a54c5b817e096a62cc0d308290c8e19183aa98af0cd41d54c4f826215e40c14c43835e151c16e4c3b8a8611aa61bc11d017e05f2619c55b25f130be2c1848c983f08dc12c44738ada11ca513c6ff226526e62b489b8903b180451342bf86fa0afa2f1c4371039028e2f180a291d70a344754c178af24c42212c5eb0849304e1bf929a905f08144174c0f80823e72603c0650271300e02a919a8e0300dc88a416580b23d0207cc16501f118de380863694170e0c505498b8af6262a447c395111d211e2bf88468edf15fc3b74487870e121a232c55f08c92dd602f918a969707e48a44b13a00e1b8c37586e92009) (ReplayFast.packedGroup 6 0xe7c5548d4510aa202438685570c863254855524d82fa12fc12b4ca9873232a2834cc8d20d1069657e81a5166d49268418760a487160c519523b82ce0322916c5691f21457630b915ca44f1e5c911c7c116d5487e28d815ea43b35cc3cb87c10d822daa90dc23506fa1d225b5c2a3063a2daa90cc42d246d0d76151835c9e7f0e6c79f4119823230ba90bc31d0581482e05c817c991b32340c94c7b874607541cd857b114a31ec1874c8da2aa323266ecbfd19ba2cda8eec1b123b933f667e8bcea40b17cc33051e1874a161c8f0867b0e6547e618e82eea3e715942a6845d09b5479e321825e99f3145467c46938d261ada862d0c5182547862c385cf0da21a0439951dd817a095a34cc69909660aca18dc31b220944561cf91149a630e6c69851db855e0c3a681c1d50746218a299c5331a05472e0ea83a32175471e20b80849bdb46f407880f31bd9470677580e71ca946f674f80ed1ca946e638382b106e546c600d80110185466e00d80c29a8b420c3c78d448e4319b4390518f86ea45c28bfc19b033a08a28bdc4ab24c544ae096912aa2e30e3c8b6c32d075545963e6878f2561456e095815aa26708a4899822ea2b31a4436c464f874a193a8aac39d0d4b0cf41da46a18d421a942dc514f8c1a173a8a6c5670e3109c60ea862d04f60d9c138513d8746075419e913d0f3221ac4c592e10d7219b4976513d867a0e6c2bd8ad5030603340918d0fa27a18b2394c18102464bc445287291a1d45261c987bd21060bac0bf81c7019a09da89ec36711492cce599878aa27312bc25682b2a26700f413f512b872a1b1c8bd888e90f717bc43d512983be09da892c30104ed32d63438cb4a22b08dc85988670f2a3512889c5ed04bd1d662ad8759214944462ad8c12a20312ac880510587160eaa859c3870ab61e2484390b2a1e70e7c8794d4587363512880c6b90a0d43fe01d8120a1e708dc8794c4f8726313a87ec5bb0d6d43ee42a8808a1e73bc434390baa167121c8598710a187012c86150f1826215e417792b9030543be2f486b6a1cb0e7c1da475990be1d6460950d98022005c04150a78ab642f2389c55b070e1c4c243507584b6096479cc04323a1372e10282031c6d3206021804105ad2c7e79c87cc8227044c0c9467d8cfa320208cc3db094d044e58f90e505520d9c0c681130ade41d46e5839f0e061a2c85690d902fa046485350d98226063487282a905560d9c86c90751b960e7c381868b215a05dc83b854105be06dc84950e582263e8c0c650d98d66044a860c015001a03127b7c73721b53d4e2bd839b03053d4635985670e392b561cd8ad49a630eac8428d7299bb192c5f644e78a52139a165c23d016a10ea089c113059532e633680cd04f532365dd8bff13122aa2622c77f0f2d044e0898b1f867e41d24b8c51f095625be1e690e08227044c165cbcf05963232339c5ef0cc5192630c86dc84e31ca41384113831a044c15391850226372c1cf818d076a1cf441186b5188913fe0cf819d04f1044e5fe8dcb073e0ed439e86870226372c1cf818d02ce0ed439e8705215a32148c290770fb5044e6e5839f076a1cf43438dcb073e06340b383b50e7a1c14856811306ce0aac13c85690d6a208c778861921821b74152c43d1f21044e27f83851b960e7c0c68167076a1cf438290ad0e3e1bf413082cb21360dcc119823d14de35ac0898663190a1ab4062896f12e62aa44b881630bf6076413d80cd163e2eec1948393025205fc7a98f510f2a19cc32286490e920a9441e4b1f819204ea537cc85023a3dba27fcdcb073e0b2c5378b1f02520ca41c984ff05420d9c13e8279019a071c0bf92b905d513fe1658dcb073e06341da873d19ba41a40b38705215a0dcc27f823d022735ac7a085f7022634c401044ff831a0b2c8348d6b1b960e7c0b383b50e7a1c141b9823d213629bc85685cf0ad232140ec80c504f603340b38705215a0f1c27f8cb8a18f4b841cd857b253934c60eb8d3104f543060b38cad04f207642e750a7878e09dc96f92cea14317cc331509b8e12479a138c271061d424e33f86850b9d422e2e18662958f0e7c5634cad8e0e32b283bc04100860b7a83ac2cb20d32bf41488b36a0ab09f413b861503cd404e2b291109a4315b46905007a43647640be4fc58d86422a7ddc4ab09b6135c28f92149f73200c2714fb7896615326b5c1191ad53e9e1538fa38d6646127cec79716671dfc0ad44ff8e0a161c21b854d09521ccc35c84ff1666145489d4f9b891a10f49534f6f9e82214c16b4d4f8af60e6c841878f1a9d3d0616b85f705b50d763cc835c9b970b2c6e58b689e7f4ac443587990ec13cf638180c89e731e3c4c54f37866e01dc0af4f2f80ba020a787c04523293c0619b815c9db3185c36c4e898c321b626e5c287166d1c4e3c887129b2b151429c84d49a3318247444c7da1420eaa3b1c5790ec52eb682a815e969f460c006917694cb31f45e7472da3b200e45a741e3a5be1a1401081e30501140e02e806104ed0b2e165819285a709540be42cb8e5a0b2c19f81af05a60e7c11b83b5255a427c12c82ab0cb6197c38a82df237e103e13e918d04ed0b4e39682cb067e0b4c15386b325510b4e39682cb067e0b4c1da8737035e1c0c34590ad0a06196c32a865f0e2a4aa467582df0556427c02091bf061200542e7840f19c6)))) (q (q (ReplayFast.packedGroup 6 0x1c1c1b2836b03361ae418784e10b9e17dc3738db8969309942458c9289c334bc172836f06ca184c13c8db704ce2d241f0841b169a367c270815319ca02c466053699a5e3534384836f0a921c1c1b8853f06ca14e41b5819b0bf210448ae85cf1b760c3c30982e504f236dc1338b48a6b31c242a483710a7e14e40cd88770bf245749ac5363898a356243bd3631a3e21dc6a153638e12152438383710a7e14e40cd936322ba173c30993690dd635f29b4d1ff26cf1bac6ea53659b8647fc6b853638be617dc9b086010de234e29b0c84f26bf1bc46e3535d9a3e4d6e3758d3ca6b34d646aec6f50dd235729acd3591a92357426286e31ab14d6637893590dd636b29acc4c50dd6376255cc5d70baa35e224ec4450bba2ae424e5357843e022a9aac24922a5008e02c81f904ca008a9a9c59d09d94d462fa9088a69f28543258a069cd30b2473440238c02008a892c3672249207e1c78553103d3b161d18ec4a69b04a48a3831d1f39443e21b910ea3df00ac2ee91ee835b17940d64f3985a23ce29a5c05f24894d2601d9150a68f4d1c72f81531c154d1e0aa814f1e514d160a68e16a68703cc4ff51e3804a07dc8f1534182a23c6a910c05503ee01f23d4c44b00621ea4910533f80c2491299dc86d259506960d28b9ca673150c29b84d2a66f14f42d64491a66e27fc2488a06a66f125c24a8bd6a5b34b641da505b827e416c15c9002a6674ccc577533586c20ed2999c07913754cc628c8592a65f04a41c990a6a65b1cec38c530d8ac605f2844c55d0a3a42228ead30d0cc21c248ea51e98fb247a40c1481f86f620943af8815103e421c3ad86510dce0eaa3edc2ab21261f6a995c5890d160322992c555132910e632984388cb31964357871ca6470e6c958516d86ea45b2985c7371f310b4e2b882518a1a163a0b8c16704a214e416940a38ab205c2019c033014519fe1bf930a8c8319fc320531f86da002c321825a8a8300a409f44ff89fe15023e4c3950f914c7603280dea5c701b49714c7d86f231f28dcc16923714ade2b992b70b1d3bbe27b930e9d9738fc1f98e5694bb297476582671ddd4c6e1c2870e98fb31f40ba4a8b90222a2a98cc5730aea15c45535317898a0b6a4dfc0d3137d42d685a8358a62b0e343b0406b80d6462a694c0d31a5118be8f3862ea627039c07180eb1bc94c4629f85490919377e07980f11bbd4c3e03683eca5fb005400680c0a5f71e4c2c852f98c36173a73ac4d709aa1ad402283d89bcf379c6fd80ed1ce94bb661783ec936b0cd44da4a5f94be4bb40798dfa85a70b3c16952ed94be3b8a7f1cfe31cae07e47145287a50e136a6f3c0e301ce379a96ec5430a6e135a95bd2b710254b661af82d8818b006c00880c4a547066c95152cf8ade1c7295ccd891b261bc46a34cc386ce0a9c66152b59f1608ba154c4af05514a9e03c815ca54b0fec80c4e8d9d1a082c1078d4c9ebf39247af81431e454a8e0cf8258a53f190c005529d8492091c74e529b9c9203b474d529782923d7a94ac5e90bda0b62949c0f11bcd3f8e0fb820f1fc54a366f180f11c654a2e6f28e4d089638f2712c6ab0e391d7e2b9875e9837306c94581f9041a3892945cc1b1c5607d471b52899a960b6c16c819b1a253dee7bd8e2903da38727bdc20303ee3dea8f3c19b23cd4a1e88382de943702a450d4f43854e0e9418642a985523d0a42bc5bb10ad4a162ba92fb03010b5688382d4a5031ad416c4a4f8aa615542a88a4e9cff019c73f527f8aa61544504524f823e020a16ac4d505aa134a8f5c5eb09a5003e007800d01bd130626091eaa4371f3c8438650a3cf06741134e7f8b0e3e2c73f83a50e651b2e1d286cb23b51e4e3c98182a14f15d497d81829fcb02ac0538a1e9d8b1b443994dd38e0a0a9c76244fb89f6498a696c5ed24e5339e032806715c506562c481949797154c2a88aa0938b11d47c849af935e2712584c5530aa22f2a558c16714ef42b4673837294bf039c0758e4894bb09a41328fe49333266452f828d052a29724ccc99d13460a244cc4a5f94ee0a2c52f49bf872e48ba4d7cab1135e26fc14789b095630a4c146829515612b0628c86f8956b145c03c84970809271655a89d5138a0a0c4da4ab5956a2c241488ac0935f0a1414489ae956b0a1c1458ab484d70e5c0b1826a99fb159c8694c59872e1d82273c4e7101129962b391450e311efe1c38789210e121c69680a123cd1d3e5b582a324361efa352c51502563e743b043918d46429a135d0830f7a1f0c0bf826b05d50d762558a3285db2844131ca6504c6436c6e942638d4a06340b38a650e0a436c2c38cfd211a0e841da867b0d0242b43978319067e1ae43a78b6915522eec5ce835d04c60e4462c82a325720bb21aecb6915522ff45dd8b9d0722058c37e838106ba3162352ca65074a1a94927474f8ade1d3a913c393244d49ee194815ca4ef17dc35b526984de0c0a92cc33d067e0aca6e2c05d1b8a021292ac5f30389310e0d88c42a49f436c67e4e799bca3a6c0a88e78a29300e48bb4c9999321532878c58708f6423264ac39321e13236094914894cb2ffc0898b9d191a325453250698ad2264605c89909d5701ac87649b99372095a64acc950e06323457e9069022606340b38eab046e0e7c5548373076a218c17a8342992b2ff41c09069191a1d643518dd3046e) (q (ReplayFast.packedGroup 6 0x1c1476c41b7984a0ff461440a58162029406b81b70bab30e420fc6ef18521c1c38286e3187a0b3e30b84f50dad06de40d8830814b06dc3ea88290f56434406b8601106207ac3838703014a0b3c20f8c67084f17e4384854906e214fc29c819b0dbe17546d4915d0dd2376220fc2cf10362ae420f42cf859e206c55c93591af21bbc6b442cf8e0e1c0c633810d081617e41b785390a8a3cec26b825b0cd502960db87d510521ebc8db87ab01ae1804418831903d614e40cd85091036029402585f90e821b7c55e89c9084e0cec167817d169611ec300819906de0d94381870504f23ea4133863512322dbc51c8b6d16a24834360869f0e4d2d2e384854906e214fc29c8dc722ba1b8c001474180aa174c2ea8caf1b8e10048f1840d242a31aa36fc6df0802188a36fc7090a920dc429f85391b2645748b040a59062206c0db87d51052035c0f58ab9014a107e20f840107f63592052c831103606dc3d590d101ae2ae49ac87030e0a35e43718d811afa1694052833d0e8106de02a80d7106207ac36f840108060fec650881b1b2206dc02a9163169604f4645516380aa066c09e847b1f531c242a483710a7e14e46e8915d0dc637526c8cb4b027a322c55e847b1ae92af66648abc991736442458c8a9993012c1b79376995f174c2ea8dc7021a364a650c13d195d1b7e41887070e06319c650805503d6035c36f813d169635d42458c869943035c36f8ca11056434455c91f099432ae40f5841e90371c1c3818c668dbf015406b8601106207ac09e86df19423644079881b05a20b3c6e88cc90baa009c779c6231f52488240dc055027a17e4384854906e214fc29c819b103645746ea481b80aa04f438387030dc6206a633c2d124ed1b7e0f58055027a4dbc36f882d236e478c30985f92532319a36fc1eb0dbe035a40dd2771ba11b7e40e8055027a4dbc309810d1b8519ae1678abc89370ecc36f40d781ae20c411080b1185a34bc02a81eb03d23624079866b0936122c6db449b8e061c143028267027a458c3d683a90fee126c2c487411b7d19ae418822103d602c46168d2f01ae07a46c4870906de1c1c1b285390e06066c13b8c9326220994309936f0b9e35b42f985f7036e36cc7868db9088a2d8c3518b3e83d3015423d847d1b6e324c302813d01ce1ebc33591b703d1035e4188221016230b4697805503d64de46b683f507f236246cf847b1b6e099c09e87ad234e11f464980e701ae024462f881b1de6339240dc143198205dc40d5379a6f220c41108d2f016230b40f585390a8a4dd455e82d106760b3c8e984d6a6f320c41108d2f016230b40f58ce526ea2af4167814319814dde21389c904b54dd6121936f0bf201543098db726ea317c94c8d8901e60a629bad36f0c2636dc121805501da0a629b9c3ef1f5947be86891eea6db05546cf536b829e33029b4c19b0bda453e3848707229d4d8e2eb935987f647c2936c7090a920dc429f853922ba35f26e4c155029e32f2623c025004e311a693c6f1187133ce0a98c0c99d318341174cd58dc64d8c9b84caf9ad2369c650c61326dd327623d8c3498f31c2438387050336173c2fb8b49193a1b8427a8c78993b1bc46ec4c798e0e14fc38285450db2141a5a4c14919c920c6058822f0c1a066c058822f0bda1c2438385ce8f671c0c38285a90e79138638387051b910f0e1e18d6907e636121e1c3f707fa3592111cd610dd637720e7cf3b04b502c603180b107de44ba058c21f042a088c0f5836506d64dac3ea80b11a9a34bc0e78ce50786496c20d8dbb061e138477743c38162088c0f5936b0faa087c6a682151a5e073c67287070e0a0f0c649826500b205940e590170bf60b846508dba8787088c10a821f01624da40f5936b0faa353469787090a920dc429f85390336122c6db860504ce07341e182e522ba36ea1e1c5390a8a4db20e7c05b05c604f40e58b491b6d02c69b587d5043e08540f593591056434405881cf0c022d2c1e1805b244a04f4641848b1aa90f0e66b8c790f6633cc384854906e214fc29c819b0c2e45749b785f30bee336c6748cef078611f466f47b385ca0734133848b19d9073e058821519aa087c68f803d039e018c20d8084839f053469540b183d6085410f93591056434405885fb0c023272058c1eb26d61f5438387050f6602c45a581cf03a2098417088310c2e328628286e090630b8410f8831108a320a418c1eb26d61f5480b8845194102c610a821f03d64d6441590d1007a0d941b58831061e32740588caf22ce348c20891508163017c05883e1010932761b58365042a087c418830f0e121c1c29c854503364dbc2e78d230bee34e49368caf016213dc26948318e1215241b8853f0a72066c30b8fad22ba4dbc20b85f30bee348c6938d33078634e23d9c1eb042a087c9b59359105643443ea87090a921c1c1b8853f0a721c140cd80010f66185c282915d26de1b842fb82e11062348c8e48d3890632d2c0e682611062321c8e48c9ca6bb13e436b47b3842a087c9b587d50f664d745a58ca10dd6320a3d9c36b06ca085410f830f06de1ecc42253718dd61ba46a4536b9052087c10a81eb26b24daa9b7c7090e0e066c2fc85ce8787176c22283c2a6d7088c10a821f0e1215241b8853f0a7215140cd936926d636ec8ae925b26db17dc269536b8446085410f8d4d0e12) (ReplayFast.packedGroup 6 0x5546aa410b8c2e4d9a044c6ef0dea3562000cc25000200c601e8063082e0222000cc250bfa00c42e9804f014a0dbc1b280011842083c31188290faa042c2d78d228217099c0854001984a00c42e9804f014a1ea42dc87d7180a3ce461c800121a220ac8ff85d70dc62af461e4001809e02948e486e3000230f442885b318311f5e027820f23fe47bc41545b9809e187474691ff105220ec61285fd006218d405285b90cea1db61308267138630622dcc0a5009e309401891ff1376039c414883b0bfa18d41b783650cea11f48748267138631fa07fd169244100c602780a50e121c1c0cd936901fe35b46d9817b0be6317c64585cf006234bc2fd86131b6e099c37085b918591b860fb80ed00aa442a07fc47b014a0dbc1b280ff0b5e175e05281f9041e30642dcc417235503fe07f819b1ae217cc370926c81ff013c384854906e214fc29c819b01fe4d948ff85f31916457443b8dd5103616e207fc82b21a2175c02780a515de104c20b876d0be62afc07f84430056455a3b6c0a51b461f5c377876c99270294633c36f06ca16ba612d3691b1230949b48d890e1215241b8853f0a72066c2fb915d1036365c3758d46984b364c37186ef1b2e1ebc6c24c09992607e463f4ac58dc235f255fc7090e06481255ec7070e0a186417e86d88e871c0c38283b30b561d0a427c047251d209e3718dda8ff31fe42a2853909a51fe605284bf1b291db666284bf1b8d11b62d2846b8e06363a0e9c0a50a9214e4236817b08d504360528cc91619013e1f7804f03a60432167c2671591013e0279369059e35b43a0d369033617e46458d2f014a2c340fb9374859f013c2008403014a0b3c58687410dd61b8c66a881b1b2633246d447418a7e066c29c87090a920dc42fc915d014a2c346d68cc91b2d0b3e38387051ad21b841678d7c8dc31bac3718d43103635e22f0c7090a920dc429f8539033635d42fc915d098a37542dcc6e31ba104360cd804f184217e429f85390e1215241b8915d187a0fbc9b48c2d0b72043461245b987fa30a426281cf8dc630e2086c0a501632c342fc836f021a073a027c19b0e0e1c2402785cf0c2614fc29c854906e2457464580b107e60fec1f780a506de0d9438281d3184a306461e8c3507ce11f41408c0904da07e456286bf159507ee61a8c1906de0d9413c81f90e81074e05291aa809f02c41f983f707f60fbc052804f23563092027c5f70be6175c1db847d03f6013c036806f00c6304460c8c29186230e4604860108f630d431a826d03a61ebc61e41d383321a3417485b90f62074a0fdc5f7077a14e42a2876d011230a404487030e0a169c39e8c408113029404440b1814a4da40588c2d07de46aa058c3f907ea0fbc0528d891b3e02c40fd85e10dc11d061338abe8dc333943d78dbb247234bc174836f06ca11ec23e8db70502324c136807b157d17863d780a506de0d941b583170b5f43a44e141fb8f5e36ec40d8db90d1a17841db83bd014a01b47d984f7230e45042fd847d1a5e36dc649819900aa09b40fd82e103a61eac3d6920d234e18d46d9817b18be038493341fb8a72151477684da81630fbc052836f06ca0dac6a68abd26e601b47d984f71b76450430d92e308fa36dc6978281192607ec172826d157d02be91c933d10b102961b7836506d602c40528217042616bc1f7861b10b24dbc3708741185a0fd41fc8d89015e367a3a0c3ef10b2186c1b7836506d60fec1fb83f3185202bc61246e187de216430d836f06ca0dac6108d6d0802100c6b28d69015f43a477784f5015d16be0cd80a5191606e40d985f70c361d0437085af18ce084c10b81eb0ff2209c42780a5042e084c63385af0336322c2fb86e10c361fe455ecb491a99213e4278cd700a62af48ff847b1aa9213e378814919dd209e6a3814919bd1fe695c85390a8a3ecc26947418dc216bc63380a5042635946a1861b0292055466d8fb31ad11b86052819b0e8116be0cd80a50b5e17dc64545af98ce0294109821703d6066c2d786e10c36322c9b785d10ff2209c311882b21a232846a1814919b5209e6b68ce501e600ac2228053104d1fe603781eb195e1fe46a68d4322ce32ca3fcc0f3196e1fe4416884f26d532de24c8445029e32da69ecd4d1a4f35643778d48995f14e42a284d309ee462a650c02b1f011b86052819b0dc21d062fc8c8a8dc31b842d78c67014a084c65085f31aa235c43a09360994302940cd8c8b8e121c1c97c46e1814a085c3848707033636cc30d8c8a8b5f319c0528213042e1c24383819b0bf64dbc2d786e1191636ca370c0a5042e084c63385fb26de066c2d787090e0e1b84645c5f30b9d1b869af8d508b5f16bc6a18d6d0bfe35f40a48cdb0a0a1b822d7c5af0fef00ac22291570fba1fdc079849898cf0294109821701621c24383819b185a307430d85cf0bee349a07fc7090e06428433082550886301401880fe9697131c98b4abd805620ac41690d1236e03fc03e844301da039c629918119052ae627c88308dc31c1c382861906161b824e4c6f11a8520c6383870501af186436b40a59062035c05286df8dbe34ac40d8d390f5e1b8c69e47af8e0e1c1416746df8e1215241b8853f0a72066c3748d3d22ba17dc36f4741905643449b147278a7e066c2fc85390e1215241b8915d1a7a206c3718d388dbf1bbc69c466b8e0e))) (q (ReplayFast.packedGroup 6 0x21de00087070e060dac43b4cef81fe339c00087070e060dac677887790ee43ba677c4e11bba35843738dda99db16ec43b919281ff339c92d80fe99cf36bc6b08ce7029a33da673cdaf1ac23eb43768ddc99bf16ec36b4cdb83d6000468d820303da310499f8d3e99af0cac40e4cd5895614742694cc982fa135426b80450bea11741ec4cc5897a48a265bcc9d04b132be1d18237054e425c692816b263e32040108ce722512436102824712192b3e1988335159d32862f9918c993b31540174c9580224682224cc9508923a6c2228e96889311242259018992b40fc750844720510c8e1bc8322904b0cd42aa8825227e0bda506ca0d10290bde1bc82f699270e943984c6f873a31ba643c339223131fe1cf90ba897f15cc25f4c798e6e42323e5c7cb10bd31be19c9282988f0e6c3b04c35876608c2612cf75040208140f68fce9813091c3804b4b8eaa1c4256ec20303da08147154ac586de000412b4abf866a31f24e4c86b0f971f2c998487789920b5a428cfc703f23e1a414c00106de096240fc14f1e0d207698a90852651206e287932e8ff3154c99747f78b1a1fbc40c47dd8a1e04ac85347d786764aa23d4d13f07551db693e88148e87043c0ad4741a106204c99847279a760ed2370c15f0efe1f441d546dfa62a04ac7ce4623a1224ca22efc38f0bbd17ee19c8eb48bc30dec68545df86ea45948b845dd85460c7c3618c948baf1b0419381c91fa117562b384d48a8f151c95445d3854e0ce416d45b986f60c8a2d9c2a706720e7418645af819a06022ccc399256d132e1c7875e897f12542c8449d8a2a3da21bbc3771a15126e2b085810e6a16b2237c39f22bd11862ef935488bf09240974271874a09c2214c5850a9906b601b81ac884f15d41c992fa88430a9c963441fa16a282a1eec3dd18ad105e15383391215104e15191f887bb02a483142f7871e0eaa173c5190b1d0b4634e81091a390b3e38280c8853b190c14cc0a1079d084617b921083f718e431e827c83d316ec2e1866483a705dc06382430e0104362238428815f188453340a588be132c25d871523aa1664253404f8ac24cb2018c2490402454a013c6172385000e0258001189641e2000c027000600c46c2800126de029486180af1a8e0b446c986ef0dca013a057c6ed0dea013e6cb860b1b1100c6018810d015e029402784bf004e3724679410d815e029400090c3009e0b4425f8cb30062054460e40b19ac21bd46df40af814a000458680b1014a013c25f80270002430c1688d49015e441a058c36f08c2117c12d40af88463724614404f814a0004013804f0bf2213c29c854509ad013e0138001015e108469e8001015e108421180270112009c02740898de202246d440af814a02c4000404f9b3e05546164027804e029400090c306d62d2a013c0270006366c0868000804b4dc46ae8dac80470e1c8518a04800707a400080af0e82066c00085f919160094393800126de184c05290c3015e066c2fc820f01e614fc29c87090a920dc48ae802505a2008c24785fb161a090c1de804f00aa000c03e91b7105a109c14c85e0815f029400090c3004a0b4461c9369083e30b2012c00126de17e405287090a920dc429f83650a720dac0cd8025183a4da4645915d0c2630b460c830f187a0b940fd402580024dbc30d80010e8203cc01180a50c3a3a340e9817b0c3a03cc000936f0bf6029458682430bf2013c384854906e214fc29c819b22ba184c0578025042235541738d1e84234d6c02a86eb053237520e9c0a500022c34121936f1a66184c02a82991b85009e2d4849a8007187400085f9014a009c012817b00063314375884f1aa1009600085f9014a0094623884f015d008e000936f0bf202940cd802326d207a4616836f06ca322c3098c19186a09e40fc82ce81ff088c6df40af98be31bc3758c52804700040118740805701540fb82988047008c0388643091e00049b7861d07ba00042fc804f014a152429c8545220e2bbc2378e8d1e72213c91940238002103402793428003066c0118c8b0ba208449b480af0002013c01587f71ad900ae01180a51386098410880af0002123c0e9804f0e061c1407f8ca10fba1edc222802b041e03cc14e8af915ee127428c881e81ff066c0118c8b0bee35e44e48023014a48e417e8ac4804708449b480af0002013c07f85d30826348c0118055190e21442458d7488270004108804f015e4da407f8ca121a220ac40e820f0dbe21da07fcd6d1a5e00ac2ee844501e603fc8ab41ff83fe18040798ef2842302bc00080a5042203cc4dd42e784ce1b82108d369015e000424781d3041e2afc6d940afa6d2000424781d3015e084455f8c3084231fe4031803d014a3e22057c0a5021602ba0e7d24509b502be05787090e0e066c6168c350c26173c2fb85d4815f00040f48c21088a30b4336848f03a602941b783650eda2d8457a80af04f23a3403491d71036073c61e41e9814a042e01e8f82815f2bd4336836f06ca09f44e18b6104d23022000cc25000202bc9b48031185902be9b48001184a013c052836f06ca02bc2d781e91a5d02be9b481f7192634ba000c001184a02bc0188c9c815f000461280af08f61d0c6eb40af8002309420b847b0826187402780a506ca0dac6aa821102163ecc057830d19da2b741738c78882f0004612847b1b4e) (q (ReplayFast.packedGroup 6 0x405286f519fd029602b8031020201f40528d43040a03fc0868d43040a1c243828ce316ba355413485fd105e320c7be8c52821b08141b7836521d2351c0868c53036e122c64180eb13fd06de6aa93110bfa3df207fc61d000230741188c6701fe351a052c6f5020100c603e810100ae00c434e8088806306740188d491ab20fdc64585f51a8500c637a819d000234246d485d9014a0f0c6b48c8b08f600dc23e85ef1b4e323c6d185fd0c6a3ddc41e9103006102960ce87090e0e17d42e786190049015e080861d00fa014c000836f06e20dac0fe8057045a183c0db846d0cd607bc3788c15185230e41fb8c210bea13440528f3b05ae30346188c0504ba19e2378c00106de15241b8853f0a720dac2a2840307f634246d48d690bea13440528f3b05ae32f46d1825d0ee619e615b824d156519ae6a48403183911b660c84031a5507be000836b0d3a0b6430e822d03fa0d940f78c15057211b47d6830d18220b8c56641ef80020dac34e82d903fa100c68480290c1619e40f7879d1f5a1f544ed8ce08c1f040430e807d0002015c116870503fa2bcc3818af100a64dc4044869d0e7e1cf40c48a2914c23ebc858898a8113022469341fd800207f43078cfe83fb000410381fd19f5015e080807d06ca0dac02b830d0cd6009202bc0010c3a08a429c85452696015c26a462f8e0e14e438185450d6e17d426a460f840e07cc68f460b9a920ae46d441ef86d60d941878d491a5607bc6d64601973e2c5c3258b9288db30f40008c15183a0d941b58c19061e07be0f7883682030404029846d0f661c0c383807d0c1643bc29c854523d6000438487070c01182e00087090e0e0dac94a86018c02173c30782270c6118062e3862e8bff1c2438185e70cc10c861908d308bcb00042f28cff1a2e0aec65545e599960ae415e8cb289c3179c331446d8202014c38487070a72151423687b309c20674307821d0b9e4d2c2f584d489c311b403e84e106d60d947d6830e89c3468c8a8446d80a61ecc03e836506d611b42709247061911b629f85450a0e3a9a080c07d00a600041b58d4d020211b411480610bca17fc16b912d19820004686836f0a721c0c3828c5f04ae05f41238b19163628bc0a981450ab6367c67285a915722c546dd85730b1e205484386e71f5d17fe080800108da08a403092368bcb0404000846d045201846868d4d056e48dc660446d811604060008d0d1a9a08041b58c2d046200a423682d91b720ae433c8ad10f3a1f542ff81011ada0fd46338d888203000468681011566092412385e48bff30b40008d0d1a9a08046978055202e17fc6dd446d800208c46168d0d1a9a08042368d8901e618044db446d985a3534236936c8c030ffc1fa8d9f098a35b22ffcd4d1f5a2d222f2cc5f242a36ca27bc085007605f2266c001040a07e467d4425800208141078c14836f06dc20084031b09088e10281ed1a5d07fe45e88c1050622fa0e7c401268502c600081cf016234420e7c249048e318a080c00106de095c90a882881ff03cc4db40b18496313203ec0530e061c141d9873e80af00fc8da40538002346c0298057040a36fa02bc05319b607ac29c85450c1a46bc26d85390a8a109426b4053816204046d7805300ae36fc3068fab098e109467b8ccf044a050c6204057820236bc02980ff1bba13144134053820236bc07f8ddd1b02015c0e78c4100fa014c6df81ff19ee13dc8d641ff8286333c264882680a7000468d860d1f5611f467b8839194a014c6e680e704921e7a03ec1cf1882015c0008d1b1b0204046d78d9b01e601f46df8fab19ee014c3cf824911f2373203ec1cf1882366c07980570002346c6c085e5006e04046d780ff1bba17fc0ff91431a7e20b442c91b709ee01f40298cf6839f015c6c08063039e36fc1118d9b0002346c086912d18e5088e03180011a3611ec8968dd7105e31ca02bcd810002346c1118dbf07f60fcc6208d9b00c611ec6eb912d18e6015c30d8d3f04ce133423e8ca480af018c0808daf016244b463980ff1bba000468d8037076e065c777847d19ee329402b9237199e03dc048874d0f5646ec9328d3e899b038c48642238002346c6c085e5006e04046d7836f0c1a3eac67b81cf18820fd46cd88391b9a096422f87a50fbe050c66783cb0886112c6398177018d073e30680b10a7215140318225248a46bc26d41018202360407f8ddd01621ba46df81cf07f248ac62041cf81fe377408086e91b7e18343848707039e25442e741cf8a1214e42a285e909a5040607f8ddd23ee1ba46df40ff81621ebc30b8fad1b5e33dc07f8dbf0202073c90441019b5e02c408081cf844a052c62041018a7215148d784d281ff3eb467b80b10f5e36bc0008d1b01fe31049258d3f03e6180402d810107fa0fdc6cd8d8108f6133423e8dd71b9a329431a826d23bd04060008d1b016203fc620924b1a7e07cc2ec8fad19ee1ebc6d786ef0cd6376c170919f028e1eac66790d109a23afc6c040ff9f5a33dc3d7814b1b5d02c607f8d61016213846ee86e70dda376c43b8dae8163358400087070e061c141b58dbf01621bc41118daf1bb633b436c40ff8202186c07f8c411ac205240aa8cf71dde36ba080c36506d60c3c7d6830c81ff018c67380ff19de14e42a288770c16040410e81ce8c171c1c1b2870506d60c3c186860b26b9) (ReplayFast.packedGroup 6 0x4aea231ca21144a2874194912a859312a455582c9176e3cfc5e042c99b9e2fec28a86c3227509de13b873905921c4c50c89f11b9e26aa164c987132e26244c7427794261c4c4c941bb86de425c1cf9095046e427c12b81bb04ee352c06d9054852f044c4fe4277846e095c1cf836f215617cc65690ad212645f40338c7e81b308dc1b7839f01b2340498f837281b30e7c11b80d904b20dbc164837303a731540d3c06900de09da06cc04106de0e7c692823709fe190c31c800b195a036423485f1237e1e4a06cc39f06de190c0059097046e42b40208d2509fe0ed40bb80d90b56118c00a91bf20aa1a1c378873c81b30dbc321800b212e0e7c0bb82370ce616ec32e91bf04ee1ecc3e38237073e19cc32e91bf04ee179c2dd85d106de190c0059095059a425c65682550082349412183b5056a0ea413081eb0536075c04283ef1f42168c39c8cd50db204dc06c81a703a61e843db82970fea1ba476780eb1fe91ba637586e9204d1fd681180eb1dbd1ba60a686e91eb51f1e1cf83b502ee16a40c647b3802a079a100c2010f6608341058e1e8f6708047c7820f1c3108061008dca8ce70e7c1b786430016425485680410fb50dbe1b5800105ae0e7c1b7867304ae05dc64082d9105217bc084869d0e121c1c3818705022e13fc8b782070f3e347446b886313051e7e44f8863117119ce1b5800105ae042416c869d0e120dbc2a487070e061c141cf83b50f8e06242d586730f66047c2688117198e1e7c0588a351a3a2cf44e78a73166235143c380a28f8f1c0c3828ac68f670dac00092808f3f014c27f8793a2de09da00ac015001a030a378c1af046e307c84f92ad0cb61c5483b87da8dbb2ccc3ec465193f2060a295c55d079a435c291854309a910e62ac80a918f90efe32f8c5a847f08fc21c40178046005c0c94031892e164a011c9ef002e2e8c49a8023177a00c439a83c3074e0a345a84031951a00c45df83bf176a04ec095852a877f008c5de8563077e2dec08e822d19090efe00b8ba306ea15f45468031095609468b88a330f99008e1288b7b13de005c5d1802305262c82128c01717460dec546838d0062059c19a83ab1a161f343e78bb509560474843857d211228cc34e8bbf0ca21c140648557175d00c600b8ba304a22ef4018837516f616a40654251802e2e8c1bd8031802e2e8c28e8bb5066a2074546401780622a340b3818907622eec4f786f116420a1c5a88017177e0e6c12893311026420c6a2876106de2ed41df86dc802f2a340c48bbb13de1bc4590828716a215d401883b307621cdc5de85190aa6163c40a908706b24c6c4048baf0d3a2dec6908017190a46141b387928de32a340c48bbb0aea27bc01883b10de22efc39b8bbd0a32154c2c78813102a420c8438d2910122d445bd82371df21c146928c850f271a1c27f46f193de06245dd8a8d0a323cfc3c986f117691e4e1cd92b7245e19b406680d322fa2d42392c68722f900c63c989ef151a15d43cf9331102e1dfc40990830e4a0c640b38d2916a2436c5df839b0ec22ed41df83e907b62ebc5d380270ada10dc28b807909da057c72f810900611e7e5468167126a123c4f78495175e15b421b8251177e1c141d092d30b0e1a0486d872f0cf62d4464c82870bc602fc590472593de1e7c590828721ca2d42128c39b092e2e9c128876107b62ed2128c5752106204c1ed8bb50e4a09423cfca8d03122eec2ba89ef21ca2d44694908310264cc42478495092e2ebc5d380bf23511e4e0c48bba8443088439740178036005c94447738d9e1b242e747698a1e1f1a3adc5751a51008e3ad85570aa62ebc5dd8cd9017e008c26890f48eb70cb41bd880910c21d6c9948a8c80473de45de837b07522a341c6818b066a342c05f8bb500461192395c56f02364bfa392c551175e154c5de854f0aaa290c32c89350e4a2efc39b8b071efe1aa42c38a868e4b2ed479f8a8c8de3154c5de87030aaa290c0b385510dbb03245d7468f846e09dc8558ca104ad191e11b80b301b64b7a307c5810e720e8439743bf8ae615444f784950b2220543f688130f1e420c22185890dfe24dc4998a8d02c60e6c0c18ad525c2262c06780d10c1e0494066866d0c062c8408c80ab07b610d45d387c5089e114c1e083bf0d1e191c966467989ae31a4269466ba1061652011c57d06f60eac3e790870c86008c3888a430a9e155c0b38baf19aa12ac1e68027035118662c2872a8c1f2b54654925325c1182e25192408bb33e740c1452b977e137c36d85150d7e3da224cc789210e1f6484c870e88db128c24d44458e6a1c621e1c5810ac21cbc110873083a31a0433d85ce805300a40f8805518a207421b8c1f7027908b63598fbb1ea10886308852b21a5081e31c86130b9d07f62bd81aa83df1e1c42a81b7890e2814050864308c906ae1cd90830f1e2b5439280cd0cda211a086c5750f261632080c6dd1ba61b5a07fc2211a59022639e826280fb00fc031841107da03241ec40578aa615cc5a5405380821da2018d12d02f9009e02987b3020201f43848057033a00c401280270111029607d87fe806300c402b819d020201f400080a51a1235246b48207191603fc3fa882b23fe369c23d848b1b0a323c0758499011211142f78da281ff000468480371a92081c2ec9103025e06ac30585ef0492368a052c10100fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6740cf81a1002600749518643001609b40cd801903da1a241d8887d0f4209161228efd04ca3fc20cdd2a3033e066c12b8247017e172c2e0866084db067c0d0870507420dca123c97b033e066c12b80a12546190c1e788b2803b0a0c9518013003a245c146889483db1c0c1b9402581520f3a00ec6430506172c2e0874f004a251c00e8660804b0064442401d814202fc1e788aa8027091c141819f033600940b68013003a251c0f6879110c22814321825883db067c0cd84870142095a00ec19d18fe122c23740138e0600740094025804a0a0c0cf819b03da0e7c00e87051052095c2e585c1033a198405f879e83db091c14185cb0b82067c0cd81ed1155091e141925f0b9617040cf819b004a22cc0f6d2a304ae02fc3304025803221bc30c83a3074e220444d898910e5008e1d38372803f07b41028fea803b0e7c3ed40198e060a0c3ed80230506172c2e3819d0032007c00e8769075a0ec41cf839d004a1ecc3d0868906121ba409b8247048a09b47b881451e61091e1cf82471181008e011876907421e4a3d0c019003a037a3c9c61903191da6011819281830dfc1784023818218643b483a70746008c4bf898911a509b60ce8fd3202a3b6c7ab826d118204a448347698ed20a3448b4769818206244a140b18b021cc2009c013003a1d3c3b480b081831d3c009801d01821da63d980c28e9f067c0cd802504ae02c2012c19f0336095c012474986f215640b946e98342066c16b46df8f1220543b443898d3a0e22331d2e50b590b4616c82d105ad18ae43692b08c47498c2f2c3db004d175e1bd8c750e1d0cb61bd832d0c4620222e6d0cb05a514fe28a86c30ded14e656a8cb925c1133672f8f6b02863ca21e4c57d079110762ba8519075f154c2c74389821242221bec5150dbd0c9e39a8b06863f029c0b742bf804e0322141c025016107fe2b7817c830f2c7c17b40b192861e8444a4025804a0e844bf85cd004a0e841ce85c70db20afc058839f0712067400c801f05060cfc09b81ff0af60c7c46f86c102523d241328267030d0c7e0ce819b0d8204a47a281ed1e910a0e0cd80250162068416b82d90b9a0e841ce85c70db20afc1cf819d063e0c9c14185d711b90c9e0ce819b11be1b041938fd103da3e52141c2830d66042434e882b11cd0c7e05885c123ce13342e3841d0c510afe0588025073a06840cd88f5057e238c19f82d905ae1acc084869d1272047437442bf873a0e7c141890681630094058839f118222fc1438872816302c401283a112fd02c60588025073e0afc012839d07120c7c47a828711010c7e18f8287243a23c218fc6ff02c621fc43c86c10e9d0afe476839d073e241c48286ff02c604a415f87951ea50afe1ce839f120e0c74151837d07121ee415f8748848f24141ce839f120e006400f813702520c741d68f56848b09a41338ecc81631a74012839d07420e243e3804f0162240c47888bf11ea23ec3608811244621a2058c7c70b9a00941d0839d0b8e1b6434e914d07420e741cf869d009e02c41d7897f126a15cc0cd86c1124a0c7c6ad86c106fa0c7c3e482451f2902c64bc88cd125e24440588920846b12d490942238a46182a058c37d02c615ec11a87c8804b1fd447e85c10e06172c009801d01621fd401385390446009429f87030e0a151412387b70aa61a8c49488c30a3215cc79f858f123e204c28f8a32848f23f401285c10b9a1fd438186b70b9606740cd8d171a72376c12381ed04920ecc6358dc702ee13842f2917f11c114e63fa87030e0a260c01388d71e7e0f6c4b440b18182198c0584223804a1fd401385c10b9a1c0c35b85390a8a148c3c984d6804b1fd438185cb0b8206840cd8025067e0b6416b86630d3a042408e87ff0162240468e88a2804b00942e385c10c5500963fa8703044613344168339004920b647381a103360b6416b869d021220ae08e8d1d1141133619f917e804b1c1447485c70b9a06840cd86d911c61b042668dbb05b20b5c2648024899b238c2e687050b8e1b6447486c107663772111c19d033613341118d0c904f1464997442d884610b426c47ff8026007406047f5833e06841b98013003200740b380c1005d1f6e0cf81a125464a7c1b947c7924a1a8c4bd47b792421a8c4ba47b38cbe4a8a3d0c29311f91e4e009801f031204820dbc789210e06da389c16d03151bc60138f908dd725bc0bb914a8dd334744544673894a16b230cc1670e0642b22e1d1510625118e03c921e86df1b4c41141fb8d9e18620e9c3a3046e09f40b38373055a0abc34780b3017200820ddd3131bbe37e40768e72834f4d3c4e640d9834e4c7c1cf823706d203640e982d6834f0dbc1cf8237215a42540dd81a703f50b261648e111e9a053c78242c98592381c0a48f12859305140a18e32834f0e7c1da80d9037608dc1b781a70b120b2469284ff01723b02164c25505be17bc38a86390cc209de05f818c834f06ec06c839f076a069c13b82551ac509de7a881a783760e7c1b79095215a08dc0d381fb84b206f402187da834f06ec1cf823706de07ec05b80bd034e29da0fdc0d90376095416f85ef0d3a190c050839f06de42541509097046e34941da86610b8618e40fd8cc309fe033405c88f3008a0a6c33b82770226168c2d4873926121354164871308c619cc5228f3f148119ce6e78a550652) (ReplayFast.packedGroup 6 0x6144a98891876e01e428d88719cbe49c481645cb8a22172a417c98111aa25f437f857b066a20ba42fc51d0a12259c3e988d4905f058c1dd83b90aae4bac46948038c861a7496747d38af222fc89b93148c570e9c00e45cb877615dc35f8fb925610a661e6885f0d3a30ec99c86430532452a298c38f06f60cd431544dd91721ff4272446d8f12315a0c2c18511a905860b08530830b0614291846d09ba260217bc33505ed137637f83db09ba259a298c3bb0772156405492008357058c1dd83b90a621e6c0c14185844625f40c281ab0af62602295c11d211106ae0c288710355137628a880309b906ae0c281ab031614ac1c6837b117605dc2d581630dfa1f4c45c8557024604ac19a88d30f9a1e3c29185630b9620ba3e9c7cf118514ae44888ad12961bf40b1852b210e22e42ab811d127e24741c087d31e7e25023e9c3cd0f661a740bb870d0c864662295c39b0fa506ae0c288910dfa058c1dd83b90356252c1cd852b0eee1f4e3ca876107b62502295c8ad0ac6148c2ab893f1162345442a9249128106ae0c2852b0a461f4c0d5818a8fa70e3437e816307760ee43e287770f9a1e5446988cd030506ae2ab8563071a061429585230fa61e640c187610246233446987cd0f1e20bc68a81ab12d923361db814d02923c7c2088e088fa71f4c461c33511a514ae44886fd0a46058c084852b10e223343ca90871172155c458837b071a22ee19a8650916322b446e893f094a0f344b780bf09b2150c47b869d19220e1469a487191220ea40c488bb1e7e230a295c8910a46051c0a1814510e20ecc2918147028605140958123021214ac458894b128215f484484ab238a1a7451986b910921bda458c6fd0a46058c1dd83b906f64ca43e6878f0f8a153c2ab882f076e34541e6896f116238fc25780b50176235e03180208a570514095812302121bf4291816311ae22e42ab88dd06f64ca43e685230f1e14ac417c96312b220bc96548dd8a5624fa46bc1450256048c43387cf11a6252c4a0882f1315234e1bd932891231bf4291816307760ee42ad83870f8a1ddc3c387cd10aa1e543ec8c130e1e451c084869d112223340958145265242244a048cd9ea6060c1c6894a912304244488f531256174c49d4891828e050c0a283b310e30edc7fb84111c6913760b183bb077215e428a87770ffa22fa0c2c1850af20f6c4b341858e72061444385810a460dec1c683351a1619444488123025247143698882830b1ce40c58167030a137438288711a52305c8a3890912820dbc49648718dfa058c3ca8797117243242ab893f0192250428a88be89bb1bf40b183bb07720334069890910461a1c35c884707b624fc4a085570a2a13720c2c6fd02c60eec1dc837b071a0a340c280cd066a342c1d587cd0f8a155c43848a78da647120c2c38d06f606148418335232d21c6438868707b6243a438c84707b62562058c8711a52229c34380b08ce7157c339417582c60eec1dc85310f361e440c280e502e9230e1ed88b0915f156c2ab88ae917722b439c88ba91671b0c1c981310ec5200e4598803264523061d2801c917f0eec09584e485d301dc197815e80530ba401448bd990a04745378853849e0b5a395cf510d66334a1f5c2a7258a0b7419d885285970cdc567423f886e196439581670ace1c0c2a682f510da08fc2578209078e0b2c1f580208827304c6da841291730ee41dd8776916714a429386bf09c5217e2b28d1d1f5e042442f8db1246122ae354886910da20b2454c069223522962b383c29147154c948881091430e8c19e92ee8e430e7445292f103aa0d9c35c872104f112fe2a884be852f0a5c5c4489f878e0a0244dc35f215d072e1328059039508862f7863b0411004e00982208507004c14143c380260f0a2e0c0130b81068600981a0840f004c10341d18026074200ec0130039074e00981d2912b004c657408f8026023a442c0131d892206009914e90ff004c712487d8026326243cc01314c921de0098d1290e7004c8ae486f80264782436c013212519f6009867c8f3f004c3cf4619802618621e3c013078d1b4600986d08d57004c35548698026439a38dc0132289173e009871a8413004c2e74021802600820f9d1fd0e3107c671081f31fd207c473041f3841207cc71644278aa2109a41ec51d0edd20e63c790830af620e40c140b1874e02c241cd2c3131520de255851d0a0d20be2be9100905b075c06e827a860f0c1c18083728dbf0ab497343c980de0f2233fc5bb07b11696230824911fd0bee064885885eb12b4887410785f60bd4083442b8b4a10ac29245958dbe19fa0b9c3790f9a1f3c84187890b2a051c0b9482b9e2a050c71a47ff87460d9c157840e8feb16247cf422d8ace08b23edc37519ad1f261af91248793000486743718aba0f22111c55d0445015602a83708f8f00ec73847b7873a321a3d9c55d19a9029602080a48cb315ac32c47a9802e290a3d0c65718ed171e0008d0c83c7171c0f1479f8b063e6a3c9c3a71de11dce1c9921c8ed30ca47e2474f865233e2162c16705891ba61c98b6a8c330e9465845cb879a48a22e0c5850ee61cba1e1c58505070e84110426d892e2bba110c737044231e2123c703247506864118687047e1b420cfc3db057d06762a98b0083371ea42c7401d8e6a0f0a00cc6a320a5004e14185cb0b8e)) (q (ReplayFast.packedGroup 6 0xe6c2a98591144e204c40a878f210e262c98d87110d1a180c2ed86452469113619c844c8b172fcc2e6868b031a1bfc5fb8aa517f2162c2ba8553104e154c28c8bb50b1e205484388090e322e6a2c5c553073e209c2c583b30e4d1c7e0ea871e8e4f15d42a98519176a163c0ea8271102a033484392851012048c7a18b9a8e3f09c406687288dff283c5fb86ff15491c6619c8dd3054e22f237fc41d1026420c3ad8b648b1707ac1da91550b15170606983970b8117362e68bf28beb06bc84f81770e4d17365fb8aa50aa61c7c39e8989083a2ed440a85fb210e20245cd45cb966a0a1c5b245c18a3248ba2c5c55315c2107419f881524fa2de2289c5530eda1072271d21509b11376913914685a306bc15382d0893f374c19c86d1037a33aa14cc519053111c63aa880888bb1ce486d444f8ade197c7bc8437017e33642688470889b0a9c48583ae880f08e496f43bb854e0cec63d43b99a8a43ea1dbc73b01950ebe3ca886713163d4c1adc6b9024631ba1abc4811f210a6619a819a81c3127c14c40b181c205b4058818c86a319ec2e0434f8956490a167c33901b10afe39b8718839310dc62e40e1816203844b941ab999215320c0c49f192103a62f485e7259d038628c8181059e038407481ab0aa615cc37f85130aa6163c40c87e70391091e2b484ab0b9907261db8875156a0f6c46341ab8dfe232c2a9851281d306044b382cf01c215cc37f88b503560afc11688c50662091c464834f03920424074434f892a21d215fc1671e7a0afc44683b707b613744a642bf8dfe154428941ab916a059c46c81ab033e25820d5c2cf02c603842b986ff07760ee42a887c51026163424a8898830b059c0cf40e98aa20edc1dd83b90b16204c40a87c50f721fb41a7835b089a200c16040e1859e22d40c080b112ca0384198818481c30d5c05888cf1126044c49180e10ee624c2070c0b101d2224c467839b0af6058c37f83bb0772038415f87c5117206ac3f18795028632a4489913d11ca0d441db8621080d0afe2b484ab02ce117498484db057e02c41d789770e06113a22ec56902fa12ac0b3804508ba135c2fa84e307b60f62271cd15057d11762b481670162147c26282f112ee0ebc22e86f081c302c407485691126233c0b384e301c20ebc4bb870305e2113e35486af1f2210f41f3820881d302c446781670212172c44980e182c61bfc2bd88b90f2a2b541dc83bb0f8a1dec0af87eb01620edc27180e101d2113c4ad45cb8162224c058856902ce138c1d789770e063e4421f83e910d1138e0588f3d0e3e02221a8c3db129d0b3e05882cf12e50bc60ff856f1f764b3a116c11d045a07fa167c3510aa2257c2e588b506a20bc4123855102ce2614167896086a30bc44be85cb116a15bc1a883c311b622741db85750b1e138c40c435186a225122e6c51f09ad0d4619a83510aea23522e5c18112cd0d562b784ea85e30bc41aa88d48a270eec1dc81630aea3a2a271c7e7156a0f6c4ab44dd892e2ad42c987e5102d0d562ba8354839315441db83b9039207fa1d7c0b10aa6155c4ad435582c60ee41dd86fd0aa61ddc40a83ae86a30eec1dc858f06aa204c1a8834f0f890f762a985cd101106061ee818086af02c40c9435587760ee40cd835506ae3a2a1eec12b11a90606178818111a90a0e35f83dc8343159c1414181877615c427288050f3620043f381630fa6060c627835709ba153c2a8855303060e5c7a98181130203341db81a109c62ad4275891b12c225542c390dc89d7161c14141a1929224b4484893f0cb20682271c88d1106226432c87370c310bc60588972839302843fb844e830b248c0588113112505060e481a28163172c4a282f10312260446a860f0d721ce42e78141030a0eec058896b0a2604ac3b1839721b6246a058c14112ce183c35c87390af21bf40b183bb077204ac27587fd100a1ddc3cd855b01610f7619886f685e30bc428a86bf0aee0eec27188050f36311c46a42f18282259a0bac73b05e5050628e814082c30fa404241418282172c0b0893f02ea172c0c2851b127905d62e58185127a05d4249888682eb172c44385cb030a24f403c887082c306140a0855f004e22fa0a0c18902ea224442f88b50ab20f7444b8559076e0eec1dc80a9089e1fc43f7879105e205040b088d90af626120b0c5cf02c122460ba81851121058696d864313021bfc4578161116922be2bd88d490bf061442f8891912e124c4a9485f8b9e110c457897d07bb225c45a83b707720f720bac18502ea1dbc4a68891111905d645b86ff0e7625f40c28953031216ac46a8897116a146c2bd839b00f2156c1c3817510bd22de39c8980915f22bc45b855912c113761dd84dc8713421c3c487d907123eba2e5c18512a6172c46a48378afa20da2e5c5cb1176257a45fc43713663e4245dc185004e10dc2af857f0752062c0b3851b0fa615342558966916307f40f748ad8d663de2289c96b0a262552438c85f0b560edc438485f876e22b23f4c0270a991e163c287e88b97217c2e588b1112e16ac86d828d123122c60c28953076e225c03c851b092622b67249271203120be1ec87b28b972604417885f088606141c7895311aa22b42e58967095622c47a889270afa09461ba825091631c543d98fef211122b6456882f06e2032c4b385df124d22b642f85ab112e) (q (ReplayFast.packedGroup 6 0x3ac0718e9e90073c9c7b3814520051ffe0a58ffc8fe340247ab814b1c7512c625885068e83430c8e884d28d3703240e48026887708e421d4697846e310a32ac03b03fd1926258869a86370dd418d4609a5be0082301c0b3100517de15681ec8b97018c8e3446d933e228c4d043bf84ae097c2f3900e86c316241b043ad88fe0bd439d836180260632166cd7f25560b7a12ac1af213e097c38a8cea849f0eb419f927880270bd423f856f04aa434c58385ef141e093c00981ff02ce1c0c34b86490172094c872839f03e60dcc162840f077e0d0a12ac24f05ea004c0ff847f0312283c12a8603017e1a5a12ac47f03122fcc23f83b3049e0bd45078255259e1a5c32480d91009095623f83b105ea1cdc127801303fe059c3818a0f0d2e192432d80b904a609541b982ad078e1ffa127c47f03120bd42b78a0f049e098c8aa8aa5176a15d48a3879910d620442758bf884ab094c403424f88fe062417a8a0f0e6e2fcc12787f1154a2fe44c48bb5227a172a127c47f05ea1cdc507818917e60ec400981ff02ce1c0c12a92cf059a0d8402185f7038a093c99883731026420c552875b16ca223431683bf855a0f1a1b0c1890e6e2fcc55283610b962fe489e89c910e10d86552873703122fcc1d983b1017e096460f933106ce11b44098d4f17f10b3650782f508fe004c0c48bf31ea2095639b82552662204c3c785cb17f22a9489e887084ab1cdc38a83b3076207fc0c48167017e196c32a825504a64cc416f881321060b34552846d0eb6178c5b382090736077441c42cd83da2244156888c81fb050c78d401385ea15bc507817706c2004c58383bf08fe0d841cf82f500262c1c2b790d30bde059c381915501fa0dcc11e88aa80270d840bb82f50ade283c00982cd077f0efc34b42cd802611fc1d9836105ea283c967869704eb05dc11b80d91371004e23f83b300260d840bb82f50e821c548558275059a0754113822916ea41fc97842cd8e82283c17a847f031205dc1b0839f00260ecc38a90ab04ea0b3426886a90d5e15bc43b81670e0603f44438373197e08f40ec8869044e01fc02e92f710f90b360b38703059a0dcc84d823d0c1121de24791f50c0518262b7887f10ee0764113822900ba182413d474188fe0ecc0098361073e05dc0c4816705ea283c9678c85022a046c44892550e8207541138b75061a4bc41b382af1c3609e23a0cc85110e1d0430181c911051d0628c859310261e3c438874091233de411b8603111a472c31685e3180e386c978488d910e201e98c93311026420c3c787411a8a201a443cbf517322a8c3b98bb290e32fe43f2898a8e832a2c55343bf846e4932009c47f06c20e7c17a856f00250d8623f818905ea283c438836107420e741d8826308da0efc2e5446da632180c552874108d9220e24b8bda90e321c42e58a0e90e305dc6428a0f05ea11fc2b78013089e06245f9860302122a949988813102e420c3bf875b10e2220c28c80e702bd220e1988b4090fb129c28c852510eb3a6c0718ee2880f0454203886890e31d6c56a8b668c07180c5f940138b0e004a3f1c27f03ca4b3a3a5cf0f1e19126e24d818a88e70bcc7bc80bf0cbe16ac239449b886e12842bf81670e060c9c260849a88ff0bd40c9874b0c562fe45078aa508fe1f8c68189891769217e0638e9e89c73d443598c85023a16a4271474b8e96283a413c43d0e35209628c8824900f451c5dc4805846e41d2401c0b9004120062aa855114951ff603b832f02b91fde32d865504111fc622786028fdf2c7c19147eb87464b423f1c7e316691f965fc86c1176911fe23f8bcc8d2f2bec1488b348c932d941458afa86070c0c34b86488fc70a4c5e6474b96ca0a345e646ff8dfe1d2a3e9c5530b22432c1ac475d892e4c023aac5750eba1d6a17ac2f517ed1d363cd926285eb283c0f782f50ea911fe14a8afa85eb162c0f7847f0e9a0bd492e45e38e0e447a17ac0bf02ce157c2bf84a10fa6178c436870705e91f4e66c8647108e0374434475182ce02fc66c83731cd209723a6c1ef08fe1d34507837b052a2fe45528afb0642340c5da474d941e1d345f58a53154a155c054838d157d1d361d3823702ce1c14350c3730d0e208c34b8cb5217649a432440b181621a823a5c0b1100d1ca6058920c8e3302c43a546ff81621d4224fc0b10e9911fe39481ef8fa607bc5e6441f9a0a04e21eac4b5221d0a760a3906083df162c529841f03de162c22a867b0d02183c20f8a5308fe12842bf855f154a1c1421b849f0c32178c1ea829c893f328c09d887d19ea04a45da447f8e7207be0f78aa503fa2fe2236cd29228e2d3220fca0f14a6162c20f8aa508ba2fe488a871913121d643c4879110c2281430083af1769107e5078a5316ca107c5528ca90f2a11b45f5441f94a62d942c58bf9154a283c069839708aa1ce433d847f17d6107c59a85810c1e1ce45078c5701521e1c3c886ff079e420c430817f1f5e04a434e855d176a174c2d6849f023e131c8ba932688ff11fc25185a71dea146c5ed47d38b1606245e647c581e239da3cdceb9095e0f1a3bbc5a921b51db62d38e5e8eab0a4c59a4729941e0a345b24727817e072238ccc3318ae2cb237fc75917351a3619f829a820332b4080429d853a3c32322c5192605180e24a8bea8b9b09a407a458b8b16064a1c2c0b1070a) (ReplayFast.packedGroup 6 0x97c1b388f50e2a1fdc1858648860f162425380b90c12077474383071f6219dc10b8629077f179c8c4873d0a661c7210bc33d073a1cdc3698629077e179c47b8216860f009c2c480b90c12076c0ee8e87067a0e7461a81b30362327418388f50f8a0dcc10482ad08820632304ce8701720cf4113822f036606c41ed860883eb07d436682090fee22420fad1db0ee207d2304ce87073a162485c830f0ee20c4c15688f7026a182205ccf8b07b602e2213d10713da096205cc5891132236c1f483e7031a021405c88e0848f27644ce842713a500a63038028811b083c0fb8fea810f3a1c04686b121ca08dc2c48087048e18fe0c6861599b202fc4274247810e3a1c04686b121ca0e7c11b8589016f477405b818d19b202fc88680010f4e0f1a05bc33f046e477485b839f22fa11bc05b8615042646e44028208810f3a1c358839f010e0374123863f1191230e11b87c5073e0dcc10888f318fe17cc436463f846e230c31f48c987b623920b8c58321ca0e7c11b88c902e23be412b83c702f212cc28f91d491cb091c358808701ba036c743856b011a43941cf82370b122394013837311e7063405c860315620ab41a142478d62021c06e808d1d0e15ac872858922aa0cfc0c686970d3223cc10f8085183e44347e491bf048d1a6611b839f0d321c0c2b7926291e70f6c3588e87073e021c2c4808d031a15ac8aa823721ca0cfc34c88e5004e23b60bc9262810f3a1c358808d11e60e7c1ed8086917f1c0c7bf856f11d9021e2c48087117d23ce1ed8e870d6211bc04690e50432162445f46b18d620f6c46c48e58b12129c47248bf894e1a3a2fac33f266a17d2358c3db011a16240c684a7092222fc05c88c70b12129c937868e8bfb41647b38e9f209e3f8409f8ca70bfa099c35848ed83e61fda472c4912379237604c918304ad232e7938f6702863952464c82919120ed2402c23b1a0d0d461d083508f8b0e742f14751a2424a9a347d1c101e603ac700465f900a1f1447645d5846e42dc8ee81d911ba0f1a2dbc39f22fa11bc34781df11e5074e23781df03a5082e11b820a816f11bc96b80b68ad7002c03a82c98c86272a046c2c91d0e02342c482758d1606341ed83b30e7a009c2b784ab245a10f4931864722fa11bc342871b259e0bc413a81d710d110a61f386d885930234743827787660f6c74380d906de208c382839f046e16243458373109a1c9406e90ed21e6063434b86cf0d921d4404284a7119109b638185671f210836382842883eb1fdc12d419d89561752077c5e7222502be2c2864e811b0f6c465858304ee022c01380af0c6203bc248826d086e197c7bc856b1e1a449c04685b681df09dc1068e8707660ec404589c303ea009c2c4868b01de003c4228da100ca45cc7429183255d03be013851915de01e41648e49098645ea057c5890e7a3a1c13b808b0e6e09dc10680ef1d0e18c4057826d0766306a057c277041a03bc74383b303ea02ba077c0ef1cfd02be318819d0a3223f42c980791026392c84180af0eb62b22319c5bf0c65083613b808b041a232e46c89d6841b09dc3188e8707660834472826c841b09dc3188e87076623fc480820d1d0e0ecc13b8901037616240c688cb065223dc57249019da2039c71948ff9c96039c77248fd95861d5453048fb83623692478c09b000248b213bc2770b1223c247cc68b033d23c61ed818d0ad21a2c255802724c5221e255800924dd09de13b8589031a41a445c469b91ee4d2464f818c84ef1624443827700ea1a6a443c8db0b1222641ed84a7037623c439e88f922ea159c0138f9107ce10fc21e8c0f110e030a47cc00d11e523de09a88f291e3161432788f303b623c244cc3db11b6226247ac36704760c443668208859b06bc16648999f16226220dc4190835085e1898311042e498220dc41b256923ce0c686df8c0605dc09986de91c306c447091e504bd2266674822f1132089a478c22f044e17b47e14897a3460054478488d87f21c02105d0ab112e09620fac88d041607d2478d19b026d23b64028eea91d34d1c71d9341201103f607e8f5691cf195c84e48e59386306a471c06700ba08ba470c1b10451237e11b92af215523768dc82088c7f3e3412b45038b7618fa043c2370a06021c01e8da491b70ecc74348d9804e4caa3d3c1690f4d235681b825e919f18ec61748cd802a44b2212c425185907d60fa8e26888308ec0108441013d232e0dd8177059107e671381f91c95232624882c8918f0fa48c148c595921d54533484f84ae17cc42748c38a0647622f9c25b0be6095a45fcded100a371477548bb9fc207dc72a48b78b060f6c45b802706e51a662a2869906e5027e0108603013d22e61ed8160860f04cc11c8306916f1a6428383e921d922d6151810f242d1a0620183f71c7907ee34081fa887710ec1e348af822e25ba455c06d2389228e1468295159122763698312913317b43144897808645da449c48109d910ee0b48fb6816f10ec05b8020912308ec12d40238e0a08dc011487f90fe3362446ce3303ee3f32443c71b05e1220e0a2900890ff059c2b680bf086e331243ec7f7215520e619a8329107121de1468a7a90e304d409980208ea3195c3a8483986622dca408c32915b5188e0b384ab0ad2188a403d3092322091a18bc2a7062d195e32e8657041110ee21d8020900b)))) (q (q (ReplayFast.packedGroup 6 0x2ae099811901b6003c24a851914e2164c055881503ea1e2455583c309e504ce4d481198232036c00780750aa215d424a859106de16da08cc0db0b12064c2ba800f0aa20b9c40a90870b6e4c2c30440db81b619dc32a40db82323a1c5568075001e205408c81331d8215cc84388130f1e15442e1851914e24c1c1488a8d01b6299a099c1191351036e19e81d50e4204cc13683c701b6089c0dc81b5021509b60ea862d061e1dc208cc589032616bc2ba800f1d8216dc03a800f023215d41368684861f1414687426d82ce0e7c24a8575102a1fb440990830aa22cec055829116060cf40ea830f077e1b54320864304d9190696786410d56082407491328d0b1254007866b96761f4c600411982c216242ba800f0e7a16dc409878f25c219b48418ad5019a01d42c4913d02320f6c23a808b0d1d16be76081610cd50c3e0ea92f1061e048c2d787c88cd72054843800f0c11114e1d1917284db09b422940ad930e02b44cd46558caa15cc556417386f21a140b993290f0e05343354685a1020de40b98153265116de409881521061e248a385b68cef15d432ac55105cd194635192bc886b1bec404426d886a09b2327c64b18011926533829114e10506192814080eb01d43248b60878715bc1e1463f8c7e15bc5f7464980ea281c0078287165d18fe5f783c317e118e64fd8a1e8c472cfc6098a3680eb01d4248c3db092101d603a86230c7e18e40558b6d03eb15440fa46398c7e188c03a863913bd18fe311800f161d188e03a8623050e188c00785510eaa29c2311c623142a18e63e583588c47003c4e64609942a0d644e645f58156286a2e1caab06b229c22b3c585114d14ce2a8932f0f51138e5578809150511b6236826904ce3b22220c359160101d628c800f088201d450b846f16dd01d61ed84910b12129c38185670956058403a425b8a6e26a203ac5730b2620543c4800f0aa2031c271853300ea0e6487c92b704d2498c73941618e0610f421f856702ce05841f383e90e36096a2dbc7a914162c8229fc3310e8514de1438a708a67265450589cc89e729c45058a2289c7277451c9303161d11be1438b3a88db3f7c1328ee8888322947434239828a283204fc239013d05ce2aa817284ef0ecc10041d18a8609da0e2c1c503a102de27980b6887b059c916435186a24b4a203c37f1169010e02187e28793138c06541ef8e1607ba185c36711790c061808eaa860f003c1b042f1882249c2164c2370c590b1662583c8854b0e3432842778a6e33220f1c3c703c509d6194853e84df043c8f4425b90d20bc20fac7d306b2192c297885c83a32d541438b24838b23ac1498b0e82e3036c937410b838a011c02181fe81b700e432a40b7a312081a043c229225e08ba007c5891d0e003c1cf81f5076a021c11b863f073e08dc05b40879d0e003c0fa8589010e1a2c1cf82370bc616dc1da915501b603742f288c2810f3a1c00781f50b121a2c1cf83b5046e096c06d80dd031a021c1628ef9156205c401340879d0e003c0fa8589031a033486d868b073e0ed411b808706861a5c34c83c724fe074408591b908da218c1cd8e89245e142445b425b83ea003c743858908de096c086923884b707d40078e87046e0e7c1da85890d1611bc8be86850686084c60f910d031a22fc0bc81771f923eea123c51f238907d6743800f0b1207d439b8274842f002c164931e83eb003c2c48e8704ee1cf20eec9df25d227420edc99f25d226aa0e8c9ad1432144c4f4410b935628644c489f0817326b499789f281072c4c82f400f801e270c00780830b121a2c08583db017106ce4f7932f1351042e043800f137502e604580270192162424884a71175002603180088107003c4e180b88013002404140b99d0e0ecc0078087137602e460d810b184902e61ed8630801f021c05c8e87001e06cc99291550a3227bc9838a1681733a1c007858301720e8424587308367188c05cc3db0171058638482a48173236405c410d8bea063205cc58901720634834816081bf14cc26d40b98b120634253800f01723dfc583865b0d52081c3cf40b9801e021c28c85891d0e063424884a722aa49fc72a89a9017205dc7938143021a0e5c12340b98ad241a40be83e9080d003e2c488f9001d026e4c6810f13a1003e743858901720e7419e81db0136003c0ee806704de3a148c188dd193a17cc2f1918d0fee02bc39e400f801e017406f88dd193a23c40c6400f877e003c113822f000206cc31281d104121cf421e81f5169e45d4916409b83b6009c10b806701be237464e809b0b1248b40c6421783b63a1c05c833d073a162412d805d22d6085c8c185f30daa1b4c0fa873c84b7009c0ed8e8701720cf41ce8589044e08bc0d990b9061e0c4c1b4931d031a026c91641db87b6076a10bc771062623ec8a841db860e3a1c05c833d073a162410b81dd03b6085412d8441225a0c2c46a4441a25a097c32d873c84b70c1c10b80b90da6076c743833d073a096c188836711f6021212dc5890d35085e2c484a7060e3a1c05c833d073a085c0d9803d077e1e7c12d86d50b850efe36691da84b702e4743833d0b12085c0d981d1060e1a2431c823b04b60fa489641d18b06193c36581d0842f160c253833d0452085c22086d5217219dc1df44418ee20c4c47b8256842f0e7468c8216860f0f6c183430b84ae) (ReplayFast.packedGroup 6 0x8e611c819486b72a7c98a8bc884db2e0498a81f48473293c20b406780862fc411c8067008601d423f8baf0267143c2b983950d8e04cc294875e80cf09b426580430472019c23881dd092909b611c807508fd019e1ad82390996010c03a85890e8a032c0338555077e291a033c2d300ce4334136435b8472010c03a8bc7104a292a11cc23900863cfc54f423988a6010c1ad8a9f149a155411c435b808615cc03a8801153a0d6c5254417808601d417a8bef00860b4c40a8789149a304c20b8b928997010c26584e38aa62fba265c04309c601d40098a4f0086132c271c239153d132e5278573008601d45258a9d02e60d6c5e344bf87261b0c3b144959e7e177c53f44719e7e2a42099c88f025a13ca033c06717220dd4099445380ea004a220c3dd176110ae1ee8aa08787146423843bf8bbe28ea136c26d148d0d6e1cd8519260e27ec3af90a717560d6c5c8430f821e2cca17ec12d02562a12173c77f015508be1468a1480871fd402141c5838a23ba086c33b15c502e603a82f4813701c41174043813616240c980430b1204342a8807505ea143c24a85710b1a205484380b90086170c2a8850f092a15c42c68815210e204c8418c6502560c3c86d83b3102e1dfc40a90871026420c2db81b305ce0a4422042e7859a2aea05cc04301720a662c4810d86aa063205cc043053202e491e80d88173010c76080750532059c2a883070a1e12542b8858d102e1dfc2c4811d190a0b9c09d8017025a02ac19488c5067e02e408642e7854e0ce44298dd2859b01dc78042999d82059c02183a10e0a01d414c82370d410a661668aab0aa20c1c28784950ae2163440a908705310b362a883070a1e12542b8858d102e1dfc40a90871026420c632812b182e0b342718b44859b4ba45a14299a5d22a020eec2a7023a32147d1833b0e5506ce1d0871f21c9026e04d8ec113ee010c03a8a0f06aa15442b8850f0b1e20548438608817305747a78f4d00e210ac14d409b813602e428785510365076e2c381a08137010c38285890136076c1678b0b212d076e05c89a90aa2066c4ee409b8086154403a809b1d8227dc38281d3141e03342b8850f0b1e204c40a9083210e305c1aa81da813701d404d8ec1141e0a64021855103b90a6619889e28137154403a809b0532283c4ea819b13450a66021855100ea283c0eec50f0ae2163c40a908706aa076c0cd81dc813701d42a88a0f0ae2143c2c788170efe20543c4809b130e304c4cf409b8336026c1df42558c22040211ec23d08a507863de8768817301d4507408f8d661f5a033c50f0d7e132a021ce8700ce010c2a880751d82004c2878571142e12542c688170efe023c0f080b916060f0c19f8fa6808701d47608013142e023c05c855117420f0c2a8850f092a15c42c685911606205c3bf8331067a143c556829902560efc0ea815d021201c40ff8043044d0786148807714ea0cdc0dac12b02b902e62b884950cd5023e03a8ec10aa202e404781b504aa004c2878589097e0cfc0f0810c84ab06d403a80130a1e162439e810d097d06d603a80130b120b3c0da873d05fa0ce40f0c2cd04a906d61678589021a0bf2047c0b900ea3b04009808f0aa215c4287858f102e1dfc0558bbf059e06d205cc0751d82004c04785510172078436d813b0a662a0c5478331025a0b9a299c5710a1e163c40b877f1026420c095932f182e138c5be41e18e06004c2a8850f0ae2163c2c888170efe204c84181e1155a143c632812b182e03341648b4709c70cc4073815c83c315c4287858f1026420c53481e105f902e62a8850f0ae2163c40a908702da02e429984e28b23205c3bf8077066e05740958aac897f29a49978ae685fb2b2c0cd8a68815704b405540b98a1e15c42c78815210e205c3bf80b905fa204c84184e318ca305c06682c916e20f745a342fd95b20f7458241e183c2305a05cc077066e057409584e2811f154403a8ec10026143c05c808f14321c0c17e408f8aa20f7404789e885fb15c4287858f1026420c4d6819b182e27840f0c0cd03a506d61458b6e811f143c4d680b903360b3c4f040679d82164417e806700ea004c25f88130f1e223c2a88239151a01d40098551047212fc409878f1b8229ec2b9839d101e19b432481b503aa325413c827b047a460404781fe80cf01d42c882fd002612fc409878f111e154411c8a8d0e06004c0b3839d0b5e08dc0e981ed0f8a0ab4407866d18fe019c0f0860310f916be11c8dc114f50b360bb82cc8b2301d42a88013047226a2279c6c725910bf617e8075002615442b9850f0b1e205484382390b850bf603a80130aa215cc287858f10261e3c44782390b121cf46e08a7b002e439411b81670d7e203c3368c7f04220bf46ee4491a2fa31fc10581e10fed095612a810c87872efc5fc881b15590efe287915a861f2c3c1ac8b6c85cf1b0c7b983b31ea90a66556819b16dd08e61cd87dc83370e5c3ee40758b1201d40c9417386f215542ba838d02e6163c0cd8239214d09b66098b8084c3155499740ab80ee0c940ae407581562a7c13080ab00ea3b045f8863f0a32154c997836f175d09860558a9f1d82124400780ab165e25742b9807504c20e140b08bee83eb287c6098a7e837318e453f41b5867a1c82099c573071e0a6208cc33f21c902ae2c480ab0325036e538864b1555)) (q (ReplayFast.packedGroup 6 0x420c3bf826d0ffa13cc580429989d6285206ec23707421c142c3872510461a1c06e8c7f0f4217543c9888524d2197465b409587ba2aaa007c299001e02540358b9f0aa6279c2e08a80801f138c274800f07ba0bd2274c00f05ea165401a8a5916da2aac1cb8cd90662042435244e38e0a138c27984e889ff143c15444f382ce00d41ee80c9002513ae28989a8887b10f400944e996722db41438a1489c7138c2738759146a0a1c51c44e78eb22652271cb3914b22aac50a85750c890c0e181889a8997204c40a90830f12313c3d49305164106d628781b4897f143c3a88571092e142c2c6405f80be04e2021c043153d12667a08618860720c418143c58a120f120fac16903e901ae15a806a870b15ec1c2401f803e17f224ac569100d0d9e0b388be86070d9c1814471a53a04fa21dca2313522ab424b85732601106e2f786b687bf190c0a741a98c86002c0d4427d90da0f1c13e431b8bea3f94536423d895639d206cc16b047902d62c48193016a0ad403580b90b1203641d980d902320d840c641df8746077c18b430b830a004a154c19f002502d605a80b8838312bc45740b58a3207042c481930bf60ad40358119031a321405a8d21023a1a2c0cf813b055200841ef8525011613320e0c589031a0ad40358193073e1a2c23583b303821cf464280b51a42161c343910f095e008427f882d0615070664280b51a4204747a886b30cb208b47d1865308d20b7c26c928905560c6c0e0852504b6238a1f2c583086e10ea00fc01f10a10d8611b861486930a4c55d408d811a3af207ec0fd0929085610a82d884b71894313820880eb207c709406b80ea3a1c035809483371c142c3925680d7143c2c4825b072e04ac0cd85290ec61ae41a4839d054e0ce40358f41258a1acc356886f06c10d2612d819b0aa602e426f858907ca032c39b841b115a0d2220dc3970ec21e64435819b0aaa137c23881d314890f960e98bbc86c31cf42fd43499a42047464280cb1ea21acc32c83b308d20b7c0e084d90836149212dc25b017230dc760406b82120e5c2b884df033604ac29485d90ec60c6435c928300d64462021c443008501d61b080751d8102565a18e8701723b0404a8a7b0b12146408e81850b16074c5a885d30d3a0d242a98b6c869315d42c787dd102a0d24843870f16d9074e095851903a502562c4818d1a42059c38185890d663d440658659045a321408e86530762025423480b5156232b426c820907ca14920c0c5c521f9053e21b818081fb03f40a781491e11125670b8e3b028a382a229c50d08a51246013901288e31ea44478a5288a71afc3af44418072465203ac18500e910ae064847e8063145c01844178d461bdc424884b0ff6421c273440f886e159488e90bf24510efe1df83c5878a1a0411c43c587e20ff41ff8e40877f3b2c724439580920f621c3c06d02710df60a18f2481bf3ae406f435b8c2208221abc65b0d5e4b3a04dc10f02b605cc04d877a86ab451c26e934d0f2a1b943dc8406868718741144325866a0df2085c56f20e2042a18dc3670556103a187c2a119a10b9e2ae84d6858f0e1c24c42b38da2222a0f9c04f25b617bc39d85610e060e7c11b90e5042e07b40f98189058e1fdc4368c7f0922076415980112362237a15fc4750a010ade36087ee84c31c0c4139126849f196c2f4871c8473406c81e83f91c9507fe240910883eb08dc1d185f683cb1c141ab80ae83c31b4c41b41b98d3a14aa0d9c167004506561648697078d063e091883682e70c3c60940b9806a3a1a04dc529211d00d604d81f50069026e0218bef0172162403a858b0136005c287855305a6204c3fd812d0ae21b0c274409b832a00d42c480750b1602e40218ec102da1ea40d9850f02e606cc28782d3031e204c40b833f0f7a1dfc3ab86c30652068c560815d038e187404d41738a5212fc5e5403582e601d40dc80130a1e05b405c80670086162401a87a917260a8c0f08bc8806b15bc00987050e6e0afc09d81b31efe3dac29284c9098a0fbc0ff8f091eba079401a83c51e8e1f843a982391eae0adc3b2832516ed08e67bf85ef02ce0d0c0f5870104860314127863d0cc905ce03a81b9002602e40218172831f143c99782d3134e298c173881682e7143c0b9818f0bba11020f0c38b063607843e641d3897e14a499741b9817201d402181d30ae2143c0dc826104724d344fd8a3e84c32ddc1308a3a8473043c2ee8a3e83a70e5452541b3825a04ac544417396ee29fc3fc8b9481733a1c0e9817303ba010c54f804300ce05cc0e98339017208e440990830ec20e5c2b881671ba62d840d9830a8473138c16941d39d0e074c0b9835500cd074e0b98067008601d40e982f5047201d4021806702e60bd40e982d31026420c1ad41d385ea138c16988170efe205484388132106143c2b88705031e04ac3ee819b182e0d2406681d316c628241668af704db0cf40d941d38e220f7430081d3167d08e62a98bcb16121f6c5ca418f885629fa0b9c2390b1205cc0c781f59aae019a0b9c23900ce010c03a81731496287c51d87db148e07d42a784ea83eb28ec3ed8a470e6e066c86d8a3682e7010c03a855503ea05cc1698813102a420c3c48c1304d905ce5e38173153907d62aa823900ce010c03a8737072a0b4c40a878903ea066c86d8622872b2a742ba89fb1721) (q (ReplayFast.packedGroup 6 0x3a4c0a98ea087bb4bf48a042838a2a0a0a1e2c5bb21150f0e2af8f0c80eb0f0c03a815502a6380a1e1ce0d1e9e054478143bf9676193c5f840db81b62a7a1ccc1a725b60c1a017c169005e0f1a096c12b025a2a32017c00b0c86059c006802f070a28c44e5408d811a4ccc61f4385805e32741b6800b0c8631221c1c36b00020b5a1a1c52725650b4e14382c8844f2a040cec089044e062a044c9e705a606745d0873921b62d0c044828b15ad02260ce8ba105a61ce486d8b4301a60e5c1d09155076a2dec18c812902fe1e5c111877f1d762e2a007c00f01110a5e0078296834b003c0d242ed801e0bb218fc00f19b90c2e0078840860f003c5084303801e2ff217ec00f15510bee0078bce85a7003c5ce42c9801e2cda15dc00f15f90aa60078aec8533003c5b4427d801e2fb2136c00f14ad098e0078bba84c3003c5f1424b801e2ffa11cc00f17c108be00789fc8453003c5ad419d801e089c51e8b9d0452042411787950f2e1e243f6877f04722e7c39d92db0446190c5c5819d00f2146c5cd824b02560e740ae832916f508e60078227147a2e7462b82388497003c114822f0f2e1dfc3ca87ed044e28f40848b9d0e764b6c1118643171601e40ce8b9b0256437c0ae419d801e2e7428e83710ede06742478b93077a02a4228422f801e2e742ae81090afe311c7a98d731736048c0a1814716f61474255883721120f6c26a86d5110e464461382608453089c51e822904961e1c841822e8497003c5ce87d901462e7c5c9873b05e62c5c11fc383063d08be0078b9d0aba089c51e8c471736147411f837121120f6c3178b8b110e271403c8c0a845315ec1138a3d04521e1c3c590830efe311c6b98d2917362dec5a183db227a2e2c56b833708c508a60078b9d0fb2028c5cf8b930e76013c264876e844f003c5ce824b13ce08bc5d0828d168608a4113424b83122e0a117c00f173a06245c1822f0c562d0c14689e6845f003c5ce818917062e7c1bd822f066a342c9948b9b0fa23e643bf837116f6279c0948ebb09462e2a11fc00f173a1ce45d0873b001e2e7c5ce818f873615ec1c488670f2a262c0c186b9031d08e64588b92845f003c5c18b9d13ce08bc5d08735173e0dec19a8d0b11a62e6c3e787d10aba0e243bf8a3d02ce07945bd81291d760f6c5c5422f844e2e0c4f3828d168608a614a829315ae340c58b422793122dea104c52309b1081610282031859074e164848b239506d6198809a830b1b3c341414f8bce4942089c7070e120822085c2fb220d02e624184ec8107020c589900b0dda41ca05ac3bf078a02d411c83f5204d02d620092a480d7240407580f31bed019e11789de80af003c1314047801e3502021c57f0a9900c6089800f9d82010c007806702ce0aa405a80311e7e2a02021c031016a003c5d040318fea00c4021806a8063003c033816709fe01ac007806702ce00c405c80168063003c0338167033e00c4007806700d6004c0238f3f155601ac35f8031001e019c7438a71029e02d40858185091e125c54c8437047e14f402b829114cd061619880310b260a4440b8a670eae0cf40ea83430df1053e007806702ce067c00989a91e7e01aa099c4a909c902e609982a880d701ac007806702ce09b405c83810aa6003c033850f05a6205440b90870efe1c3c3888643155a04ac0a78be700f212fc15d81588173067c0f7406b84da003c03580b9091e125c6008be7155a0f6c00981d3002e003c0188067089e2cec05a810b086e08fc29e805705222c0a05cc2fd0a1e164c40b877f1026420c0078331036a2ab2035c00f17a5015e19e81d5044e08a421886ea808f0e8c0b382370bc6336405f82570be6000402387a704f9010e2a98573078500c600780310172010c0c28aab00ae288c0358a810b2a0c1c5528a7107b610ec54c40578aa6110c0078aad14f60e644688167033e01ac5528a8105a6143c1c08815103216643af8057210e1dd4338866f0d8a190c387814f0d4e2a6438c849700f220cc2e6824b0c990616018800f155a02e453d8399030a288c2aa8537001e2ab42298306830b00c405c8a7b0086113c29b40438062010a05cc9a9006302e414c8031030a245479f830716ca2c3c1818b6d070a125c1ed8b5c860715d43818b65086e0f6c21e8b5d0eba28e217ec30b01710616018800f16dd00c605c83030aaa154c1ee803105ea061452c403187ba02e414c875b0f3221ac01883030aaa034c3da86b925c219b484188130e0614642c9848f092e10dc21e8a531492147c17e43dd85321d6c3cc886b00620e5c95843038b820a6217ec583033e3ed4455932080630a643ad9083102602e400782fd0aaa296c0188be70e4e11ba17ec00f137e1d5424b8be707b6143c5fc42998172162414c868b033e283a14ccf3f04db003c50b41c98d0e0e9c6b740dd90461a1c1814095852629c201ac2fd08fd003e743800f1ede00d404a80dd0aa602d40078a810a3215d420e932f1026205c5bd90830efe09b456b82cd02560dbc17a40dd816a2e7a04ac0b513cd00d60078f6f012a003c06e8034836b305c07381b4812b3b0400787050532025417a81c90aea208c1b786b909ba005a0e4c4f31555025601a856d02ce003c287809505a6164c0188553091e2f940e48687033602ec3cd4095812a04ac2878571001e1c1440988170996) (ReplayFast.packedGroup 6 0xcc415a83a902ee011c74a80ed01c603c471c8ed72002017401d8085243210bc80280830a2a1b4c0f74047899e04241d4830302ce0bf4047800f02ae032428a81e503dd00c617683a9044e0cc4181846b0e7a1d6413681670ad20bf404780310176069418582bb0aae202442a908302de305c0f78585015e12ac2a68477090a0f6c0238ed082df033406982710531032618182270d460cc40b790050eb209b40bb808f019203b407180f11c723b5c800805d243105be113833109a213247fb830302121a8c1c0875904da05dc08d808f019203b4071815f1c6a3b4c3be805d0f72021416183ef1811032674a84c91d2102ee113808f05fa1cf4235833102ce0c0c06482f50af204ac28a84170d72208c14c83970d4a042466c82d28063023c02b87470062089c181875904da1a8c198817d07663c640b782c910f63c5c18f8249017609fc785416f811e00c4113833100ae0c0c3ac826d0e8e05bc3be846304720bf41d486a319b20c2c2ab90bd06a61a941ed81ee82df089c35183810f72421c16188090e1a09240b741a5811e00c41138109021e09b40d98303034a1df48438291101205be164855719b205ba0d9c08f0e6e0a5417d41a5811e00c4113810f04da059c2b483030e8e0ea41d082fd034a1ff4095812903de079413141a58606089c087826d02ce15a4084851b0a2a08e40f784950b0a12ac228873282af023c0188227065e01dc0f581a505d2055c2848515024604a40f7856704c5069601882270d460e043bd877d21061ee484382c1034a20241508527036634a414c44d78b7e337a0c0c181247d132e0898cbe834b089c0d282c2897f0c0c39c8c008087157c21b80428093012441744998c0a4692024c7b30092422216bc33f05ad125e2ae8f9088df44b48914453850e2caa227cf6b11063ca221dcf1b028e3d5a210c22707c300c4047437f8676108212ed1d504b90d0e7b68e6502863cb2199cf4d0ffe38ca13ec335102109be16e82a70689093e2b0824e83c3148c88341b9953e06d45f881b913122eba0dcc27d03722f2454f826f17de05bc0da8bf1089a0782137c27d03722f241db816f84fa06e45e4816f153e04ac5f58129175e09bc5f7808f060f15ac0a0426f83722f2413e826f044d05be0dc8bc9044e05bc13e873b17de09be0c48759149905be11381b517e206e45e4827d03122a7c0478a4d073615ec7a9810f06fe09bc3ca879717de1e243bf8561009e434c0b780a70d522cbc3fb833108c61a945eb83e117d50a3e19886a4836b09f40dc8bc90312293430786b90b9e2fbc54f828f044e44443c387bd0dd22ebc1288beb0af204ac0da428f811e06e45e4827d051e11745b0428f83722f241d0830b05160ed419f8af48373023c1478a9f060e2fc40dc8beb011e1f6c6a98227175e0eec14a8af4860f09f41d3801d17de0dec0dc8beb1a162a7a0dcd25f149a09f41838bf1153e0c9c5b083a7003a0cd45f788d30f9a1ef41b78823175e1ae409486e9068606e41134327851a023a183ca9f011e0a344c48b61175e0a541498af51a062cba147c28d16c107860c48a4c81370cd435f809a811f023c4d4409b871e4cea047c08f03c2283c04d87db13ed06d628a81b483c307844fb809b811e026c50a83070312139a128c7391f310786183857d01362854047838d065609444f7916d0f9a12ac28e8a33142e1b4c41b812303c10946047809b142a0cac09481e18d460d0a04dc09b03160c1c1478a0f0afa026c4fb808f095614740f08251142d07861478a0f060e026c4fb87350c560c9c67e89dd0d520784475428f813627dc3ed808e8137023c18385cf142e15ec1478a0f02560cc435f85150312026c4ca428f811e0c1c39d856121a6190c2e78a170ee627bc142c00b02831cec1b8804f0d521474255857d0ac2434c381854d04421b5423c8506811f023c4f781411312285a047c2270282285c04789f7060e0a141db8306850b2854226846e811f050450b857b060e113c4ca8379011e26ec1998187054a1ae435f8123106e283a047c285139a089c0a08a17089e265415b89ef054e10ec0478a14850b050450b844f132a0adc4f78227051e26ec1dd828513b9113e227822708a60c1c0a08a171e7e283c2be833511a61f34255851d1465113e18382270282285c79f849683c30c1c39a81fb0fed0506227869d044e0c1c0a08995031227dc19a81e10686114e3598a1486870dec46982a506861f3a0f0c307024604a409589ef03c2283a0a0c44f060e1604113845313de497c4fb8739211a183c0a0869113ba1ad433e445388a6089a227c2270932113c4fb4499860e111424c8a14888b15842224499844e0c1c1bd925f132a342c24bc52b141d11be0c4899488a70c1c1d2801d142a113c4fb837b066a207492f8a0f132a12ac05781670ac61146240820c889f26a41838739031226542e78a1508a227741cb814113de3e641538339141e15e409591e9021212620a0c9a9060e183c35c8739074204a422787970f8205044dd833f0769114622e8306889f313c50783070e72173c0c48a15132a04a4194835104461574255851d0d6a27fc26b851b02121b7221dd25f13ee11344f7843b0f3221ac960443b9ae627ba218c9ff16ba0a345e141838af60e6c57f8182816f10dc250857f016e123220ec4a10abe1d2c23244019cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c4c58c4702461ae441b8b868107003c1db8077801e01dc39c8185153203245f340778f0e420c03b808302332a6c86d8b5f02fa2802041ca990f2221840928a491f5e020c03b87872106436c17a8c5916b9020e34e800f00ee11542ae878b0efe0dc412884ab0f6642245d381bf02120ca4094815b0dde36f423b820c80ef2f9c3c88861024a29240c28faf0d3a003c2ae81270f161dfc0648a7d0106147484488870212269403b8119067e050453c828714d501de53083371e6e01dc37286ef1c7639bc73283390c6649ca041c127030a032453e85fb01050326093878721061e2400781251492311c0c780c9170d06165f481270f122e340648a9a828306bc96c4127824e003c3c5877f030a05042e78be70eae013c34e818d0f0e420c6238bda831b0a0c54b41858f22218409290a5149105060928a4917ba145429f812b1535049e3c88861001e049452481270e7642945f24127801e1e2c3dd8127028220f40074141974e0ad40928a49080e1a742ae851d06e212ac02486790b7e16ec41b90f10db1049e00782510afa1e444308787024a292428e876f024e0d7450190a5060e2fa2093c1251492043c4d28a95214a02a454d814102d633341848c7081932624064412581c6007600e8bc281c7062400740c9875e2e9a060c4ab23a90076047801d051a2d7200ec01d005b0a4c047401d9656023c007802d074e00740608a4915322f9406480e3036903261d48167004e336408483250855030654c800f005a0e9c00e808f0752030423f93150f2a42cc5f240c1801e0e9c00e8027019203043e78789071231b409240c186f2009c994832306320302092c581030a0e9c00e823717b2157c3438823108e1b2447383e48193003c411836f0d722e9c19187cd0f9e1ef41c486e91719030644a8ba6805b2f9c01680c1165500b6149802c818303045f28127005a0634064829515a103260928a490a6203220c6c125149206340ce8d7b174d06760c68125149216e43e6878f111e03220c6c127044d04961c7800f07520bdc3e687cf0f1e04920c3c33b05a1049e54c8375024e003a016c0c1001e28041bd802d134a049e1c7916d0f9a1e3c19583a90af61f6c4c5818d054900b64f280c11402222409384df134a032419a802d1491049e0608a0106f60ea40c340c18752049c5eb80c11531061e04d847e824f049c524800f13fe2a6415b828d174e2d740fe87cd052a463c57783bb044d049e093800e82df128420e91f507ba211a093c4732151032615a82970ac6059c01383a908fe15f408e851d095606aa041c08302761b6c4328f72815f3ccc79a86e31e59024679f8b8681130224060800f019215f4255851d14661e1c09340898182003c0448a010192063c0484089801e15ec0448d290f3221ac991816f0a3a0bd2044c187165603042218b5d17ca0e7c11b85570772085c01380af212e02220b7c57b001e030422180af019215f42558a330f0e049c42a8f3f0aba34a43ca8be502de155c404822714920ce416a8d76824f1cec065818914921564609819c81933cfc5ed40c1815e003c0c381930f9a0304064918f178503260c987870192271c4f289f5051226dc1bf8109023a1d2452440c981a61ed435c86bf08fe15f428e88ab051a2dfc591818b0dbe3212060c0c101922d4a060c00f030e064c3c380270182049c0d28b7f164626cc84b41a5804e0a54636822714920eec0b39097156d049e17089c713ca049c4fa40c1801e064c3e680c1231e27d2060c00f030e064c3e6918f1646003c2ae81930f0e03045248167004e3cfc23f84ab0afa153428e82b5046e340c83487411b1607420c9c57b0736420c3c78f530e464c8c0c6c1230d7220dc23f4187830e219c3ca818d0af608bc6948229258214e45d381d5032506360c387951ea6048c433857b07364c8c39192e10d721b043368837174e11fc5078d2916b20a444508aea830f06343c48a0b1492421c1ac81a50f3221ac9918186834b0984500818905262f120c6c18d210e0d645f2418d8f12282c0c68a4883270a44154418d988e061e0b0801282fb034c1cb8c6502fe0bd40948f99174d05be5ed838917c9049e5d38027212e059c92f8a48824b0e24958847e81230624524402d86f60e3c1d587cd0f1e4b842bd908318c20a943e790870f121f645028faf090e176c34f802d030e049c09280910d7a18d437f41638a6a4cda0abc57d0cc502b618d80ad134d038e2ab832d044e003c1c683a9066a178421c847f1492158c642811d0a3a08f2064c3a9086102ee2bc812b0a2a0cc420b40af93122e9a04dc577013502769a883d88107020c5d28bde81071afc3618ba880bb09d4187876880af02741b94047a18a101a007c00f04c60bf4094839302c6011c210831d05460bb4041824b07421cdc18186fd0702015c3e1826b0466323414c405788420bb4023808304961cdc181805d04da0ad442a88090176015a041c00f04c6262417e405d801e098c17e805d1312092a02ec2ed008e1084087800f04c60c74151873707220c0a023c0470532108417d8375001e098c1c5916d0f9a1ef417e83210dd2359c1254047864e0bea007c193008e003a02bc5570371011e047805705fa1cdc1258f3f075a05840c640318662089a007c3e1044e003c1d982ec801f0ad401883030eb209b4047800f0d46) (ReplayFast.packedGroup 6 0x62422182f3802a06ce3d9911a8033110c2f685eb0bce17a40c480c708e24a2c03c81b3139e00644e042e980f2023a16ec22f0aae1a8c21a42db8c4e0b6c119c1b90466023a16dc5e70bd6123c78842d5821608a473585a91cb1068e35981a284df09bc1a342d39b06073c6ce42d1859238ec80181cf24124032166c2d1059a08a41098e3685a33fd4719823d1ffd0b3671881cf1ff10b2671d8ffb0452400a163cf6104523d6a162c33700f60572161c2c3205207bc81742c3847a08fc82e405780ae1532160c229040640a201bc13f0a8200dc71e429185221f9212ac2550e5d027620684c7013a0fb215dd03f1dde3d8a15bd061039e411a15ac2b5205a411c1148e5e856b0ad481282031c8d0ad6085823f1ca90aae2d98fad0f6d0aa60fe807902b90a9694f853a8547009c84b42a182ee012a05cc0b911510a6e549829514cd05e60bc8e108533399411c8e46830b228c0c242918d861afc5df427184e20a541488b2484e30d24574410383fa040a0cbc271108d02c60cb860500b218d43d587b101623e4a14bc06323b10a3e2be9012819300fc1ec85bb01910a2e223844b1c990a2679f82f4850b325497e841e85072c3493a817b21a909fe28a82cc84fb184c98742718bd63f0a136c69106b509ae0da8afa84ab095439842638fee097a130d0310216417a12dc1b514cd06165748185011d0076204801c8497101400e423f87f2007211ec3fb003908e61fb801c8467124c00e422f8a360072114c3f50039084e1f9801c841b0f0400e420387fe00720fec511003907be201801c838f0ff400e41bf8c3e00720dac621003903761b480dc8367190c1cc41ab8b9e126a03ec11300f9016602c8498834b0f2400741a3888a003a0bec113193505ce2f58394824f3254333410f88fe173c17a410b87e2007207fc0ff0665011e08783930252011c2938354808f0cc402381730dca104a081c3ad21a60bd2052c237073e0dca03cc0790039000e001808e80eb1574007404b80ea05f2001c0010096312c085840b0006084c2fc861b00fa01bc09380a5020606940354103814a049c05080010096312c085840b081a000c10985f90c3601f419980f30355029609380010096312c085840b081a000c10985f90c3601f416281a3020603fc52f815302aa029470341a3824e00040258c4b0216102c2068003042617e430d807d058a040c52f8153029a05540c680a502f303ac6f840a582ee02941e6829b018d040e08181278002012c625810b0816103400182130bf2186c03e81bb091203b6076808981124a32076c12701e603b473c4127824e054c0ce41279c0e03c46f041038002012c625810b081a000c10985f90c3601f403781a3012600848bb817910d2040a03ac12700e9068e037804b012600840008c4b0216103400182130bf2186c03e84670346040e093810300e906ae000804b1896042c2058003042617e430d807d00de01ac6f1809300420f340d541038206498a0d5d177095e23b20d2c80b2305068e04983cd06110676949929a8337167c05c418f81720fb20c6ce0701d637ba0c2c29505162d520bfc515066a05720bec0751056051c0a58e048293052c101888d1eb103fe07f8155252d05067af8141028e0544708414584b608c20a0cf231e0a052c70340b5816a10cc00e4137896e498a098c4af11ad049e0a2814d02923822092c13b01f9046625784da81ff39240a68e108197158400740c980c611d424b83ec81470e3437040919826043c5d6408981e603b47474083866e09f203dc07b003901de1d88372803b00740648077001e4b6c32185cf01062a644f28a030ee63cfc5d38285141d01de00780c9009e173c96d873b01062a64354807705e61fdc1f380ca80ef114c00780c90b9e020c54c81251492024403b810f171e02245c2407780ee003c0928a49014608fc5ab81f3164d032e0928a4917ce0e6c0448b8517aa043c14740918192003c2e7873b01062a6403b812514920bcc0658be7073603fc087809081ff0494524823f16220a3c59440cb801e1cec96d86430e0615f41b884590016404a064c077024a2924064911117c903260418b8a811b1dbc007408381062a642fd800f024a292439c808d089a2f9a046c00f0e762f92041ca9900ee003c0928a49174e020c08487d9011a1ce439d80fe811b04945248077010604243ec8ba7001e032c046811914021e5c051877f17b220f43a78bdc811b04945248077010604243ec80cb001e023428e8a0101461dbc5ec408d824a292403b808302121f640658ba715322fa46b9879910d60e4c0938bdc81072a645d38393010602345f380c901960bd4627879910d6049e9588be681932e9c007873b1aa60bd2046c08315322e9c1c9800f0aba01dc0928a492112147425586b3011a03fc2ad8487058e02843ca812902fe003c28e855d174e2a6444380c90b564c4a07fc98917d103264c48a02811b4224046861722b102361b8851d0aba12ac26a857d106e22ac8d18137013a05a422b849081072e9c0078a990e72020c84486b506a1020e2e782f5189e04c43cb87c10c1e1ae439c85810e0a15748e786ad05561a5416e82db09b603fc18c833f220e2c340d1808b0106071c04692128107183c2ae8695263e066a03bc12700ee020c53e407780ee003c2e781270f0e1e3c8418083171e)) (q (ReplayFast.packedGroup 6 0x8dc90780fa81bb003c2b18991016607d40b382370746178c1ab81c301ba03ee0f1826281bb096400780b301c60d1c18981f5046e0e8c986860300c6003c98682a10b52185c1b340b3801e03ec07181d305960d1c98680b30ac6482c0b3824d01ba21c444e40dd801e03ec986816701c6158c90580b303a60d1c165824d00460994133804b1e5e0372133c777001d09961568386849b08dc1d185e30e7e35841b982ad04ca093460387c8849b0e8c18980fd0dae3cbc1264265801e3c6c4388f5701fa051c0458521089d09763b3827884b3038c90740fb83a6046c07d424fa1ea003a126c611050103ee07d80bf11bd03ee071834702ce08dc1d185e3241e03ec189830d055a227c0078611049e097c86192770499093e00786111f9249442f8824d8f66386c86d86d681f7003c3e380e305960d1c127863101f6169c26382cc81f703ec071920f046e0932127c00f01f6038c90782370a4609361c3800f0ac6059c2be84ab0e820972003c631000e18a2124d11b001a44d2122c6b504d9090e4b8822e8437039c0798eac83ff1a5c0eb8020839b1cec00741cba57e434c3fb86910961019e033828d16d907160b58169004106ce82590210472410a0d6c271011d069e0f7823f2069064614c8e5e831318c400390b882ef05dc0c48d8703de308a0c4c203038e30aa0bbc2d3184d055e28a8f6a82930edc00741398d7e26f2097c393082903fe094822f24f503de4d8822f1ef503be89684f681d318c40038fc280a3157429184c7096a1314943403790b20aaa015c457097900a600a91b10271001e2f3803700a200a40158007001e169c80886f320c90146014802b0bd2003c31385a7045e41aa01bc029005601442f385e90c4e17ac2f6800708fa11ec01b885901631ecc007403783d609ec12280e9006e3e1c7f982b904922c3c2a38226806f00dc077860500b202c40e68fad05ca3bfa077d07b1dfa1b9c0e5907d05c63eb47b840378f561eb4881883f08be00dc7e540e99fae3b8481d803710860162058c60500b2489475940518c4e009c014802b000e17b42f585e71ff640446af8f9703d6117c3ce883b00a2087471d823f201211d442c9353001d01467e9803708f64052014c02b000e0b6c80185ed000e0b6c01585e920b617ac81285e720ae01441e18717027e03a4014860101621fcc74f40e98bd2179c0038547006102c6014885e80a30bb4015c00f0b52003c2d586270bd217ac16d8007001e16ec3d98ea7261e03fa014c44b049a2cba00cc5a72011001e2f38225000e00a4015801901ce01447354019805600a4003821b0bce11ec00c826904ca3fb200cc00708fa086c23d827b01620c642f486270c3a03a42218019094e0cfc02789d105ba277a074c00f108e2762015c0070082001c028802b005202c4003821b044a17b40f58e2f1c46117c3ce87d500b211ec736402b816217b4313823f1f7a00a431380b1047e086c0738fe7000e0924015847b20cd00a6058800708fa189c074823f0052014477a40298c4e001c07780e904363eac23e85ed0ba201442d385251d8e3b3475984f5049200a477f40ef88fa179c0288efa81d302c4003847d043608942f685e703d637d46f98dfd08be1e7441d847b006e37fa058c00708fa01442f582251c8e023c0738ee080a30ecc2d580510e8d01562d5800e8083169c00740378c6a099c3028674800f015402082db044a17ac7d580071c7a3c740a18f58800f0154020850905b6179c31385bb0162001c1be82ba800f0b6c2f682250bd600dc09f85d103d611843d287df000e0f2a058c055008217b416d8225027e179c2f48e4d1ca2381c12482bd035a001e003800e80ab17b416d82250bd600dc09f821b0bce189c2df81eb00aa08bc7244055816208fc7ec903f08c21e743ea80552082122c77181cb02ca0b84303904522f20ad2058d019203a38f47ea846104921e743ea8055203e122c76e81650c0e408c7d681488083130c2f585e71e1a189c05c80270162010205cc4f123f502c62f685e70bd20db42b5800b0e3a09640d340418bda0b6c11285eb006e04fc10d83190bce189c0f580b901621234236843f01d2010480e8e3d00f21692074cfdd1d92389c07385a480831424084861d008200743c2815e808301e42d28ee720a2015430287ab1f82440c74e812f008205dc3b540b1890212e2028c0e9032100663138443094e001c221821b08fa11ec00c80e9049e031c0284019800e11f410d847b0c4e083422182250bda17ac2f385e90ba207ac00c82f300a309ec07781c4803311d423d847d0b4e09ec0138319045e297400c80791c52396472d8dfb1cba02c470e401993be275421e837b103a2672003c6270886089416d85ed0bd6179c2f481eb027e006400387ab220604bc1218471218206ca00cc4430bd6179c2f480e90e2e093c063928b047e16a422440078c4e08942f580070b3e168c15a40078c4e006410d800700a203da003c1eb0c4e0b6c112821b000e110c11285eb0bd2189c17981118376023a07bc0270afe122c454926309f602e427e81570e7e44c40e288c701dd001e01385ed027e15fc10685e70bd216ec0b681670ac6023c03c8e4d051639447138de508c21e8c3bc800702ee381a003c2bd0222001c07b813d1c22393c0ff930e8033089416d85eb0bd2189c19f801901de) (q (ReplayFast.packedGroup 6 0x70c7864005800a02740068059006602fc0e184371e22039404f8f911152065a072c1c304563c42019c09d006601666d98d710bd62202019c09d00b2039408880050592441c23e847b10b209240f882bb00650446002810388ea0a62072c05900aa40e202cc00d00b240741608195207101660f1800d013a001402c8299000a092403a90490a9a080c25a905c80b3441c006809d090612040728859049241240f8820320ba131426380339f7e3bdc8368fe920de3cac02c882100650396241800d013a03ec072809f813e4122072d135008a0442006c09d000a390c7308c310bd6040c1ec8075001a011488d8deb1f2212ac93184751bfa3934072808e820730c400280bf086e010c25a828f0206396204ec005013a390c618813f1cb2071c72682c31cce0b260f18475224d0b0e09f86ef1cb10aee0f18475097904fe0ca8e6a813b073c04e807b059203ec42c82c3220e131c03a84c5096a01047928143039e07bc0028d8d1fba04fc82982bb24c600cc3098ee70f3a41443ea8c028587001416142c9839e07bc81f805520c90b0e0208d8d045502760e7861d0586010480e403f80c600fc04e422b896a010a0d9c60d038610dc7c29209198d069e0f1807502c10646830902d0426411a0c7d029057a40fa0bbc191034e418411e902c82e301c446581cf0685041e0f1816081ef0b2c1a382cc813b19fc04e40c19c22383c1098e14809301a40c7401180221c54060804900c6140c1f640498182216400887150bde0984083815100aa06540138177016a441c88b92150976449c0069263090201240dd910d04560eb40fe8a5d01ed0306008871504c201540ca817102ee03020b8c151032a221a008c26100aa065400885bb0be202d403180b107d9012642b86690c764bb2008c261020e01540ca8171016a3fbc88b804925ba00440069141091a08cc603814082e308cc02a806302a2009c0d991b3117244b401e81710b7a0b2427d910d264105c60e6817103150b263309251119d06ce1308055032a0bc40d9822f208a1b8c81e42bf80ea221a00cc055003104c609882be818307d406042618c1a001a0e5c4ab057106ce0d98261038e084c815407d84da185c03e40c180ea0302007c1cb001d027604e800e80330064007405180a2003a15ec2d5001d0a0e141800e832f065c00740c98192003a15ccec3001d0a3e147800e85671db4007417582ea003a0d5c1ab001d066e0cd800e8327064c007416f82de003a158c2e7001d0aae159800e854319cc007410f821e003a0b1c163001d0126024800e8533125c00740438086003a146c41d001d0a2e295800e84a3094400740b7816e003a104c209001d07ce0f9800e850322c4007427988ba003a0dbc1b7001d09ce460800e84e30e24007426d906e003a134c371001d088e111800e84cf183c00742658c16003a131d089001d013e027800e84bb211c007425988ca003a126d2db001d08c68e7800e83ff115400741f58afa003a0f6c523001d079e290800e83c715fc00741e18b02003a0ecc735001d075e39c800e8393129400741c38942003a0b0c5ad001d05462d1800e82631684007411b8b3e003a08ac59d001d041e2cd800e81bb158c00740bf8abe003a059c597001d027e101905c80cb019404f8e530426398a04fc23d04524132032d0331c8a073c8114039801e47b401c82f121e9008e007856302ce08dc0718065004602cc803809f261a180c05f83a3055a0dcc2a281070596003c6598c1d02a235242d48d60817f186c0f340b380de019204fc06500de045430180230236237a036c4a3001d008e03281d703aa1a5c071823702ce20e41a08023017e01b42a1854506e609cc04f84b3016501b600780e3004601940ea81d903ae1a5c03686db0a3a019401181d501c61a5c0eb81d900da003c011806503aa1b6c2be80e306821a5c2b18505026216b406e873e8263172c0f1406d801e0d0441c8131027643ac07d816100da172c2d588e882c3000c17891f7046101b61ed806c8263003c2b18167016615f42838521010a009c003854d046210dc75b81e1059902fe011806503aa038c1a0883903b2075c11b835f06d60c0405f87a70c8e07fa05fc00f261a180c15886d9106e02ca036c085000e0b32011c06503aa059c38283a7004644e434381c321c5019603280e3068202fc098806d11d24a840e4406d80ca038c1a080bf026205840b3873f004601b4025884d104501b603690ec83c7003c2d581c99b561fc40aa93448387003c2b1816724c5049626681251a6e385a092c15102963c2205fc00f0b4e003c098806501c608dc41c8341017e33642d481c3001e16a41a08521024902fe0078523001e01940718341107204c411b856302ce06540e480bf18b6009c2cb8cc508b60b220e4c2370387109c16441958b52003a098c00f02620654291808a832b003c09885230d2e49ba098c00f046e065434b856302ce172c12e836502621d3413d4131801e15fc2b18697046e09741b2864702ce1204098854c832b003c032816101c608dc2b1808b03921cfc305416180ca037207dc51d001d03760b0800f01c60d0441c862b016711fc36d813b052204b47aa4065816601940fa819480cb003c05981f50746059c11b81ed01ba03ec986860300ca1f2207dc0b301c607d40b382370746178c83483570386) (ReplayFast.packedGroup 6 0x1040148f6700da385c67a8cf71ed608fc7ae8103049100a601f80b5014a00a47ae8cf519ee183406a8e17040620347b540b5814a00a47ae8f6d039e49c470b40a583da0232014c0a504c200a2052c02908320292057c1ed02c64382014c48f044600a2052cf6b0446042a01fc03f091e069a01fc48f044600fc70b81cf04523db47ae8269049100fe111848f007e3d74014925b1ee6018c045912d233a08747418f5706263d2c078844705ca27aa04cc0411ed500ae7b5802b0116172c178803b1eba3c2411c8f6d044a054c7ab402b99ea33dc7b58e17047e07bc7ae8f6d00560492049cb3b05262f4a048c1f503ce0a8203bcc4502fd01be25782b880d31a44118405383720244113404d88fe013c17a40499ffa0654801400581e2023a001c1eb009a48241e681eb000a012401381c3000607ac0268053183610dc0f18fe307662b74034806f0406387c141887f031501be7ed81f703f101a67f181c7041e07e2029c06324d501360e180bf03d648a414b804d0092070c0ca80b4809b07ac006860d1f0901260f580e88007000c0f589c3009201341b0818a809b07ac0d6800383d601bc029926b0366000c0e181e3017e0e14026827702c101360f5806f00a649ac0d98437017e103402684ed10b1014e0f580bf038601bc0d9922900a6476405a405383d60012026c205084a083c2e3404983d6012490481eb00920134006404983d6000c03781c3017e080493591d92451000e00180c0805f08bc16240158126038c02480c72362452406191bf169e07cc11b80450416140c2e4848b18fe005405a819521ca2c7403485ef005e2af46208cf7028602ba017c02f046e014c0524069805e0e7c08984cb00a7084492c8cba802b01240719149169e031c105848b18fe00bc11b91bf002a179c44083b3032a01dc180804a8093122c05e8469086e02fc07181e3053e01a41cf802f0132110402980f70202179c44092630092058c0e684e107663e1431e909b0fd643b40254101817e02f423480e303c610dc14f802f0132110407b8053016a065402485e501c60a147578c4080930654111804881ef0f143068703009e04dc05a4099873e01a412990f7013102f621b80e303c600341468045017a122c14f40e9800a023205ec02f10520f1c0528105008502661cf80bd0132195c8dc83c6802b038c063801523622d3c10b81f30132082c87285ff029e17240528c7f24b2084491c40478ad60ecc0238af71456298c3ac8ad300ea001419c8adf0252262457c81e103fe058407482f50276055a074c07508ee4b52023c3b30ad60cfc19e8047147628fc50f85dd13120bd4528807504d24b5423b81fe808f0cf419f80e9172a2ec40238aa081d30cf419f83b30eb22ddc53f8989172e03a43ca87890f7e09c424387d9043e04ec05081091bda010409240e9825e03340698725167d037e10d818c818b01d40028160818300340bd824e816f06240748c968167140c0be85bc813f061484b81ac81231564048409d81f60afa04bc4110375021e0e6818a810712b434882b080730c5401c81e880cb391c0e790348073018c8a0803904b901660968bb502522a92028c1951ca900a67b382131ed9002e04580631d4e2164043400581f601940f6808b0082014490180590166065403a800b0052001203cc0c1058e08f40e78f58805301e498780290a0501e617480c1013a3992014c859261e09f421b9229078a31fc14f400b801607b402080512406016407180fb00ea190c04185430a92498c788808b0466023c03c81bb11fe00a404e8178810706540208643001607b4045805101f602cc03a8cc70466009c26084b902320e1c465400b808201442a5800b0c86331c03dc56b011d01960f6808b008201449018059009e1aa4357824d040e190c25b80b301f6065403a81a10e06216400584c124c6088413d861700ca01ec04181f9016e08ca041c68f0272283a02cc1ed0c620654020805103da022c07d807501ee216402c82cd01060a9c04b836306ca062c8c284b724c6306c34789b4812f0a9c42c92e315c5016602c81ed0082022c02880f701f601d40c58167023a025c04f86170f5e48fc02480de813f025c0f6804100a2062c0ca80fb0166022c42c80f7004e32140b38345013e26bc1d18317070e12bc02180c4813f32140b382a3053e120c347808e812f07b4020808b00a203dc0c5811d190a059c02c834501f611fc0598075228209f43098481012e01940ef807b018204ac4cc409789ae0be4080923f10e608ec1f54059868a07b4020808b00a203dc059819501f6436c1d28c9319e2186433d82450316059c642811d04de01640de824080f701e4507807b027101460ca81ed01160104047920301f601e402883d7008a3254119809f013a3842028c1ed01160144059808f00f2038c0888c3f004e12d403a854d046a025a088c1ed01160104072cded011d027e72580f11bd101460208051098e13140c58cd9161a09bc02884c70316336458684c503da0b7c165808b05a101660f0825480a3131c26281ed220e09bc0f6808b00a2016204ec26b0256096a02cc2cb05a100ce0318893228100ae0158172800b00cc00280551cd500160028055006500160028033047e01048324033800a00cc0ca8e6b000a00cc114819520ad00ce1de82bd031e08fc726400d817e)))) (q (q (ReplayFast.packedGroup 6 0x2c3a00fc01108fe059c5e8811117a626241ed8ba3045e0ba400f819f00aa0654119809d1c91007e06e8139000a08cc09a80ef05663952008c4df1e7e007c5e9801117a1007e79f8167066a342c19287db06ee007c1a58109044e039c95d8017004a30040338b39046e374a012c70304e6027c1bf802a803f04ac03b9314802307641398034801f003c0b680110316007c0b6802503ae023407d81d7016e4b4c0ed81c3017e043c0b7804f025642fc01c8078804b05b400f8063004a02fc03d82f502de3cfc32183cf180101ee013843703860a9414c4063804e10dc0e180bf039a0234002804f018613bc09a8384809f0a140524025803e028412780a716760a0459c81cd009e1314046401f82da031c00f80a90371007e1178233003e3a8c02a8e9a803f06540208e9e8023003c0438713002210dc62e801107be0284012801f079e03da012c01102da024417a82850131004602381b9015205b406385bd003e0efc754802501ed003e0708011001e1c4a00fc3db0511003e0dc800f003e01ec1118f3f01ed007e00781250f0e1e2c841878f0efe018c13c801f00f70f6c17a401f82564c8c627814f003e074c5df40638f1e420c1ed82f518b24c8c5b7804783ae088a008c0e1002100ce0288e4a80231c4c007803300220ba41178233008e028413080510372014c0da868d160204943c6878b0eea1dfc07a80ff01a62b941678ac880a700c402940518082395a023c22f008211f40984011811600440d885ca802305b4466808b03d608bc12f825700224cd4020804701523a8a019c2e9045e08cc028822f046605b404588cd00c600cc042801111f6455403d916b028d01ee8e98004801f021c38981cd001e032c04e807a8197073417482331ca9003e043871305d208bc0e6800f056601ee8e68004801f01ec0e687030202003a043c0cb02da07b4043826481c31c4c0b0800303ae05d408c8c01160606dc3ac877d044e03840c382e901fe2efa08cc2811e7e0eb41ed8027131210dc00181c302ea02fc5808bbd227a0cf45b6819501a6098486387b50cda3b5408c8dc5263e0504076416182da070c046818b04d203148aa8092821706bc16b40a5814a070c04682690215003e1f380cb0e0611e4007404d88ea01ec026410b849e042c262804e8217096412784b502c2042c1e292f304b90586562816082731c0c0b38437160e04e4046408f833a023a02bc1e300ad03160f180c482c3078c0d4409f813e023a023c047011d025e04b808e801f078c00741578552023a0a7c27f011d053614d808e81db03b404740df81be023a012c025011d01ae035808e81130224047414ba536023a04ac095011d02ae055808e828f21d40474143852a023a0a0c1e3198904fe43b808e827b0a1c047413983c6130209bca5f011d04c66f3808e825b078c8f9412598ae023a08dcca9011d04660f1829e819f033c04740d181a2023a053c0a7011d034e069808e81d703ac04740a98152023a07ac0f5011d039e073808e81e703cc04740bd8752420c08c93151ea6065405e847e8233420c1a78c4708fd00d609d80350051044e0b38112822b0734111411183b207ec0884113a12e008a088c1e30e0612ac03a89b3031615347bf863b10f104360f18429048d03860f680e08187073406191d30119030e0488004808b078c02292130185042e0e1840e820b01d473a40c987460322081c07503c9040608a8eb6815f0f3405740f7839a12fa078c1ed038103a60098a5281b303ec0e540d580ea134a064c1d5021a0cec15380d91ad621c202bc16b00ad03060928055028102f609181e7000902e62698209095e43fa05ac1e30fd102660958028812704ec0394065827601941d68005075a088a032c12d00c901ce0f6800480cb1b6c09d807300ca023a039c13b0db601b411780411ed101967b280f101d63ac400a8e8080b7436402f400980ea12ac004405180a23922026c0750de100ce23780848057024c047401f96063d4c533400783da01ca002c01f000a00ac0038029011607ac0199357043200f4020847b00c644b402d804d1d46051c73e405b853a3cb2026c04d194e1e743ea805b207608e4833405b845e3f9c02d813c809b3e9411c8fbc806700140038033007b00ec2e54033800a00a4020844f029a10ea00fc0050082001c0458225003e08bc227401f800e00ec2e58005800e00140319236800b001c0458005044a00ac014804d089e009c0318ea7225a0e140cd865f011d0016003808b0056009c0148063010a48dc896803d009a064408d80051b32200c0198219003d0016015800700c644b40328213000a3a62032c00700c644b40028ea4809b051c790810b1e4d00fe1948335174500ae1788007805601040158007007e39541198e550426391c61f804c807f187401f404d804e02e41ea403f847a073c01f9024800f0134732860d009a001c732404d809a0984827404d84c208a40158065007f131c0b8402b80560ad401f804d0132413c1018e64813307bc0e38e54809b0ad401f82b71cbd00fe134808d049100ae1308177004e00a409284d1005607f40a5804d187e07d409891c480570ba472f402980523d9c0e180291ece01b40148f67013200ac7b680291ece33d467b823903de3d740648e16805700a47b3803f085e078c015802900823d9a01fc0291ece) (q (ReplayFast.packedGroup 5 0x2a009c29100c9003e0018a9300061c4c5118167066a01d4007801d044e0dd400f822f05d2005c556838f01361b84009810901f612ac0e880b4802f08bc19a827303560d041198016803f003c03a81ed003e0764132401f8006003c00e822706ea1c4c5118aad01360f6c009401d80061c4c51181a5045a068c0ee81ed08fe04ec36d829100b21272007c0030e26288c00781b9003a30dc04a401d80061c4c511809500060072007c0030e26288c0168a71001e0076011813e801f000c3898a23155600b45388557066a047400787a90716175c2dc869d0f9a1f4414587bd0efe1d5c23f851500ba02ac0d78a66801f000c3898a23023a00b4538837f001d006671a81951c75005e00c8048800f0724003401181e6052a007c14d0007003c008818b002e007452d83db045e0ba400189890f5244f400f8a38800728b40458631000606d402882331c95007e06987b50d72007c091826c803f046c3cb877f13121ea4174822f030600bc0ac8331145a0424113837f027a28d200ec017031609e40eb826704a20f6c51c822f000a034c27c88451de9005e0c580e902563cfc52d81db04f2075c13381ff14b228e401486b90cf604ec17f80bb027a0aac1828227146a1ad40de82d88023038c008801d002615e42f0851502563cfc5e9801f004a1e5c3bf90c90eae053c5748027007e005c0ab815b04ea22cc0f681090d3a12a415840278e0a004c0b38027037204cc02140278aae0d644048b251af6089a012c01f0bc23cfc5e98705189e305c62c8ba3019a2d54343811304ba2c941ac81b8803f178479f8bd30256215442d90830efe313c60b8c59029e2e8c0668b5515d21a1c97a401d82ce067c0dc8557003a042408e8227065a19444048ba310aa040c0c98bd2803b059c0cf81b90aae098c34e801d003e215442d81930efe2f4c1ed810305d203fc00b401f82ce067c0dc855701f612ac4048227193e0f6c082401d866a486c469401181c6004423f83db01c6009c00f8335071a004423f822f05d2009400b812901fe1dec3c0877f0f06420c3de87e70fa204bc8a39105005a050c06780d301a203ac297852d069a0d2c17582ef0332181c0b286bb049600743d587ad077a06fc41a8729107e16d431b85b1041a127c07c810901b10096174822f003e0cd401580a306ea089c08e802480570ba4117801f066a0e34008847f02ce0424012822722da1f443bf815d0246067c0028195046602740604025802211fc64f802507d21b7a012c027003e059c01680251671009e00f8335002211fc0b380bd13120f6c193877b0f9a005c013822f05d2057c016918f0212089c04f80c906fe) (ReplayFast.packedGroup 4 0x2c0474017801e001402a8195001208bc1748137002a023a008c00f000a0ecc02a8031001b00240078089002a01aa005c009001e04dc00a8010800b088c0058017001a049c002401781c6003a005c00d0446002c00780370125003611180fb00170ba41178e5f00130034005800908220822004c00b001a00245ba84110161002600581ed00ea002403f8081038a003c006803d020e038c1d881d70766007400b81210172006c15683cd07a20c24188830d00fa025c4189268803b004c08680b10b7e01f200bc2a7042a16ca004c00f001a002c86c81ed0012016c00b801d0076038c090401d8016003400780e3041210b41e683d30e5a3cbc04b4017803a005c2d98061249d00760f680750026075c13381070462108c34a80d4802f10b42e980c503ae004a006c017001a002c007801d003e011c0c0401f80160454007401d8006002c0f6800f001a01a41ce869102920a9c35a8339003a16cc02f805b16ea006c0b484af00de03c4071810b070602cc02280ad01b6100200ec0d703ae0ed2006c00f01c6002c0368003001e099c00b8013003a31bc00581ed00ea0e740388107076607341d683110a2a0abc349841b07a200340298a22803b002c0f6805f16ea1044037401787b6002e007809d0016004c8d9826680170274045800f067a))) (q (ReplayFast.packedGroup 3 0x99c0348231187e1a54096400380060ba4117800f000a00241d9800b00310036007800500020024006801103ae06540098243026d004600080af04c1003600a800e800b003c002833d076600340624005801e0044247805522aa0012008c0010012003c008819501da005409b806b02a6037a008d15501890036247800580da000c004822f05d218c412d803280030004001800f000a01541d9800d00170ca454640018022047c08b800502a2003c1d880550766073400482a7002e002c28a82f509560f8c010800d00ae055437686f50de61c1c3848001187a30b461c8145240d002e007800500aa06540048137002a) (q (ReplayFast.packedGroup 2 0x10400780050002004c13380830461000e000800900060654005800701f9002e001800523a5000e0018001001203b4003c003001e00241d980e48007003c002800101c60024001889700ea001c02583b3020d001e00780e30006001444b819500e5000e006800f000a0004004800705d2000c13480130e0a) (ReplayFast.packedGroup 0 0x2000c0208055011a01b402640018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35418 : (runProg 6 (evenMask 217) (s35418,get4 s35418 0) p35418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h79 h80 h94 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,Z7709,(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),(R Z4866 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,(R (R Z5871 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z6747 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z183,(R Z4002 u72 72),Z183,Z183⟩,⟨Z1200,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1200,Z1200⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6126,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2830 103),Z6930,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5413 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u99 Z2232 99),Z6362,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7174,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4719 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5599,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R Z6568 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3436,Z7497,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3765,Z7745,(R (R u65 Z34 65) u97 97)⟩,⟨Z1030,(R Z5067 u79 79),Z1030,Z1030⟩,⟨Z1856,Z5992,Z1856,Z1856⟩,⟨(R u60 Z2648 60),Z6801,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,⟨Z1254,(R Z5283 u79 79),Z1254,Z1254⟩,⟨(R u103 Z2058 103),Z6164,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z2950 60),Z7017,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4450,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5450 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2273,Z6410,Z2273,Z2273⟩,⟨(R Z3232 u64 64),(R Z7256 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4772 u72 72) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2476 80),Z6634,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3491,Z7528,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7799,(R u65 Z66 65)⟩,⟨Z1091,Z5132,Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z6028 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6842,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),(R Z4198 u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,Z5329,Z1330,Z1330⟩,⟨(R u106 Z2174 106),Z6212,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3006 60),Z7091,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4531,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5515,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6494,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3313 u124 124),Z7316,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z932,(R Z4800 u72 72),Z932,Z932⟩,⟨Z1725,Z5707,Z1725,Z1725⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7553,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R Z7822 u64 64),(R u65 Z117 65)⟩,⟨Z1148,(R Z5198 u79 79),Z1148,Z1148⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R Z2781 u120 120),Z6869,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,Z4262,Z354,Z354⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨Z2199,Z6268,Z2199,Z2199⟩,⟨Z3051,(R Z7136 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,Z7371,Z3352,Z3352⟩⟩,⟨⟨Z980,(R Z4825 u72 72),Z980,Z980⟩,⟨(R u99 Z1799 99),(R (R Z5779 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2530 49),Z6714,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3641,(R Z7611 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7717 u64 64),(R u1 Z11 1)⟩,⟨Z1005,(R Z4874 u72 72),Z1005,Z1005⟩,⟨(R Z1843 u35 35),Z5960,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2602 113),Z6757,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4009 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1206 24),(R Z5249 u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6138,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2835 u120 120),Z6951,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4379,Z459,Z459⟩,⟨Z1404,Z5420,Z1404,Z1404⟩,⟨Z2242,Z6376,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7187 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4752 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3452,Z7512,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7749,(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),Z5078,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,Z6004,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z6811,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z262,Z4142,Z262,Z262⟩,⟨(R u93 Z1286 93),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u106 Z2978 106),(R Z7030 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u12 Z518 12),Z4466,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5467,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2298 45),Z6422,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R Z7277 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z906,(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),Z906,Z906⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨(R u80 Z2480 80),Z6644,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7803,(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),(R (R Z5153 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,Z6038,Z1940,Z1940⟩,⟨Z2752,Z6856,Z2752,Z2752⟩⟩,⟨⟨Z298,(R Z4219 u79 79),Z298,Z298⟩,⟨Z1341,(R (R Z5336 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u106 Z2178 106),Z6220,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3037,Z7099,Z3037,Z3037⟩⟩,⟨⟨(R u12 Z573 12),Z4547,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1468 29),Z5522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6508,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7330,Z3317,Z3317⟩⟩,⟨⟨Z941,(R Z4804 u72 72),Z941,Z941⟩,⟨(R Z1736 u42 42),(R (R Z5721 u56 56) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,Z7559,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3883,Z7830,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1158 24),(R Z5207 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨Z2785,Z6876,Z2785,Z2785⟩⟩,⟨⟨Z360,Z4310,Z360,Z360⟩,⟨Z1380,(R (R Z5369 u56 56) u120 120),Z1380,Z1380⟩,⟨(R Z2214 u35 35),Z6276,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3060 60),Z7148,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4686,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6544,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3372,Z7381,Z3372,Z3372⟩⟩,⟨⟨Z988,(R Z4837 u72 72),Z988,Z988⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5788,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2550 113),Z6725,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3660,Z7618,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7726 u64 64),(R u65 Z21 65)⟩,⟨Z1009,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1009,Z1009⟩,⟨(R u99 Z1848 99),Z5968,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2612 113),Z6771,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4027 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1213 24),(R Z5259 u79 79),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2041,Z6146,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z6985,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4402,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1409,Z5433,Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6384,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3182 u64 64),Z7209,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4758 u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5619,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6616,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,Z7518,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,Z7756,(R u1 Z42 1)⟩,⟨(R Z1041 u88 88),Z5093,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1864,Z6012,Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z6829,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4167,Z270,Z270⟩,⟨(R u93 Z1299 93),Z5313,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6190,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7066,Z2990,Z2990⟩⟩,⟨⟨Z531,Z4495,Z531,Z531⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5479,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3261,(R Z7289 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z921,(R Z4785 u72 72),Z921,Z921⟩,⟨(R u80 Z1642 80),Z5678,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2491 49),Z6654,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,Z7544,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7808,(R u1 Z89 1)⟩,⟨Z1128,Z5164,Z1128,Z1128⟩,⟨Z1947,Z6058,Z1947,Z1947⟩,⟨(R Z2760 u56 56),Z6860,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z305,(R (R (R Z4237 u56 56) u79 79) u120 120),Z305,Z305⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨(R u106 Z2182 106),Z6238,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3043,Z7120,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4574 u56 56) u120 120),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1472 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7348,Z3325,Z3325⟩⟩,⟨⟨Z960,(R Z4813 u72 72),Z960,Z960⟩,⟨(R u106 Z1752 106),(R (R Z5748 u56 56) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2522,Z6692,Z2522,Z2522⟩,⟨Z3616,Z7586,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,(R Z3979 u72 72),Z7835,Z141⟩,⟨Z1187,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1187,Z1187⟩,⟨Z1975,(R Z6098 u64 64),Z1975,Z1975⟩,⟨Z2805,Z6887,Z2805,Z2805⟩⟩,⟨⟨(R u24 Z369 24),Z4318,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨(R u99 Z2220 99),Z6286,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z3067 60),Z7155,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4694 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5586,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z992,(R Z4847 u72 72),Z992,Z992⟩,⟨Z1829,(R (R Z5813 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6732,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3679,(R Z7629 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7741,(R u65 Z26 65)⟩,⟨Z1023,(R Z4903 u72 72),Z1023,Z1023⟩,⟨(R u99 Z1852 99),Z5980,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2616 113),Z6795,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4043 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R (R Z5273 u56 56) u79 79) u120 120),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6156,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R Z7000 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,(R (R Z4407 u56 56) u120 120),Z502,Z502⟩,⟨Z1413,Z5441,Z1413,Z1413⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6394,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3207 u94 94),Z7245,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4768 u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5638,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,(R Z6626 u64 64),Z2469,Z2469⟩,⟨Z3465,Z7523,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R Z7762 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6020,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6836,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z4186,Z290,Z290⟩,⟨Z1322,Z5318,Z1322,Z1322⟩,⟨(R u106 Z2166 106),Z6202,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4506,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1440,(R (R Z5504 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3300,Z7310,Z3300,Z3300⟩⟩,⟨⟨Z925,(R Z4790 u72 72),Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5697,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7549,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5188 u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1953,Z6074,Z1953,Z1953⟩,⟨Z2777,Z6864,Z2777,Z2777⟩⟩,⟨⟨(R Z325 u39 39),(R Z4247 u79 79),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1355 u94 94),Z5351,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u106 Z2186 106),Z6254,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3047 u124 124),Z7126,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4599,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5545,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6524,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7354,Z3337,Z3337⟩⟩,⟨⟨Z969,(R Z4817 u72 72),Z969,Z969⟩,⟨(R Z1761 u97 97),Z5759,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7605,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3990 u72 72),(R Z7848 u64 64),(R u12 Z159 12)⟩,⟨(R Z1196 u88 88),(R Z5225 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6108,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6909,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z429,Z4334,Z429,Z429⟩,⟨Z1393,Z5389,Z1393,Z1393⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),Z7165,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4706,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),Z5592,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6560,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7493,Z3417,Z3417⟩⟩,⟨⟨(R u24 Z996 24),(R Z4859 u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1833,(R (R Z5859 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6740,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3694,Z7691,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R Z7711 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z1001 24),(R Z4867 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1838,Z5954,Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6748,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4003 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1202 24),(R Z5246 u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6128,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2831,(R Z6931 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4366,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5414 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u99 Z2233 99),Z6370,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7177,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4730,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6602,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3437,Z7498,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7746,Z35⟩,⟨Z1031,(R (R (R Z5069 u56 56) u79 79) u120 120),Z1031,Z1031⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R Z2651 u56 56),(R Z6805 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z255,Z4130,Z255,Z255⟩,⟨(R u29 Z1255 29),(R Z5298 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2061 103),(R Z6166 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2959 60),(R Z7021 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,Z4451,Z512,Z512⟩,⟨(R u60 Z1420 60),Z5454,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2279 106),Z6412,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3234 u64 64),Z7265,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4773 u72 72) u79 79),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2477 80),Z6636,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3493,Z7529,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7800,(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5134 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨Z2734,Z6843,Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),(R Z4202 u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1333,Z5330,Z1333,Z1333⟩,⟨(R u106 Z2175 106),Z6214,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3009 60),Z7092,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4538 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5517 u56 56) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u120 120),Z7317,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z933,(R Z4801 u72 72),Z933,Z933⟩,⟨(R Z1733 u42 42),(R (R Z5713 u56 56) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,Z7554,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3880,Z7825,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1149 24),(R Z5199 u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R Z2782 u120 120),Z6872,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4266,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨(R Z2210 u35 35),Z6270,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u60 Z3054 60),Z7145,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4619,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5557,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6538,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨Z981,(R Z4827 u72 72),Z981,Z981⟩,⟨(R u99 Z1800 99),Z5781,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2531 49),Z6720,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3652,Z7612,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7720,(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),(R Z4875 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1845 99),Z5962,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2603 113),(R Z6763 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4013 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1207 24),(R Z5252 u79 79),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6140,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2893,Z6952,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z460 12),Z4382,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,Z5421,Z1406,Z1406⟩,⟨Z2247,Z6378,Z2247,Z2247⟩,⟨Z3158,Z7204,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4753 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),Z6610,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3454,Z7514,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7751,(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z5079,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1861,Z6006,Z1861,Z1861⟩,⟨(R (R Z2676 u120 120) u124 124),Z6812,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z263,Z4146,Z263,Z263⟩,⟨(R u93 Z1287 93),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6180,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2979,Z7039,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z519 12),Z4467,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),(R (R Z5469 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2299 45),Z6424,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,Z7278,Z3258,Z3258⟩⟩,⟨⟨Z907,(R (R Z4782 u72 72) u79 79),Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z5674,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2481 80),Z6646,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7805,(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z5159,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,Z6046,Z1943,Z1943⟩,⟨Z2754,Z6857,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),(R Z4231 u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,⟨(R u106 Z2179 106),Z6224,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3038,Z7100,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z574 12),Z4551,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1469 29),Z5523,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R Z7331 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z957,(R Z4807 u72 72),Z957,Z957⟩,⟨(R Z1737 u42 42),Z5723,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2517 113),Z6684,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,(R Z7563 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R Z7831 u64 64),(R u65 Z128 65)⟩,⟨Z1160,(R Z5212 u79 79),Z1160,Z1160⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,⟨(R Z2786 u120 120),(R Z6877 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u24 Z363 24),Z4313,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨(R Z2215 u35 35),Z6278,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3061 60),(R Z7151 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4687,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z5579,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6546,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z989,(R Z4840 u72 72),Z989,Z989⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5803 u56 56) u120 120),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2551 113),Z6726,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3671,(R Z7622 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7728,(R u65 Z22 65)⟩,⟨Z1017,(R Z4896 u72 72),Z1017,Z1017⟩,⟨(R u99 Z1849 99),Z5974,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6772,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4031 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1215 24),(R (R (R Z5264 u56 56) u79 79) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2043,Z6148,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6987,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,Z4403,Z491,Z491⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨(R u12 Z2251 12),Z6386,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3183,Z7240,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4763 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6620,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,Z7519,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,Z7757,(R u1 Z43 1)⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨Z1870,Z6014,Z1870,Z1870⟩,⟨(R (R Z2680 u120 120) u124 124),Z6831,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z281,(R (R Z4174 u56 56) u120 120),Z281,Z281⟩,⟨Z1304,Z5314,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2991 106),(R Z7067 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z554,(R (R Z4497 u56 56) u120 120),Z554,Z554⟩,⟨(R u60 Z1431 60),Z5494,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7291 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z922,(R Z4786 u72 72),Z922,Z922⟩,⟨(R u80 Z1651 80),Z5693,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2494 49),Z6656,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3545,(R Z7545 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7809,(R u1 Z90 1)⟩,⟨Z1131,(R (R Z5179 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2768,Z6861,Z2768,Z2768⟩⟩,⟨⟨Z308,(R (R (R Z4238 u56 56) u79 79) u120 120),Z308,Z308⟩,⟨Z1349,Z5343,Z1349,Z1349⟩,⟨(R u106 Z2183 106),Z6242,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3044,Z7121,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4575 u56 56) u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1473 29),Z5532,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,Z7349,Z3328,Z3328⟩⟩,⟨⟨Z962,(R Z4814 u72 72),Z962,Z962⟩,⟨(R u106 Z1753 106),(R (R Z5749 u56 56) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R Z7587 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z3982 u72 72) u79 79),Z7840,(R u12 Z146 12)⟩,⟨Z1191,(R Z5220 u79 79),Z1191,Z1191⟩,⟨Z1976,(R Z6100 u64 64),Z1976,Z1976⟩,⟨(R Z2809 u56 56),Z6893,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4319,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1385,Z5381,Z1385,Z1385⟩,⟨Z2222,Z6288,Z2222,Z2222⟩,⟨(R u60 Z3068 60),Z7156,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4695 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5587,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2385 45),Z6554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3388,(R Z7397 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z993,(R Z4848 u72 72),Z993,Z993⟩,⟨Z1830,(R (R Z5853 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6734,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,(R Z7631 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7742,(R u65 Z28 65)⟩,⟨Z1024,(R Z5058 u79 79),Z1024,Z1024⟩,⟨(R u99 Z1853 99),Z5986,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6798,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4046 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5275 u79 79),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6158,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2942,Z7009,Z2942,Z2942⟩⟩,⟨⟨(R u106 Z503 106),Z4415,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1414,Z5442,Z1414,Z1414⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6400 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3208 u94 94),(R Z7247 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4769 u72 72) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2471 80),(R Z6628 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3467,Z7524,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R Z7765 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z5118,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6022,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6838 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z4187,Z291,Z291⟩,⟨Z1323,(R (R Z5323 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z6206,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3003 60),Z7087,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4511,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1441,(R (R Z5505 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z6442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z7312,Z3306,Z3306⟩⟩,⟨⟨Z926,(R (R (R Z4795 u56 56) u72 72) u120 120),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5698 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R Z7816 u64 64),(R u1 Z102 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5189 u56 56) u120 120),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1956,Z6076,Z1956,Z1956⟩,⟨Z2778,Z6865,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z342 103),(R Z4251 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u94 94),Z5352,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2187 106),Z6256,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3048 u124 124),(R Z7127 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4603,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1478 29),Z5546,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2339 45),Z6525,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩,⟨⟨Z970,(R Z4820 u72 72),Z970,Z970⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5775 u56 56) u120 120),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2527 49),(R Z6708 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3991 u72 72),(R Z7850 u64 64),(R u12 Z161 12)⟩,⟨(R Z1197 u88 88),(R (R (R Z5231 u56 56) u79 79) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6114,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2827 103),Z6912,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5404 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u99 Z2229 99),Z6352,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7166 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z715,(R (R Z4714 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1504 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6562,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3432,Z7494,Z3432,Z3432⟩⟩,⟨⟨Z997,(R Z4862 u72 72),Z997,Z997⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨Z2575,Z6741,Z2575,Z2575⟩,⟨Z3716,(R Z7696 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,Z7715,(R u1 Z8 1)⟩,⟨(R u24 Z1002 24),(R Z4870 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1840 u35 35),Z5956,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4006 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1203 24),(R Z5247 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2019 103),Z6130,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z6946,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4370,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5417,Z1402,Z1402⟩,⟨(R u99 Z2235 99),Z6372,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7180,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4731,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6604,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3439,Z7499,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R Z7747 u64 64),(R u1 Z36 1)⟩,⟨Z1035,(R Z5072 u79 79),Z1035,Z1035⟩,⟨Z1858,Z6000,Z1858,Z1858⟩,⟨Z2664,Z6807,Z2664,Z2664⟩⟩,⟨⟨Z256,Z4134,Z256,Z256⟩,⟨(R u29 Z1267 29),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,(R Z6168 u64 64),Z2067,Z2067⟩,⟨(R u60 Z2961 60),(R Z7026 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4454 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1421 12),(R (R Z5460 u56 56) u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6418,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3235 u64 64),Z7267,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,(R (R Z4774 u72 72) u79 79),Z894,Z894⟩,⟨(R u93 Z1592 93),Z5666,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2478,Z6638,Z2478,Z2478⟩,⟨Z3495,(R Z7530 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7801,(R u65 Z68 65)⟩,⟨(R u24 Z1096 24),Z5137,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z6034,Z1936,Z1936⟩,⟨Z2743,Z6846,Z2743,Z2743⟩⟩,⟨⟨(R Z296 u72 72),(R Z4203 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,Z5334,Z1335,Z1335⟩,⟨(R u106 Z2176 106),Z6216,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3011,Z7093,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4539 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5519,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),Z6502,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7318,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z934,(R Z4802 u72 72),Z934,Z934⟩,⟨(R Z1734 u42 42),Z5715,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,Z7555,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z7826 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),(R Z5203 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨(R Z2783 u120 120),(R Z6873 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z357,Z4295,Z357,Z357⟩,⟨Z1369,(R (R Z5359 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2211 u35 35),Z6272,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z3055 60),Z7146,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4675,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6540,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3357,Z7375,Z3357,Z3357⟩⟩,⟨⟨Z985,(R Z4828 u72 72),Z985,Z985⟩,⟨(R u99 Z1801 99),(R (R Z5784 u56 56) u120 120),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2532 49),Z6723,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3654,Z7614,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7722 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),(R Z4889 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1846 99),Z5964,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6768,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4015 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1209 24),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2027 103),Z6142,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),Z6953,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z4386,Z465,Z465⟩,⟨Z1407,Z5422,Z1407,Z1407⟩,⟨(R u60 Z2248 60),Z6380,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3180 u64 64),Z7205,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4754 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1556 29),Z5615,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6612,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3455,Z7515,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7753 u64 64),(R u1 Z40 1)⟩,⟨Z1039,(R (R Z5084 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1862,Z6008,Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z6813,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z267,Z4147,Z267,Z267⟩,⟨(R u93 Z1292 93),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6182,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),Z7045,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4471,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 Z1426 60),Z5475,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z6426,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,(R Z7282 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z908,(R (R Z4783 u72 72) u79 79),Z908,Z908⟩,⟨(R u80 Z1638 80),Z5675,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2482,Z6648,Z2482,Z2482⟩,⟨Z3501,Z7542,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z7806,Z87⟩,⟨Z1114,(R (R Z5161 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1945,Z6048,Z1945,Z1945⟩,⟨(R Z2757 u56 56),Z6858,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R Z4234 u79 79),Z300,Z300⟩,⟨Z1343,Z5340,Z1343,Z1343⟩,⟨(R u106 Z2180 106),(R Z6230 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3041,(R Z7106 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z575 12),Z4555,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6512,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7345,Z3319,Z3319⟩⟩,⟨⟨Z958,(R (R (R Z4809 u56 56) u72 72) u120 120),Z958,Z958⟩,⟨(R u106 Z1749 106),(R (R Z5739 u56 56) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2519 113),(R Z6688 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,Z7580,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3886,Z7833,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1167,(R Z5213 u79 79),Z1167,Z1167⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨Z2787,(R Z6880 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z365 24),Z4314,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,Z5377,Z1382,Z1382⟩,⟨(R u99 Z2217 99),Z6280,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3062 60),Z7152,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z671,Z4691,Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z6548,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,(R Z7387 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z990 24),(R Z4843 u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5807 u56 56) u120 120),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2552 113),(R Z6730 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,Z7623,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7729 u64 64),(R u65 Z24 65)⟩,⟨Z1018,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1018,Z1018⟩,⟨(R u99 Z1850 99),Z5976,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2614 113),Z6773,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1218 24),(R Z5268 u79 79),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2045,Z6150,Z2045,Z2045⟩,⟨(R u113 Z2933 113),Z6989,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4405 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,Z5438,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6390,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3195,Z7241,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5623,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6622,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3462,Z7520,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R Z7758 u64 64),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6832,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,(R (R Z4175 u56 56) u120 120),Z282,Z282⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨(R u106 Z2164 106),Z6194,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2992 106),Z7082,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z558,(R (R Z4498 u56 56) u120 120),Z558,Z558⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5495 u56 56) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3293,(R Z7292 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z923,(R Z4788 u72 72),Z923,Z923⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5694 u56 56) u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2495 49),Z6658,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3546,Z7546,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7810,(R u1 Z91 1)⟩,⟨Z1140,Z5182,Z1140,Z1140⟩,⟨Z1950,Z6062,Z1950,Z1950⟩,⟨Z2769,(R Z6862 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z321,(R (R (R Z4239 u56 56) u79 79) u120 120),Z321,Z321⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨(R u106 Z2184 106),Z6244,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3045,Z7122,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z585 12),Z4583,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1475 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),Z6520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3331,Z7351,Z3331,Z3331⟩⟩,⟨⟨Z967,(R Z4815 u72 72),Z967,Z967⟩,⟨(R u106 Z1755 106),Z5755,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,Z7589,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z3983 u72 72) u79 79),Z7844,(R u12 Z150 12)⟩,⟨Z1193,(R Z5221 u79 79),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6102,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6894,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4322,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1388,(R (R Z5386 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u99 Z2223 99),(R Z6290 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3072 60),(R Z7157 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4702,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,Z7490,Z3395,Z3395⟩⟩,⟨⟨(R u24 Z994 24),(R Z4849 u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1831,Z5856,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,Z7689,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,Z7743,(R u65 Z29 65)⟩,⟨Z1025,(R Z5061 u79 79),Z1025,Z1025⟩,⟨(R u99 Z1854 99),Z5988,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2628,Z6799,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),(R Z4047 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z5279 u79 79),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z2056 u56 56),Z6160,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2946,Z7011,Z2946,Z2946⟩⟩,⟨⟨(R u106 Z504 106),Z4427,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u12 Z1416 12),Z5445,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2269 106),Z6406,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3209 u94 94),Z7249,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4770 u72 72) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2472,Z6630,Z2472,Z2472⟩,⟨Z3488,Z7525,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,Z7797,(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6024,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),Z6840,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R Z4190 u79 79),Z292,Z292⟩,⟨Z1327,Z5327,Z1327,Z1327⟩,⟨(R u106 Z2171 106),Z6208,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3004 60),Z7088,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4515,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1444,Z5508,Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7313,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z927,(R Z4798 u72 72),Z927,Z927⟩,⟨Z1712,(R (R Z5703 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z6670 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z7551 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7818,(R u65 Z115 65)⟩,⟨(R Z1146 u94 94),(R Z5194 u79 79),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1957,Z6078,Z1957,Z1957⟩,⟨Z2779,Z6866,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z345 103),Z4254,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1358 u94 94),Z5353,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u106 Z2188 106),Z6262,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3049 u124 124),Z7129,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4605 u56 56) u120 120),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6528,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3341,(R Z7361 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z971,(R (R (R Z4822 u56 56) u72 72) u120 120),Z971,Z971⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5777,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2528 49),(R Z6712 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,Z7607,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,(R Z3994 u72 72),(R Z7851 u64 64),Z164⟩,⟨(R Z1198 u88 88),(R Z5237 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6118,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2828,(R Z6916 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4354 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5408 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u99 Z2230 99),Z6358,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7169 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4715 u56 56) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6564,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3433,Z7495,Z3433,Z3433⟩⟩,⟨⟨Z998,(R Z4863 u72 72),Z998,Z998⟩,⟨Z1835,(R (R Z5864 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z6743,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3718,Z7705,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z7716,(R u1 Z9 1)⟩,⟨Z1004,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1004,Z1004⟩,⟨(R Z1842 u35 35),Z5958,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u49 Z2590 49),Z6756,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4007 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1204 24),(R Z5248 u79 79),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6132,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2833 103),Z6949,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z455,Z4374,Z455,Z455⟩,⟨Z1403,Z5418,Z1403,Z1403⟩,⟨Z2238,Z6374,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7181,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R (R Z4751 u72 72) u79 79),Z750,Z750⟩,⟨(R u29 Z1510 29),Z5611,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6606,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3451,(R Z7500 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z7748,(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z5073,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1859,Z6002,Z1859,Z1859⟩,⟨Z2670,Z6810,Z2670,Z2670⟩⟩,⟨⟨Z261,Z4135,Z261,Z261⟩,⟨(R u93 Z1281 93),(R Z5302 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6170,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2964,Z7029,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4455 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 Z1422 60),Z5464,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),Z6420,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,(R Z7271 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z905,(R (R Z4775 u72 72) u79 79),Z905,Z905⟩,⟨(R u93 Z1594 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2479 80),Z6640,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3496,Z7539,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7802 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),Z5139,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨Z2744,(R Z6847 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R Z297 u72 72),(R Z4215 u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,Z5335,Z1337,Z1337⟩,⟨(R u106 Z2177 106),Z6218,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,(R Z7094 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z569 12),Z4546,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5520,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),Z6504,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7319 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z936,(R Z4803 u72 72),Z936,Z936⟩,⟨Z1735,Z5719,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R Z7556 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7829 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1968,Z6088,Z1968,Z1968⟩,⟨(R Z2784 u120 120),Z6875,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4306,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,Z5362,Z1370,Z1370⟩,⟨Z2212,Z6274,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7147,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4679 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5576,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6542,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3359,(R Z7376 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z986,(R (R (R Z4834 u56 56) u72 72) u120 120),Z986,Z986⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5785 u56 56) u120 120),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2549 113),Z6724,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3656,(R Z7617 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7725,(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z1847 99),Z5966,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,(R Z4026 u72 72),Z194,Z194⟩,⟨(R u24 Z1212 24),(R Z5257 u79 79),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2030,Z6144,Z2030,Z2030⟩,⟨(R u49 Z2907 49),Z6984,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4399,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1408,(R (R Z5427 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u12 Z2249 12),Z6382,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3181 u64 64),Z7207,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4756 u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5616,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6614,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3456,Z7516,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,Z7754,(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),Z5089,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1863,Z6010,Z1863,Z1863⟩,⟨(R Z2678 u124 124),(R Z6817 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z268,Z4155,Z268,Z268⟩,⟨(R u93 Z1293 93),(R Z5312 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6184,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2989 106),Z7054,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z524,Z4494,Z524,Z524⟩,⟨(R u12 Z1427 12),(R (R Z5477 u56 56) u120 120),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2303 45),Z6428,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z7285,Z3260,Z3260⟩⟩,⟨⟨Z920,(R Z4784 u72 72),Z920,Z920⟩,⟨Z1639,(R (R Z5676 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u49 Z2490 49),(R Z6652 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7543,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7807 u64 64),Z88⟩,⟨Z1127,Z5163,Z1127,Z1127⟩,⟨Z1946,Z6050,Z1946,Z1946⟩,⟨(R Z2758 u56 56),Z6859,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z302,(R Z4235 u79 79),Z302,Z302⟩,⟨Z1347,Z5341,Z1347,Z1347⟩,⟨(R u106 Z2181 106),(R Z6232 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3042,Z7118,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z579 12),Z4571,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1471 29),Z5527,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨Z3320,Z7346,Z3320,Z3320⟩⟩,⟨⟨Z959,(R Z4811 u72 72),Z959,Z959⟩,⟨Z1751,(R (R Z5743 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6690,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3615,Z7582,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z3978 u72 72),Z7834,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1186,(R Z5217 u79 79),Z1186,Z1186⟩,⟨Z1974,Z6096,Z1974,Z1974⟩,⟨Z2802,(R Z6883 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z366,Z4315,Z366,Z366⟩,⟨Z1383,(R (R Z5378 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2219,Z6284,Z2219,Z2219⟩,⟨(R u60 Z3066 60),Z7154,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4693 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6550,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3382,Z7390,Z3382,Z3382⟩⟩,⟨⟨Z991,(R (R (R Z4845 u56 56) u72 72) u120 120),Z991,Z991⟩,⟨Z1818,(R (R Z5812 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6731,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,Z7625,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7730,(R u65 Z25 65)⟩,⟨Z1019,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1019,Z1019⟩,⟨(R u99 Z1851 99),Z5978,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6778 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1222 24),(R Z5271 u79 79),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2048,Z6154,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z6994,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4406 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,(R (R Z5439 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u12 Z2260 12),Z6392,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3205,Z7243,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5624,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2468 80),Z6624,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,(R Z7521 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7761,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z5106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6018,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2705,Z6833,Z2705,Z2705⟩⟩,⟨⟨Z283,Z4183,Z283,Z283⟩,⟨Z1321,Z5317,Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z6196,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2994 u124 124),Z7084,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4499 u56 56) u120 120),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5499 u56 56) u120 120),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3294,Z7307,Z3294,Z3294⟩⟩,⟨⟨Z924,(R Z4789 u72 72),Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6660,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3547,Z7548,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R Z7811 u64 64),(R u1 Z99 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5183 u56 56) u120 120),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1951,Z6070,Z1951,Z1951⟩,⟨Z2770,Z6863,Z2770,Z2770⟩⟩,⟨⟨(R Z323 u39 39),(R Z4246 u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1354 u94 94),(R (R Z5348 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u106 Z2185 106),Z6252,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3046 u124 124),Z7125,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4587,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1476 29),Z5542,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z6522,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R Z7352 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z968,(R Z4816 u72 72),Z968,Z968⟩,⟨(R u106 Z1756 106),(R (R Z5757 u56 56) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2525 49),(R Z6700 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R Z7596 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3986 u72 72),Z7846,(R u12 Z158 12)⟩,⟨(R Z1195 u88 88),(R Z5224 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2006 103),Z6106,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6900 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4327,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,Z5388,Z1391,Z1391⟩,⟨(R u99 Z2224 99),(R Z6292 u64 64),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7158,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4703,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z5589,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6558,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3401,Z7491,Z3401,Z3401⟩⟩,⟨⟨(R u24 Z995 24),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1832,(R (R Z5858 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6737,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,Z7690,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,Z7744,(R u65 Z31 65)⟩,⟨Z1029,(R Z5064 u79 79),Z1029,Z1029⟩,⟨Z1855,Z5990,Z1855,Z1855⟩,⟨(R u60 Z2642 60),Z6800,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z244,(R Z4122 u79 79),Z244,Z244⟩,⟨(R (R u24 Z1227 24) u56 56),(R (R (R Z5281 u56 56) u79 79) u120 120),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u103 Z2057 103),Z6162,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z2947 60),(R Z7015 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4446,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1417 60),Z5449,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2270 106),Z6408,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,Z7250,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4771 u72 72) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),Z6632,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3489,Z7526,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,Z7798,(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z5129,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6841,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,(R Z4194 u79 79),Z293,Z293⟩,⟨Z1329,Z5328,Z1329,Z1329⟩,⟨(R u106 Z2173 106),Z6210,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3005 60),Z7089,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4519,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1450,Z5512,Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7314,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z931,(R Z4799 u72 72),Z931,Z931⟩,⟨Z1724,(R (R Z5704 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,Z7552,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,Z7820,(R u65 Z116 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5197 u79 79),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨Z2780,(R Z6868 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4258,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1359 u94 94),Z5354,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R Z3050 u124 124),Z7135,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4607 u56 56) u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5549,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z6530 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,Z7370,Z3351,Z3351⟩⟩,⟨⟨Z979,(R Z4824 u72 72),Z979,Z979⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5778,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3639,Z7608,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z177,(R Z3998 u72 72),Z177,Z177⟩,⟨(R Z1199 u88 88),(R Z5238 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2013 103),Z6120,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),Z6918,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4355 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5411,Z1396,Z1396⟩,⟨Z2231,Z6360,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7172 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4718 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z5598,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3434,Z7496,Z3434,Z3434⟩⟩,⟨⟨Z999,(R (R (R Z4864 u56 56) u72 72) u120 120),Z999,Z999⟩,⟨Z1836,(R (R Z5865 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2577 49),Z6744,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,Z7706,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35418 ok35418)
