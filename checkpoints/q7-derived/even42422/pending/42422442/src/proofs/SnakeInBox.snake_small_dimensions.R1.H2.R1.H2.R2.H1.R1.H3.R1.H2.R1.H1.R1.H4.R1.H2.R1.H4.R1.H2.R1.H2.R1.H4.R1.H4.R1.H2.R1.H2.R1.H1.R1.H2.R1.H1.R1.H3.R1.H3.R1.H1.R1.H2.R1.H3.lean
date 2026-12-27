import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 8560181054193896308774) (lf 57349)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1130504670667014152) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 1153056753664835592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13356032135) (lf 3539327) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078771784) (lf 138002668584992) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577312604388730732592) (lf 675621311187435540) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447000599) (lf 131948911812632) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 138546787287064) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1153052356557783062) (lf 2072827) (lf 2072827))) (node (node (lf 3557138469) (lf 918844288233209928) (lf 3557138469) (lf 3557138469)) (node (lf 140750441906360) (lf 819750795330633774) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 7674593222366639472676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335431) (lf 3375457) (lf 1071957873766367280) (lf 1335431)) (node (lf 131403384971431) (lf 105565196386356) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 137998104920076) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 6051207674188580175886) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624254603) (lf 12080144436) (lf 9002947965552190685254) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 1134993975837704216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1089988771729391762) (lf 1130537657895387172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011597586640) (lf 8707754996888236507156) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 7527055295275178770462) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 1130537662861443182) (lf 1810637) (lf 1810637)) (node (lf 7986864191) (lf 1071947978161569824) (lf 7986864191) (lf 7986864191))) (node (node (lf 1035927981531652258) (lf 117660831105102) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 963865983540903982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1153012773199069192) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 7231952429390097743908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 1107999865461932080) (lf 4630814725)) (node (lf 7583703087) (lf 131953610063926) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 1130517865209397262) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 6125057700878335901710) (lf 7584211051) (lf 7584211051))) (node (node (lf 43432789794827) (lf 1335380) (lf 9076870055333542608976) (lf 43432789794827)) (node (lf 9076653868811560468630) (lf 95662746484760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 138001997414448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329169461) (lf 1153011674626949142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12617678988) (lf 1135014320024813612) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 9298077834343338311710) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 666607513789169672) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 936856480001851424) (lf 3195139) (lf 3195139))) (node (node (lf 7046832165) (lf 12080021528) (lf 7046832165) (lf 7046832165)) (node (lf 118210990497927) (lf 9298077847537477845046) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 8781478916191355863048) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 9076689887159191650340) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 1153029269094957112) (lf 4764803079)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1130493676490096662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 882783596853985294) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 94568939094040) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1135007169977434136) (lf 3825639449) (lf 3825639449)) (node (lf 15034138824) (lf 891820483057057819) (lf 15034138824) (lf 15034138824)) (node (lf 135805995245751) (lf 7674728322658879438870) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122058542669966) (lf 100061195821110) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819226783) (lf 810742496564248620) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 747672307484590088) (lf 843811) (lf 843811)) (node (lf 3162383) (lf 1107999865461932064) (lf 3162383) (lf 3162383))) (node (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1135017065582329928) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033582820) (lf 1153030365385375752) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408201) (lf 882796790993518630) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 90119) (lf 3490133) (lf 8781587019075087368230) (lf 90119)) (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638077641) (lf 1130512367248523272) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 738667307924226060) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 4899151881) (lf 1597464) (lf 8707800059272789360708) (lf 4899151881)) (node (lf 134702591025301) (lf 138553498501216) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 138005084799008) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 81367081943060) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1135030259721961496) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 1130538760359821392) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1711436585663037532) (lf 90163174998048) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1026919682631049378) (lf 1080973874818842696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 7527136368864564609070) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117)) (node (lf 3277089) (lf 9076545771971115532324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3490145) (lf 891820483057057840) (lf 1597579)) (node (lf 131403384938639) (lf 12080283700) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1130533258238197772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 8781325797102559870990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 12885426211) (lf 1153049061244076102) (lf 1155085)) (node (lf 105015777091735) (lf 864785690750451736) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879364) (lf 1130504672680280102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 82466593570838) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143619768329) (lf 1134993975838007326) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389107765) (lf 810734799580200990) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 140754334695542) (lf 6510338127) (lf 6510338127)) (node (lf 210014103650366) (lf 114354578391072) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288653861) (lf 123151745450051) (lf 3288653861) (lf 3288653861)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 936823494652854280) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 8707691955289546227748) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 1099005860212703280) (lf 13221568645)) (node (lf 62126769446957) (lf 12885540928) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 1130538755930636302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960527) (lf 7674584203072756809742) (lf 7449960527) (lf 7449960527))) (node (node (lf 9961593105864873598982) (lf 14362001475) (lf 9076861061328427384936) (lf 9961593105864873598982)) (node (lf 3825655861) (lf 1135002771930857496) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 138004682096688) (lf 16577716439) (lf 16577716439)) (node (lf 1135041812513980596) (lf 1153012774138593302) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 120958896734348) (lf 918829992434565166) (lf 120958896734348) (lf 120958896734348)) (node (lf 532543) (lf 963857187447930910) (lf 532543) (lf 532543)) (node (lf 1585320401457250336) (lf 8707529810309797806088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3416479) (lf 1107993268392067104) (lf 3416479) (lf 3416479))) (node (node (lf 3825606665) (lf 13690830872) (lf 3825606665) (lf 3825606665)) (node (lf 963880284776317062) (lf 1135007169977630774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 8781587017975575740452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 8560226100085774745656) (lf 2617434119)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 1130531059885998102) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 1071934784022118414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 945853788350218387) (lf 107214463729688) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 466969) (lf 1080969471201902616) (lf 466969) (lf 466969)) (node (lf 761931) (lf 1130533261996294212) (lf 761931) (lf 761931)) (node (lf 135805928128694) (lf 8560181045397803286550) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 53330676293663) (lf 1008906383028650038) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779568176) (lf 819749695416352812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 891787497707929608) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 140753058463776) (lf 3293455) (lf 3293455))) (node (node (lf 59926672416805) (lf 117658348077086) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532526851584983048) (lf 1080976068271833164) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131957033566408) (lf 9002947931467330224136) (lf 131957033566408) (lf 131957033566408)) (node (lf 3440973) (lf 1062940778772693030) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 1153052357631524902) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 112161863598126) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1130534357481406472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 828739301008605196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 109960357789828) (lf 11544059948) (lf 8707908145663846449220) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 819741997224149016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 137999715532836) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 140747420729364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130537662458789992) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 1044925280483049504) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 963882476215304259) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7527172397661583638574) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 891802890870849572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3195235) (lf 140750642249776) (lf 1089541)) (node (lf 1071952929991475342) (lf 138550545711156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 140754333827084) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 738668406630514702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988683) (lf 13422362691) (lf 8707908152260916215888) (lf 11610988683)) (node (lf 135801968418983) (lf 94563637493784) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509764628) (lf 1130531060959739942) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 140747554947094) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338296188949) (lf 819749701120606252) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581245) (lf 7527136360068471586846) (lf 1581245) (lf 1581245)) (node (lf 778327) (lf 639585917098639368) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 135247849455648) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3825606695) (lf 138551552344148) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 900818887158333492) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1098953083654111240) (lf 7986864231) (lf 7986864231)) (node (lf 3506487) (lf 1153022670682914852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 140753326932016) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 131954281152576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 1130504671472320532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 9076536752677232869390) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86871016292486) (lf 15033983072) (lf 1153056760107286632) (lf 86871016292486)) (node (lf 3825655833) (lf 98961684070424) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 1130511270958104632) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 7305739397988488773654) (lf 2023543) (lf 2023543))) (node (node (lf 86441664234464075638292494) (lf 878307492533633076) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 6789077433839769534472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3383707) (lf 1062958370958917664) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786848202788) (lf 15033171992) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1646665) (lf 1080969471202017344) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8781532959386884407304) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 8707908128071660404772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 8781695115361749106744) (lf 10134560903)) (node (lf 93091568025198314593222676) (lf 14362001486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 140754333909014) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 8707800029585975410702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 107215269134360) (lf 12147925139) (lf 12147925139)) (node (lf 12416630964) (lf 112155421147160) (lf 12416630964) (lf 12416630964)) (node (lf 778267) (lf 140754334285892) (lf 778267) (lf 778267)) (node (lf 7986913385) (lf 8781587010278994346006) (lf 7986913385) (lf 7986913385))) (node (node (lf 319523) (lf 1135014320695902262) (lf 319523) (lf 319523)) (node (lf 11806208974138999439392) (lf 9298059827641410191404) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1990887) (lf 1071931485487104008) (lf 1990887) (lf 1990887)) (node (lf 3211543) (lf 1108016358136594464) (lf 3211543) (lf 3211543))) (node (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 1135024762163740750) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 140748628820006) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 891813885987192880) (lf 1335429)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1130481581190922252) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 8707691942095406694412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 11678277678) (lf 1153051260133146692) (lf 1006739467)) (node (lf 30239992635415) (lf 86866653331480) (lf 30239992635415) (lf 30239992635415)) (node (lf 102158438002440724053245970) (lf 1130517866685792292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 828743699055116308) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963857191810515078) (lf 819741998096760862) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 9297933719155262193694) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130534364192292972) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 91262686642208) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 918829987132964910) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 8707610875103090622472) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 1071946878650023972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 140750776483888) (lf 1409392645)) (node (lf 3288719405) (lf 12214452278) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 137998239137806) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368015970476) (lf 936826793187606542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 639011) (lf 8781713142954398154832) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 810743593928343576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 1130538757541249062) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566565) (lf 7674584207470803320854) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428896601853558792) (lf 107213927071788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091061) (lf 7527172388865490616350) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 9002650693891923230728) (lf 778271) (lf 778271)) (node (lf 141304157438144) (lf 1098979471933243424) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7046897703) (lf 1135039060579942512) (lf 7046897703) (lf 7046897703)) (node (lf 98531217785703672605851654) (lf 864791189248278582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 7305739390291907379208) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7305793459875714990136) (lf 1105927)) (node (lf 12282388627) (lf 13422461000) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 1130534358286712852) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 8560036925811680657422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 16912769148) (lf 1153056760509939822) (lf 783713206178758790)) (node (lf 35737953542169) (lf 100060793061400) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101255881) (lf 1130533261190987832) (lf 15101255881) (lf 15101255881)) (node (lf 974903) (lf 9002839852772854530070) (lf 974903) (lf 974903))) (node (node (lf 105014031999119) (lf 1135006070465912884) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 9297942734051098345516) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 8559964864919107715080) (lf 17248821457) (lf 17248821457)) (node (lf 3326217) (lf 1044949469739221024) (lf 3326217) (lf 3326217))) (node (node (lf 11745468587) (lf 95668115193886) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 918844280784126024) (lf 57729796874311) (lf 57729796874311)) (node (lf 860233) (lf 8560181037701221892104) (lf 860233) (lf 860233)) (node (lf 3260743) (lf 1153049058962374692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1153055657374416952) (lf 11208351879)) (node (lf 99517816152213) (lf 14362001492) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 107756703186971) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1153052356020912142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 17044108140563) (lf 13086916632) (lf 17044108140563) (lf 17044108140563)) (node (lf 499763) (lf 117653516173336) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1130534361642156102) (lf 1810643) (lf 1810643)) (node (lf 206716105818168) (lf 1153049058022850582) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1368227) (lf 963877535526600768) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1135001672419541036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 738665108900970504) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 140753998102560) (lf 3490073) (lf 3490073))) (node (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 1130485978969063432) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 1153022670817132582) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 1153030367398641702) (lf 90117)) (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012101) (lf 882780298318929928) (lf 15638012101) (lf 15638012101)) (node (lf 62129722662989) (lf 1153003977374351372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7305658333200028598407) (lf 13086916643) (lf 9002902928456405270596) (lf 7305658333200028598407)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078755400) (lf 138004279394336) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 6789077440436839301140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 131948912074776) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 1080981565829988376) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1130533262801600592) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1153055655092715542) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 109956397858883) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597575) (lf 3408225) (lf 1098979471933243440) (lf 1597575)) (node (lf 131403384971407) (lf 109963242962996) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1130504670935449612) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 675618012652552206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 13087703092) (lf 1153035867104346182) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 783720896249823256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 1130538757407031332) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 8707908119275567382548) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143619768341) (lf 86867056287774) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 783713201815928862) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 1130538762373087342) (lf 2072797) (lf 2072797)) (node (lf 210014640652382) (lf 1107976775717404704) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1035923583015338118) (lf 131954482479182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 1080959575597367342) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 828737101985349640) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 7305739405685070168100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 140751447654448) (lf 9463472261)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 1130531059349127182) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 738668407435853838) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789794823) (lf 688195) (lf 1153055658985029712) (lf 43432789794823)) (node (lf 1515577) (lf 95663149137944) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 138002668585008) (lf 14430134471) (lf 14430134471)) (node (lf 139104664576181) (lf 747680004737122326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14765162636) (lf 810743601377476654) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 963857187447881758) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 666607514862911496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 1044942872669356064) (lf 3219847) (lf 3219847))) (node (node (lf 3825508361) (lf 12214255640) (lf 3825508361) (lf 3825508361)) (node (lf 127007083520135) (lf 100061195911222) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 9002839845076273135624) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 1153030367264423972) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 7674737348549831868472) (lf 1543626759)) (node (lf 64324987412517) (lf 13690847308) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 1130494776001740822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 891790796242944014) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 95660598911000) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 918839882200645656) (lf 4362543129) (lf 4362543129)) (node (lf 1835208) (lf 1130512371275055172) (lf 1835208) (lf 1835208)) (node (lf 135805189939383) (lf 8707745990788493377558) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581552427150) (lf 107214598209590) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 74770012176392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 140751447654432) (lf 3211535) (lf 3211535))) (node (node (lf 8633859947400709554314) (lf 112160789856286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 112155823816780) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 8560226073697495678984) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457353) (lf 891803990382477350) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548871) (lf 3359063) (lf 8707908129171172032550) (lf 548871)) (node (lf 8707709974640019669132) (lf 100067235512366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 1130517864806744072) (lf 14027399305) (lf 14027399305)) (node (lf 68726792429613) (lf 6789140486433576091660) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205143286557491204) (lf 10940039198) (lf 8781587035567761784900) (lf 9740205143286557491204)) (node (lf 134702322458773) (lf 138554572243056) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 138005219033120) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 828743699054985236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171532435) (lf 774706001822973982) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1135039055815114776) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 140754334384208) (lf 1810525) (lf 1810525)) (node (lf 1711436585663037500) (lf 828752495148040224) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1026915284114751620) (lf 1135017070347386952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 864786791201767470) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9076536749378697986056) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3514795) (lf 936856480001851440) (lf 1335443)) (node (lf 131404458745999) (lf 117659824472116) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 1130534357749841932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 9002686725987477143566) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217674757) (lf 12886237248) (lf 9076861042636729712710) (lf 42334217674757)) (node (lf 101717107859607) (lf 900814488306286616) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 1130511269750145062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 828744798566613014) (lf 16443662515) (lf 16443662515))) (node (node (lf 31338296188951) (lf 1135014319085289502) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389107757) (lf 819741998834958366) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 7674476113383164837896) (lf 794719) (lf 794719)) (node (lf 1720439936224313406) (lf 127550328537120) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825524773) (lf 131948912214083) (lf 3825524773) (lf 3825524773)) (node (lf 8412634141899923931268) (lf 819754093865517108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 1044909887320358920) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 8781478931584518651940) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 140753058463792) (lf 10000375941)) (node (lf 7583834161) (lf 12885590080) (lf 7583834161) (lf 7583834161)) (node (lf 8117504253868195217548) (lf 140754333843470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 8560027918612425900046) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911371) (lf 14362894422) (lf 1153051262549065832) (lf 96217938911371)) (node (lf 4362543159) (lf 819754091852234776) (lf 4362543159) (lf 4362543159)) (node (lf 14967038103) (lf 138005084799024) (lf 14967038103) (lf 14967038103)) (node (lf 138554908754100) (lf 1044917583901753366) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1302559) (lf 107214061289518) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 1134993975838146590) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323032608) (lf 1153002877594271752) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3449251) (lf 140750642249760) (lf 3449251) (lf 3449251))) (node (node (lf 7046897713) (lf 639000) (lf 7046897713) (lf 7046897713)) (node (lf 1035937878814244998) (lf 8265105215404137693238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 9002947946860493013028) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 8707800052675719594040) (lf 4764917767)) (node (lf 64324987297813) (lf 131955086458956) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1130534358420930582) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 1107963581577953294) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 100066497314840) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1135012667535654936) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 1130534361507938372) (lf 761883) (lf 761883)) (node (lf 1112522164304265398) (lf 1153030366324899862) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 53330676293657) (lf 1080963977066709046) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568160) (lf 819749695819005996) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 936823494652723208) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 1099008059235991584) (lf 3326223) (lf 3326223))) (node (node (lf 59926672416781) (lf 123155906297886) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077006856) (lf 1135019264605585484) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 1071947978161651750) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1153055656166457382) (lf 1106053)) (node (lf 61026184060967) (lf 11677581358) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1130537656016338952) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091627) (lf 891789696731316236) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109960357789828) (lf 11543273516) (lf 8781695121958818873412) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 864777994168942616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1130504672546062372) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 738671705970737172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130538761970434152) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719069) (lf 1098968476816801824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691372583) (lf 963882483530252364) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 900815588220796974) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 7305658325498614562824) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 936838887815643172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3260771) (lf 936857579513495600) (lf 872488965)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 137998239006734) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 747675606019473422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472331) (lf 13423370312) (lf 8781695128555888640080) (lf 13758472331)) (node (lf 135802505322663) (lf 963864884028997656) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1130533259983028262) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 738672805482364950) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 878307491996762156) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 864777995108745246) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 6789041405042750504968) (lf 6376054815) (lf 6376054815)) (node (lf 141303419248833) (lf 17180262432) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3288653833) (lf 1135024762163740739) (lf 3288653833) (lf 3288653833)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1107960283043069960) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 7674728330355460833316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1108016358136594480) (lf 13221666949)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 1130517865612050452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 1153011674090078222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 16107462768) (lf 9003083094431732973676) (lf 95667109314694)) (node (lf 466999) (lf 1080962874132037656) (lf 466999) (lf 466999)) (node (lf 118211661586583) (lf 1130512370469748792) (lf 118211661586583) (lf 118211661586583)) (node (lf 974963) (lf 7674674279463350894614) (lf 974963) (lf 974963))) (node (node (lf 86441664369572614550798358) (lf 900818886352986164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516143) (lf 7527055302971760164908) (lf 516143) (lf 516143)) (node (lf 15101305041) (lf 7231799291609604079624) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 1071965570347876384) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 16107044888) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 963875879145603136) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161895) (lf 9002893888271801679880) (lf 7584161895) (lf 7584161895)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 1153049060304551992) (lf 11208302727)) (node (lf 101716973740197) (lf 15033172046) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 137999715434528) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 8781587005880947834894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925125) (lf 112155286855704) (lf 12147925125) (lf 12147925125)) (node (lf 12886417590) (lf 1008918473160097816) (lf 12886417590) (lf 12886417590)) (node (lf 680011) (lf 1130517868967493702) (lf 680011) (lf 680011)) (node (lf 7986913337) (lf 9076734915458884042774) (lf 7986913337) (lf 7986913337))) (node (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 918828887621337132) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 1107960283042938888) (lf 1892547) (lf 1892547)) (node (lf 3227927) (lf 140753461166112) (lf 3227927) (lf 3227927))) (node (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 1135039055815114836) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 1153049057083326472) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 7305739406784581795878) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 936849882931986480) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 131953073193006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 1130484879725854732) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1153022669072302092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 11677491246) (lf 8560226107782356140102) (lf 2885804043)) (node (lf 65424633159703) (lf 86867055984664) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1130531060825522212) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 140747420860436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870386419851410) (lf 878301993499017246) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 6641611579735509680158) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 828753594659684384) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005338427527) (lf 1135019264605519939) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115943860034904130) (lf 8855355985369596788782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 1098968476816900132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1044949469739221040) (lf 2483134469)) (node (lf 35737416622125) (lf 12214501430) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 1130504671069667342) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 1071934784021987342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758734477) (lf 1335374) (lf 9003074071839315427408) (lf 13758734477)) (node (lf 9076653869361651925142) (lf 819750793317302296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 140754334040102) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566549) (lf 8560027923010472411158) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428900450345582600) (lf 94563637682220) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548461) (lf 900806792127774750) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 9076437670186895654920) (lf 15101321431) (lf 15101321431)) (node (lf 141303352131776) (lf 1107986671322202144) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7046750217) (lf 10603446296) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 864791189650931766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 7674674271766769500168) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 8707755005684329529380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 7674728341350577111096) (lf 1006706695)) (node (lf 16308953267) (lf 117661166649416) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 1130537656821645332) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 8781397854696597929998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 16912449603) (lf 1153056760912593012) (lf 1204243)) (node (lf 4362543157) (lf 100061195714584) (lf 4362543157) (lf 4362543157)) (node (lf 15034138824) (lf 1130534360702631992) (lf 15034138824) (lf 15034138824)) (node (lf 7986798679) (lf 9076626829067826954262) (lf 7986798679) (lf 7986798679))) (node (node (lf 104464276177038) (lf 864791194952532022) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 8707538817509052563464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 1062963868517138464) (lf 3178765) (lf 3178765))) (node (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 8855355999663247949896) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 8707754990291166740488) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 9076861023945032040484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1153056756886061112) (lf 13355835527)) (node (lf 134702322573477) (lf 15033172052) (lf 134702322573477) (lf 134702322573477)) (node (lf 101553901350691461298487368) (lf 138001863180320) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577312605488510992432) (lf 1153055654555844622) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 17044108140551) (lf 117653516083224) (lf 17044108140551) (lf 17044108140551)) (node (lf 499755) (lf 131948912164888) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1130537660177088582) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825528) (lf 9076861016248450646038) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 7527082325669036064814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 747687701318516772) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 1130493675550572552) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 9076870015751124008968) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244369) (lf 7305793449980110340134) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 8560226090190170095654) (lf 286725)) (node (lf 1062952877763674276) (lf 131952938975276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13490495625) (lf 1130511267736879112) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 828739301008474124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1122313) (lf 1335320) (lf 1153030369411907652) (lf 1122313)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 138004547862560) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363565) (lf 8707538824106122330132) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517438318590189256710) (lf 138546787147800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417835) (lf 1135024762163740696) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1153056754604359702) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 109964249645128) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 8855256906177794457646) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 8707601867903835865096) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3440993) (lf 1107986671322202160) (lf 1204363)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 1130517865075179532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 6789077437138304417806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 12215148598) (lf 8707908146763358076998) (lf 13624270987)) (node (lf 101717107957927) (lf 810742494416699416) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 140754334023716) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896979) (lf 9076861015148939018260) (lf 7986896979) (lf 7986896979))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 783713202218582046) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 140754334629998) (lf 1826911) (lf 1826911)) (node (lf 210014640652350) (lf 140748628738080) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1035927981061849222) (lf 138551552344142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 1135002771931119662) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 882780298319101960) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 1062977062656868400) (lf 10000343173)) (node (lf 4362477613) (lf 109964048269376) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1130534357884059662) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 6789140487533087719438) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863667727) (lf 1597524) (lf 1153056758496673872) (lf 43433863667727)) (node (lf 35737953558581) (lf 1008901980485435416) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 138004279394352) (lf 14430134423) (lf 14430134423)) (node (lf 139104664461493) (lf 8560036930209727168534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14765490324) (lf 819750800632234030) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 1080950779504345118) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348640) (lf 6789068426640514777096) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260675) (lf 1062957271447273504) (lf 3260675) (lf 3260675))) (node (node (lf 7046897701) (lf 12885426200) (lf 7046897701) (lf 7046897701)) (node (lf 127008023044231) (lf 963870381587415094) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 9076626821371245559816) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 8560226089090658467876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8560181064089500958776) (lf 2617368583)) (node (lf 31339638464533) (lf 13690896460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 137998776008726) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 936826793187737614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 95668450738200) (lf 14161191059) (lf 14161191059)) (node (lf 532537) (lf 105558351282200) (lf 532537) (lf 532537)) (node (lf 778333) (lf 1130517868833275972) (lf 778333) (lf 778333)) (node (lf 135805928259798) (lf 1153029266813255702) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 35736342749209) (lf 963870386754863158) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 7084369473998944649260) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892581) (lf 828737101985218568) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 1062977062656868384) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 10603839518) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1080976068271784012) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 8707800026287440527368) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375437) (lf 936839987327270950) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 1153049059096592422) (lf 286731)) (node (lf 1062952877763625100) (lf 105564793733166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 1130531058946473992) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 7305649320498383061004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9195012228) (lf 10603749406) (lf 9002947964452679057476) (lf 9195012228)) (node (lf 6936804533563976614036) (lf 774706000279355416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 17181925408) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363537) (lf 1062930883167911956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782145171) (lf 878296495940796446) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585662906428) (lf 891802890870751264) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1026919682161262724) (lf 112163272900684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 864786791604420654) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 828752495148138532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1044942872669356080) (lf 1597587)) (node (lf 855780147877691534) (lf 123157382692916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 1130537656284774412) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 9076473702282449567758) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797121270128132100) (lf 12885450816) (lf 1153051260267364422) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 918828887084204056) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 1130512369261789222) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 1062931982679539734) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 783720896249823267) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 819741999237611550) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 6051171642093026263048) (lf 6510338079) (lf 6510338079)) (node (lf 141304224686305) (lf 130849266073632) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 2617548809) (lf 131954482479188) (lf 2617548809) (lf 2617548809)) (node (lf 1026930679425286276) (lf 864790089736650804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1062924286098276360) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 9002839860469435924516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 1071986461069115440) (lf 11074117765)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1130493676355878932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 8781388847497343172622) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911367) (lf 15033720928) (lf 9076870068527682142312) (lf 96217938911367)) (node (lf 35737953558553) (lf 864790088797028376) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 138005219033136) (lf 16577650887) (lf 16577650887)) (node (lf 134706416615604) (lf 1107967979624464406) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 18144022421519) (lf 1008901984982138926) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 9298167906335885885470) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 675614713043927048) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 936857579513495584) (lf 3482023) (lf 3482023))) (node (node (lf 7046832137) (lf 688152) (lf 7046832137) (lf 7046832137)) (node (lf 8486466154191170060422) (lf 918839882334961728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 8560172030501967134728) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 9076734923155465437220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 8781587028970692018232) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 138552156323916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 1130537656955863062) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 140747018207246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 105564055535640) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 918844280247222296) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 1130537660042870852) (lf 778323) (lf 778323)) (node (lf 135805122822326) (lf 8560226081394077073430) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1297071879269629976) (lf 1080971125167358006) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 11806208975238779502624) (lf 7527172396562072010796) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876131) (lf 1044909887320227848) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 1108015258624950304) (lf 3195157) (lf 3195157))) (node (node (lf 59926403915789) (lf 131951999451166) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 131948912214094) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 1098969576328527910) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1153056755678101542) (lf 1138821)) (node (lf 61026184060943) (lf 11677630510) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 1130538755527983112) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873101) (lf 936825693676109836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13422895238) (lf 13087637548) (lf 1153049061109858372) (lf 13422895238)) (node (lf 1499191) (lf 900806791724777496) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 1130511269615927332) (lf 7718215763) (lf 7718215763)) (node (lf 141303419314385) (lf 7305649324896429572116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118209782145159) (lf 810734798842003486) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 774706002561171486) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 140754334580840) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 1107975676205760544) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120685952352403462) (lf 1008918473160097859) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 8855337970971087274030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 7674593206973476683784) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 1044925280483147812) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1044943972181000240) (lf 1409359877)) (node (lf 1071961176664227982) (lf 109963377180726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 1130493675953225742) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 78068547059726) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 13690830915) (lf 9003056057440805912656) (lf 11610988677)) (node (lf 135801968320663) (lf 1080958476085461016) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1130534359494672422) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566579) (lf 6789140491931134230550) (lf 8389566579) (lf 8389566579))) (node (node (lf 31338296188937) (lf 900827139401121836) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058221) (lf 864777995511398430) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 8559928836122088685576) (lf 778319) (lf 778319)) (node (lf 141304157569248) (lf 891813885987192864) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 7046832167) (lf 1135024766928781398) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821735768226848834) (lf 918833285265195060) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 140746615554056) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 8560172045895129923620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 140753461166128) (lf 13221798021)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 44535523139655) (lf 1130531059751780372) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192058031) (lf 747675606690611214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95668115988618) (lf 16107044931) (lf 9076870070726705397868) (lf 95668115988618)) (node (lf 3825655833) (lf 864791188308672536) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 1130517868027969592) (lf 135804116164759) (lf 135804116164759)) (node (lf 974951) (lf 8560117995003019984918) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550798350) (lf 98961684193332) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516127) (lf 783720898397323308) (lf 516127) (lf 516127)) (node (lf 17248821469) (lf 7305586267904576503816) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 1107994367903711264) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 16912449560) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1135012667535818816) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1153029265873731592) (lf 7584161865) (lf 7584161865)) (node (lf 3211591) (lf 9003056033251550101540) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 9003074058645175894072) (lf 13355786375)) (node (lf 101716973740181) (lf 16107044942) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 137999849668640) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 1153049057485979662) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 98966046916740) (lf 5235040280) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886417588) (lf 1080976068271767576) (lf 12886417588) (lf 12886417588)) (node (lf 12765570287955020955674) (lf 1130531063107223622) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986815033) (lf 1153035863883120662) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 107215269249088) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 9298077842039919706156) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 140746615422984) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 1108019656671526944) (lf 3277079) (lf 3277079))) (node (node (lf 90673421238057828838834188) (lf 100067101294636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 1130480481410842632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8781713103371979554824) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 7674674288259443916838) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1044936275599491120) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 138550143057966) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 8707754992490189996044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 13087653934) (lf 8707800060372300988486) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 963857187447488536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1130533259848810532) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837136) (lf 9002839851673342902292) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 963870385950048390) (lf 878307491057238046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004373065187498) (lf 6715398556030482104350) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 1130538762238869612) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 936839987327189024) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875298439) (lf 1135019269370642508) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9002758780282980319240) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1107975676205858852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 1062963868517138480) (lf 4630618117)) (node (lf 62125695688749) (lf 117659958689846) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 1130511268139532302) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 1107963581577822222) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 639043) (lf 9076861048134287851600) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 864786790262095896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 138001057775664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 8781388851895389683734) (lf 8389566517) (lf 8389566517))) (node (node (lf 253979) (lf 1080971124496269356) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 918821190637289502) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1152999579059339272) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 140749836845088) (lf 3162371) (lf 3162371))) (node (node (lf 3825606693) (lf 11543085080) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821735768159698950) (lf 7896107283534492270646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 8781541981979301953572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 8560172056890246201400) (lf 1543577607)) (node (lf 16308920467) (lf 123158724870216) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 140754333892628) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436268718) (lf 1153012773601722382) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 963870381587218456) (lf 3825639449) (lf 3825639449)) (node (lf 1835222) (lf 1130537659237564472) (lf 1835222) (lf 1835222)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 122056462221454) (lf 878307492667850806) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 8781325793804024987656) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 1071971067906097184) (lf 3195149) (lf 3195149))) (node (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 8781541966586139164680) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 9076870031144286797860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 7674737355146901635140) (lf 11208417415)) (node (lf 134702322573461) (lf 16107044948) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632502292552) (lf 108856349032475) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13577312605488510795824) (lf 1153056754067488782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 30238650343447) (lf 117660831105048) (lf 30238650343447) (lf 30238650343447)) (node (lf 499739) (lf 138546787237912) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1130538759688732742) (lf 2056413) (lf 2056413)) (node (lf 206716105719864) (lf 1153051257046138902) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 7527091332868290822190) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 7231862342004387381256) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))) (node (node (lf 103915460010125) (lf 11543363628) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1130494775062216712) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1153052355618258952) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195219) (lf 8560172046994641551398) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 8707800042780114944038) (lf 548869)) (node (lf 1062944631225090188) (lf 138550008840236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 891787497707888648) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1107962482066194444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677795335) (lf 548888) (lf 8560226106682844512324) (lf 1677795335)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 138004682096672) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 1153003977911222292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546404981246148614) (lf 138551552344088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455200006170) (lf 1080987063388209176) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1130537660848177232) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 747687700647411744) (lf 2072701) (lf 2072701))) (node (node (lf 810742502000967812) (lf 109956800512067) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 9297978763947629002798) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181)) (node (lf 3244321) (lf 9002758795676143108132) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3473761) (lf 140749836845104) (lf 1335435)) (node (lf 131404458746023) (lf 12080234548) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 1130531059214909452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 8559964868217642598414) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 909820592747806859) (lf 13087719478) (lf 9003056051943247773766) (lf 909820592747806859)) (node (lf 105015777091751) (lf 819749693805658136) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 137999849750566) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 747680004065984534) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 1080950779504255006) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 9297942726354516951070) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 140754334679156) (lf 6510338135) (lf 6510338135)) (node (lf 210014640521278) (lf 101158828245024) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8486322024707295297670) (lf 117660831105108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878649893058) (lf 1135002771931168814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 891787497708060680) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 8560118002699601379364) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 1071984262045827120) (lf 11074084997)) (node (lf 7583703085) (lf 112163071557696) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629901) (lf 1130537656418992142) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 7305649321597894688782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105863866925062) (lf 14362001443) (lf 8781713156148537688168) (lf 9961593105863866925062)) (node (lf 31339772813337) (lf 1080959575597105176) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038151) (lf 138004547862576) (lf 14967038151) (lf 14967038151)) (node (lf 138554908754148) (lf 9076545764274534137878) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14765490316) (lf 864786790262095907) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 1134993975838097438) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 8559955857719852957704) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 1071964470836232224) (lf 3293443) (lf 3293443))) (node (node (lf 7046733833) (lf 13422362648) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575462789314) (lf 1080963973643878454) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8707800041680603316260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 1153030368606601272) (lf 4764852231)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 1130504671606538262) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 1044913185855242254) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 98966985670680) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 105558753935384) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (node (lf 135805928259766) (lf 7674737329858134196246) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 53328528793625) (lf 963877534855512118) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953509409) (lf 7527091331768779194412) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 882780298318970888) (lf 1925349) (lf 1925349)) (node (lf 3260687) (lf 1108013059601661984) (lf 3260687) (lf 3260687))) (node (node (lf 26941055082509) (lf 10603888670) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077023300) (lf 1135019264605536332) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131957033582792) (lf 8781587002582412951560) (lf 131957033582792) (lf 131957033582792)) (node (lf 3391821) (lf 1044926379994775590) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 9076861025044543668262) (lf 548883)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 1130533257969762312) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630988) (lf 7674584201973245181964) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109960357789828) (lf 13087522846) (lf 1153035866970128452) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 783713199668314136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 1130494776941264932) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419347177) (lf 1107966880112705556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 6715389548831227346974) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130534363923857512) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585126035516) (lf 936838887815544864) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 8412526040113556504708) (lf 112155823800387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 747672308155727880) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 882795691481890852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 1071964470836232240) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 131953475846196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323595) (lf 1130538755796418572) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1153003977508569102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1207006484530044932) (lf 13087801408) (lf 1153056757825585222) (lf 1207006484530044932)) (node (lf 135802102669463) (lf 94563234840600) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 1130517866820010022) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880243) (lf 1107967979624333334) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619751945) (lf 810742501865848876) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 9297978755151535980574) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 6124958618387998687240) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686273) (lf 134148203610144) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7046750245) (lf 138546787287107) (lf 7046750245) (lf 7046750245)) (node (lf 1026932878448541828) (lf 9298023803242437673012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1071931485487235080) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 9076626836764408348708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 1108015258624950320) (lf 13221601413)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 137998641790996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 9002749776382260445198) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 15033172035) (lf 1153055660595642472) (lf 783713206178758790)) (node (lf 4362543159) (lf 98961281417240) (lf 4362543159) (lf 4362543159)) (node (lf 14430036119) (lf 17181925424) (lf 14430036119) (lf 14430036119)) (node (lf 138554908639412) (lf 140747555078166) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 52229017165839) (lf 1135002774548742190) (lf 52229017165839) (lf 52229017165839)) (node (lf 516151) (lf 6715398563727063498796) (lf 516151) (lf 516151)) (node (lf 17248821471) (lf 675614714117668872) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 1044943972181000224) (lf 3547567) (lf 3547567))) (node (node (lf 7046897673) (lf 14362001432) (lf 7046897673) (lf 7046897673)) (node (lf 1035945575395639430) (lf 105558754050112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 8707745983091911983112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 1153035864822644772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 1153035866164822072) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 688206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434569) (lf 1130538756467507222) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 8707745986390446866446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836929063844724740) (lf 105557613084696) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105565532897460) (lf 1135017065582231576) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 1130538759554515012) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 8707800033984021921814) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 1135007169977540662) (lf 303139) (lf 303139)) (node (lf 11806208975238511067168) (lf 900814488709169196) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925351) (lf 1062924286098145288) (lf 1925351) (lf 1925351)) (node (lf 3162391) (lf 140753326932000) (lf 3162391) (lf 3162391))) (node (node (lf 90671650296583557193433100) (lf 138549069316126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 138546787287118) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8781695088973470040072) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 1107976775717486630) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 882806686598234160) (lf 1204357)) (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 140754333794312) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 140746883989516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13422895236) (lf 11677319203) (lf 9076861041537218084932) (lf 13422895236)) (node (lf 65424767508503) (lf 918821190502694936) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1130512369127571492) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107210014928) (lf 7674584206371291693076) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 774706002963824670) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1071986461069115419) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 140748494503968) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 1080976068271767619) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 918829986730311726) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 3309867) (lf 1062939679261065252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1062958370958917680) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 112162400469046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 1130494775464869902) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 891790796242812942) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 13691805772) (lf 1153049061915164752) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 1135001672419213336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 7305649325995941199894) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330428900450345598996) (lf 918841537910636588) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548469) (lf 9298023791147809767454) (lf 1548469) (lf 1548469)) (node (lf 6375989279) (lf 8707502788712033533960) (lf 6375989279) (lf 6375989279)) (node (lf 141304157569216) (lf 1044936275599491104) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 3825524745) (lf 1135030264486920288) (lf 3825524745) (lf 3825524745)) (node (lf 98530627489893313900199942) (lf 1135006070466002996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 140753998102576) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 13422411848) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 1130533258775068692) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 7674593210272011567118) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95668115988614) (lf 16107724912) (lf 1153056760375722092) (lf 95668115988614)) (node (lf 4362543157) (lf 900819985864507416) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130531062167699512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 8781478923887937257494) (lf 974935) (lf 974935))) (node (node (lf 86441664369572064459407374) (lf 107214463991860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 783720898799976492) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 7674521149379438624776) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227913) (lf 140750776483872) (lf 3227913) (lf 3227913))) (node (node (lf 90068884478223274941366282) (lf 94568603549726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 918844280381472840) (lf 40136939708425) (lf 40136939708425)) (node (lf 925801) (lf 7674737322161552801800) (lf 925801) (lf 925801)) (node (lf 3227975) (lf 9076843009546522525732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 9076861034940148318264) (lf 10134610055)) (node (lf 134702591025331) (lf 16912449614) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 16844718112) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 9076861011850404134926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 5637693464) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 5637783576) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (node (lf 7852597305) (lf 9076843001849941131286) (lf 7852597305) (lf 7852597305))) (node (node (lf 1351843) (lf 105558753960000) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 963864884029325356) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 140753863868448) (lf 3424537) (lf 3424537))) (node (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 1130481580922486792) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 9076861008551869251592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 8560118003799113007142) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1062950674377408560) (lf 1204359)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 1130494775330652172) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 9076861010750892507148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 12080930868) (lf 8781587036667273412678) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 1080950779503951896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 1130534359360454692) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731804368) (lf 1153029266679037972) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 963870386419851398) (lf 900827138461597726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 7084333437505344225310) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 140754334613612) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 1044926379994693664) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819750800901554310) (lf 13086916686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 95663149400110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9076545756577952743432) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 140748494602276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 1071971067906097200) (lf 4630683653)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 1130512367651176462) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 140747018076174) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1597518) (lf 1153051260938453072) (lf 1171471)) (node (lf 9076653869361651826838) (lf 918829986595848216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 138001863180336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 9076536757075279380502) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684796045) (lf 1135001675037114412) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 918821191039942686) (lf 2072765) (lf 2072765)) (node (lf 14967038111) (lf 5534689829625983565832) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 891820483057057824) (lf 3187075) (lf 3187075))) (node (node (lf 3288637449) (lf 11677319192) (lf 3288637449) (lf 3288637449)) (node (lf 127008023060679) (lf 918834384776822838) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 8707691939896383438856) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 9002902910864219226148) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 9002893914660080746552) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 131954818023496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 137998775877654) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 828740400520232974) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3422740499) (lf 86865915133976) (lf 3422740499) (lf 3422740499)) (node (lf 466997) (lf 1080963973643681816) (lf 466997) (lf 466997)) (node (lf 1753288) (lf 140754334187576) (lf 1753288) (lf 1753288)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575))) (node (node (lf 122058542669974) (lf 107214598160438) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 810742496161595436) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 1153003977105915912) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1098992666072973344) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1080973869248528456) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 9002902895471056437256) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375433) (lf 828753594659766310) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 103916265447589) (lf 16912449620) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226540220488) (lf 138001997414432) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488242360368) (lf 675621310113693716) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47830836387863) (lf 123151745310744) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 131948912214040) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 140754334302278) (lf 1827019) (lf 1827019)) (node (lf 206715971502136) (lf 9076870023447705403414) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 819750794927980590) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 7305649318299359805448) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 130304812884133) (lf 11543412780) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 137997836484616) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478765) (lf 1153055654153191432) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277139) (lf 1153029267886997542) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p33843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a92ac59f23a9494e1c5910ea4a304a478747d9870a0eec08287758eea1f62927c5b7096e0eea1e6c07101250afe2e4807507990af615e8311057d49360219222a497164c2f2476590aa1d92924c4cf0799491e00b8013022d49160098118878f0e341e34775908e1dd2921c40f0129490603d83caa2db02048b6523f899a0f1a5d7d23f175e0cac5ad523f864a0c841918b62823f010c046801d0179046e08f801f023548f616b86cea47705dc02681868d9f0ba41728acc8d971b3c2b486ca8c7b009405991148c7318f42b38638a473146c245872d0ab548de242851908a548d6437879b90a61e6a919c14301c24452918c309245f14f40b041a786be0d840d3522d86ba0ada915c0e1023148a62b285670cb11fc632784630fce21ac3f8522781c203d2912c09d01a5488e04e80bc8ddb1c0439c46e98dd215c43765221a07a40fc332903aa43f18c439a5125a24a142290ec1790b96069a90dc35922fd1ede44083070f8e1eda90cc29f10f61ebe42e87aea42f0e2c2cf83aea42b159432c52138716168c1d75211813a03420edc17b03b600ba907c5bb0cad48361ac8376a41700842c052098b720ee61c283b8a40f0e1403683baa40b094c18e520382f2171c2c0405f80be0184800520181ce131425051ff8b8e01cc0d151fda3fa28c435d8a28a3fb1af435f8a7ea3f7478c3fb51f98fa6218c3a9487590ea21dc40051f78de232228fac01f004a03428f9cccb0de233328f8c6f11a11316e0ec822c84cb33741328c5aa3df12a48f6c86d100b217440251d58716101402483ac8d5b160438186ad0a1143f62cc86850e2218cc87e844523aa18d28f5c4030bbd47a62dd85e090d30d141b4474990d21d24411854490b721b437c874b8e96216a8f3c5110e1147961c1839c876b0e141da51e390c61f4a8f0d1e123c63c7c0d48f10a3c707040da8f06a3c33c2479581af1e313a0e0978129026a3a0a8efc22d0cb547764e789c3020626ea8edc4d709bd47662dd85dea1fb1a142cc87110c6a18cc38886850e6a15542a78737065e16648ed844b0a0e035c8a990fd228607648ec51db8b3210dc35486c6a3b31b2413b831ca3af0e0c2c383df0739475639b832f01ae454c87e914303b21b241438202a3a7057c1b080d6a3a3104c2878426a38b47142a251cf827a0d3407e8152a39b04f41a880c502a9469e1a291a6a3971b5c39151c98656183438751c78a8e47161b691c3905220ac3e151c18a1a150a38ec51f0e390e06380871b0e3a1a9c2cc858086ff05dc02385a1050e063204bc38106120dfa04ac097002602528dfc05307511d0e00887430e8146f62f9841aa377028421880bc89ab135428451b98a8e46de39491b5a1de20823bbc85d0eed46ce2ca83a6a36305e415581a4a35f028c10f80cea35b164c2f051ab84b60c728d4c2530571469e192836ca34b014c07a51a381c204728ccc38d233146861f79196a33f0764101476d90ca1db2420c863108146762d180550755466e40f87cea333133c1f983c8a32f16fc8c6519581c60c728c9c0a501a14646284830f029116ae2d485ab20a5463e1c683c8a31b0e341e551898b8a17341175181871a46223bdd1810ef5442631f82328f031d343c047f3a2121fca8c5c5ed0cad46262e683caa30f05e40d3518581c2045a8c1c51d21bd460643b8820a2ff0764119517d8b920f3e1c683cea2f70e342e683cea2f30cc41be51778a32121422551758f9a1d7e42a875e907b0ccc1be47ef90ee1fba3d4c85510791d3e3a787a8a2e7146c19c91718e021c728b7c8650f9545b62e681a4a2d720f442a87cc901721dc405474d8e9a1fca3ccc86b0f3145a687c8822a2cf202c43b8866902720ac409480f8e96203a3d8c81310561ec28b2c52122c70cc40a35161865e44e2870c52121c1457e291833f028d457635e83290e19456e1988376a2b3175c0c08f94a2af45442f68634a2ab43bc393467da29219f2354c7030d5214222f4c1d9045d179e2f385650bd1454e2b885770cad45462b285670cad453e29a90fea29b170c373514b8cfe452643a8877109921463a68850a28f43bc43351458a6a190c3915143865e0dda8a0c2c1227f0c5c11b513d816e051a89dc17b02fa0c7289bd13706d544e60ec8208a26f438c39450e78c86439a89ac4190a1144ce380833d0c621c7a898c5d70cfd44be03b80d08ea31d443d5829ea2270d0c889512da2320daa895d11906d144a6192832316e1449e0668160a24b039c0af47a390d61e8a891c38f07221422890c4930959447e24984bca23b094c88dc1d9066a0c7288cd0f90f79445e52b80c513c144560a38143066e03d2889c24f053d44462c985dea21f167c1d6478b90c61e2a32fc7270cbb438c1b740d78cba15bc32f40d581aa007406b510d91020da43e2c74f0f89442e32286d90e4920be32185350db21c8a39fc73f105e158a884c85310f9441e3949105843621f43cec8530f39440e32291018a721ca287fc6430e5143f61ac8736a1f7038401750f990d621a287bc06f01a143d63dd90f390ee1dea878c87f0f0720ac3c150ef90ee21d2876c4e908c543ae1968376a1d30cd410250e7869214d439490e586da438e43a88770f75438605d90df8676051a1b8c4710a52151a1b7c37105ee0dba2a5c417089115262a584e50a914376166834306dd) (ReplayFast.packedGroup 6 0x6941cec5cd07f6463215fc5c523190ad61fd838d099a0afa0d2c83b00623edc3ec81a507aa3ecc92a8fcb0dee1bc47e48fa4834b3e4c01888311f9a06940da8f8084ef17b431941a58fb20ad47d287751d2e20ec01886f11f9649547d9803f1f9e1d040388fb7070a32640bc923f05561f5417982f1033e0694432837306ea09dc2b885730aca15bc3e5831d073a077c934841d0d8e106c38984ca90630ad47d288310fb10ad617482b48fb30ad475c92a91f264a643ec8f80a53320ec022928b80e6023293cc59b251544761ae911c844f01cc0bc91ff0b8e08841139278a47f20ec7248fcd00e600c47db85ad070a0eec92784b31d720aac9344e4980e61f4a15ac2b524911e4e3dc87928fb306d4018477590760114018807101c2498c7e586f11f9a0abc26891a2856b20ec3ec80451f6e00c403982b51d7248fc7d287d3256a3f3420286f11f663f2c14482f101ea0a5406d8774856b00c47248fa50dea3f342e584d105694a0e29092818832113a93cc1a524ef0a9418e4741907600c42c185870e811f663ec9249a4923e02935c5c30dc9492601881b51f253f264188fcc9e1f012420283cc8fb320ec0398fb700621f641e883d5012601247d947d99076492403987d31f9a05e474b80311f6e16b464c86f11f9649547d98e491d72037425b87d90eea0a540cf82f105e60cb413b8359063a3c3c10f92ae9c9300c441d80730fa63f343788fcb02f23edc64c82ab033e069417882f30b8e0cb413b83591f920c7410f8e4908be1b6456c52699076047400b808ca4cf029406951b98a5646e2928c08d002a034a924cfa5247f00c40e58f929f8f05e40d3815a9f8b0ab4179463d8a4218f23e9c1790fa5383e2e4923e9b03208c401c86b1005212e040917a908b0394284439f87060e7a15ac2b5108920ee41d8f92908b00c437b86eb0d4e3f2a421c07b079d20ee6c081cd006120c6157926a8fa7172c93c476b8d4e0f2e2e586e4820b028426540319f8a04142df838d00620f443b583cb1b011dae940876a8f9f01fc924476b9f8a04142df838d00620f443b58f808f2317ac328878f8ac6210c43288308f0f16fc1c683cb80ea0f2a3b5c0810795041608280591f6e0e147e287911b0201c4039806f1d723e0472481710b721dac2dd85bd1f923f3410c845f096e0a6c3c3476b9f261e446c08fc500623edc1e885e50b223f1c2f3810500de39240398f8100e23ae402c9267077b08442dc8171070a117c3e78845109621543dc87d70f1e1dac1de8195020603223e7c45f0bd619a43284791820a00c47db83d71f663f141e88595075b008c00983ac8f1b219441d4787832a1e441de4105820a3eda3b0c8630ec10ace42a8844820b0e1401883d11f8a3e4c3c385e7256a024c3318e970092010c7d98e0f020a169c2e085bb0b7a3e047e48fcd02e2084c03686d9032a1e34432883b05661ece0f5858b08464a32082c03107a23f142f386630bca160c2c88fc703d6108c08287cf103e20fc30885eb24cd1e1e7c98fc51b021e1c2e081b31f011e1e6c08fc500620f441eb927d1f651dbe2ca9268820b16547d98583020a00fc1d040af83d602ba3a9c8770f660c1a018c7d3006201d46c08081250500c63e98fc51f6e00c40398f8100de01c402c8f931c923ae410885b902e2103c9528195052a0a6c7e685bd0bca15a43734741a3aa3eca018cfc50fa600c47c092811b0104162ca859324ee3eca018cd8100fa3ae49288741006201e4724807d1d7217047db805900420e1464c808b0eb21ee43ee924f0ac23f347e482ad05e20bcc0d0832d06b2088418e827504ae3a5c37584b3006a0374082808a8e831d0403992988e8336047d2874100fa06dc7c047419f4a06dc7c08fa51d7204b4018805900f23924787814d01161d5c42a878702da0d9c7c945618b66117c1dc41058ea6218c3b787590f721f743aa88650e820e141dd8105076e15840608010a56f0d6c0ad52b5808a023a959c38d0b7e0ff41e5516d82f245b2958c04501194abe0a68e48a5533a5c0918f0e8fa73f143e98d81081e4aa2956c53f25570d6c0b052a9a52e024c02281430a3a138a953c38b07594a961c287930f721f741dd84b309bd4a8e06392a18eca1f5a94fc5bd0bc14a761988140a5333e0494c8fa4a5370c5c116529983623e4a94bc04301214a56186822ca5271704203927ca5170e2c027928aa5231344157811aa51f0a0413a831ca51b17ac30852498b7e0e341fc92488f231e443ed528b888a0eaa221c443086a142293bc4a71f950ace93b8fc685630ac4159831c8fa71f4c7e2528990ca20c42b1528782f20692942c5bf07de49f62ca85e48fa749cc7db927d1f4a1f4c941cf81250306cc7c9527f85121b323e9c061070a05e42e091b1034a3ae41568fcd249e1f4c431875300c200c4928808aa4fb07247c9527b8426194293cc2ad034949a61c59268a4ef1a3c7e7527583c20c72939c5bf071a0fe41e552718d4e1b92934c05324d149be2e091b0a4db0ad4935c4d10dd100c601880371f660e2c2ca926988060eb2933cfc90d123f3a887c0130046443a932d16f0fa9498e14480f48f23207c3c8526189fe11228a6c5c3229a497e2bb8658a4bb170c377925b8aee1982265c4cb24b3131428452578c6a15dc3635181810246023bac38300d60f5425b924f0eea)) (q (ReplayFast.packedGroup 6 0x2e84033845900e6137c1e880c90b8e3ecc943820f055620ac10683b9076e16b436d8fd6841b019c22c87d70eca46f441b8eba819300c4033845901923e747ee8561042a1f5c3b2820d237a3afa064c06708b216dc1dc87d70eca083491e87671d663af410a80c91d763efc8d7420d8556067c08d820f04191d9e0a684b7168505b63ee84df02da103c7858f110dea1bdc78a876b1e2505b626f840f00622e8403384590fba01cc75a8fa71f2a0d9c4198fd70b9649b40d18ebb2396083c09580c90ece1e240b6483389be10147da80311742019c22c83d10b6e1bcc1dc8fd51fb21f5c3fd8eb7106644cc7e8841f08fd3ade0188ba108b2019c26f83d10b6e0ee43eb87651fa63f0475b4eb589be1f740398ba1080a00c4033845907a216b41dc87d70ff63ad47de8677039611fc7d78fa11f62107c3788fa91f5a20cc7d54eb588b2019c2d683b90fae1d942e5926d0346083c06491bd1d6a072c7594fab88b2019c2d683b90fae1d947de91af03963ebc7d58fc1842a03247dfc1670dae2be27decf8d0dea3e72415c0671f3a3acc8de92a110553e8e8fd83b89e1b49942b04eb788b23f4c8cc919d0ac13a562b7863297431f7403984df22f645d464b8f0d1f4639247e086f11f7e3f0c5d0928705563adc7e38e95044e0dd6141837505e93a560a680311f7a1b5c5a14ba189be45ec8ba87dd00623e8c7248fc10de23efc78680730ae215942e3927f1f7a3a543a08eb7247a05340918a988e8301cc155819f02360bcc3a08359174205827d1cfa30dea1bdc7e0876b1f7d4b262fa92c3813e078a8dec063258545ee1fd840f1f7145d63ee807322f51f763ee8e4109be390c20781b51c953f2e1ad837c8fbb46f401884df0fba3dec7e5840f1f053f2e033845907a220de2d6867707721f5c3fd91748fbb137c20784df07a246f40188fcb0fba1e4c3eb87650b72019c22c92c90422032441b81b523954b2626f83d1237a00c47ca8fcb0fae1fec22c85d722eb4afc2404837906e03223b1c58b013200f40f580ad22ea4792032c21100ca026401e8421018e1d8c3b0875d0fee02b4123847ea37b137c20791bca58f45448f451bd89be0fec8de4837829620dc0ca52c58b76164434185e0a587053406452c18a42484a95fc54109b94af620f91d6a5771e1423f52b99f2647ec23e52af8b221782954d1530ddd4a9628d8716a5330d641bd526f8b8a0f3a934d1fb08fd450e01e9142a4af16341cf524f86120b02924c59523a9490627f855aa47f16f42f2523d82b60d7c1b0819ea4270cc40a2520984aa03a23b6c76d0ee12e8627b814496ff2e840818b7ea40329040818a82a3ff0964074485390a63e9c7be81b51f1947ae29081428f0b1fec3e644f58f0a13d2873c24921cd476629e815c9f7b116c22c8fbca3a3165495351cd8832029a8a0c35d2281472e75d814d1e213ad675a814d1e1546fe21091e48abb47942ae83b8a37b3ee47bf81b51f2146ce2d683b8a35f16b433b83b9233b47ec24051998cee19bc7e951438842475a89ec59b075544ce33b86751fa1449e1ae82b8a2271a242f350fd90aa391c22d8fbc90ef45448ec486ba2a649aa432c733012d218e2dd918a90bb14740a1485588b2115c726485390a63e540d88f8290a706e40e58f7a908f171c0d14837852a046a1dec065077920d602a9212906717b487e439d87160e723d9c6690f6520ae1c2924e90530d8c91e481f8a62472a40ec46923a1206e2ca91ea82ab04f40aa48198a4244f21cdc38307350e861c183a0902f0b148894157827a055a0a9c13d02a5054609e8150832b05c40ca43bb870a0eea3e3c361224d0ede1c283b68f0b1f1c3c247a190561e82404c82b10511fd641588088fdb20ac3fa47b990561fb23bcc82b0ef11d663dc87588e8f207c3a347db903e1f6a3b4c81f0ed11fae42987ea8fc7214c3f1479590a61e523d2c85d0f491e5e4358796860f21ac18347e790d61f9a3dac8770f691eae43b87aa8e8b211c3a24251908e09423c4c8470f111fee42a87fa8933219424c475d90ca1d7239ec8630e79158e41b8562902b20d42b147ff9066158a27ac81d09e91ff640c84f48f6b205427a47a1903613d23cbc81709e912663fe84988e8b1ffc24c43078f6a0c1a128c7a104a1075e3cb81d680231d14008473d8e7a00423a3c74700213f3e388859924ad3f362bb86349f9716e4036845907713f262e283c68ac3019c2b04fb7871a49020d3c179034d3ece0bc91fe9f4b0e449004f9380da48227c0c38f23791c76380871c9d7314dc8e64e97871646fa64cc359228520ee03f919890630e2c8d947d980f246ba358c7030d61078e0bd81e2834705e40d141a182f2068220dc38f0835063e0bb818e831b05dc0c6418982ee06220c5c1770315067e0bc819e87530e2c1d443af87160eba2fbc7050bed1c6e380871a8e331c0438c47178e021c5a12fc17d04bd12861c884a0830f05dc0c3471f8e021c7a1d5c38b07550e9e1c583a68f9701f49374775871646721e4c51f22650e7621e83aa834b0c5c18982b880630f247db81a500da3e0441d839d00e200c4046804500863e4c0e58fcf1f4a0aac179837502811d06178832d05e50f2641d839d00e20e341fd84cf079108360a580c8840f081c186820c873b1d0441d924900e63ae4035839d1f6d1d0641d924900e6) (q (ReplayFast.packedGroup 6 0xa72986c32926194bde28d92f6a637171c0d053198a3a051298bc1ad1fcd4c563e28860a5ef1cb497b53138dae1c9a988c203261f16740c6530d84de1e94985c86d0e194c1e29c8355260d4c2619792d6a60f1b64393930590f64c0e3a586fca6031afc37c52ff83260a725dec6d70db22ef25f0c6bf17c14bf62098462a5f701e401752f98c8a19f28e5c56923952ec635d86bd1761215642a89c6a5ef189c8b852b390e220242a152a98db24b7c965525da5961aec43c90f923cd3bc616a86d925961aec96f4e2d8a2a4572714d0f90d761c2252dc2890d9519f633e872890ab059c52e91830676147405490e114aa0594522885506aa14e452d8e2898db304c0948c6c9c53297c52a8a57091a104c321846b0ab61cc43948a6110f2145c30287e70851296e29c83550e66156c1be8a5708ca0d641ab8413141e28d488b864f01fa4aca3c0c78108c5215629d885514b6295c97b8a3502361b7c778873306fa0d6406a8a0f222e193c714925d1c593bc652d8a350dbe295c52a8a5f091a190c2358ef31de2170c95452f786ae153c1be52f593c205944e35235a46a07c2979c3550e4e4bc687881548fe71fcc23052ef8a6a104c97352ed8c9e1ca2959d2b308c54bae43c92e9a1f24572973c7290fe6118a972c5150d761c32971c6d921b14b868a3870ca5bf1be496ec74b10f51ee63dc887e8f431e8443f52d98a361cc419992d8a5b7201425452d98e3645c47edc5991fb618da96bc35906f94b561ac8232a5a703ac968c51d24252fce35f8bf2a59f1b7c39352cd8db2040414f52cb869e4b0e36c8726a5671e040ab52a38b820682950c74b10d949ce409887ea4bf21b43a586fea4af0d5c8bc52538836142291ec053227947e62cc86c9239715dc31950eb86ae0bac87551bf80a2061a8dec0f70da20aea8d8c597031146be28e9162a34314740a3519980fe463a8bdc9cb137e03144dd5175808e062a87dc04b01e9432603b90fa831f02ec0c7504f80f60afa2f1c68b0bc5403e253925686eb01e41ba4fdb8aee1b326fbc57124bd0ed6026818a80cb49947c9403580ca37dc01a904f201e0ed486481bf22663f6a7d8c0511f6144ce2cb91e88d571aac12f50d78b46015461a50d58346447494350bd80fa46c2855c0510b420a2c0c6509795f611a45835077809e0ea2807d04f006a403c864868921ad403e03281cd1bed3f762fa81e29faf15dc2b386cc9fab038414280f49fa7168c02a92a69f8f131c26185089f8710f441a4fc18b2a10041ce4fbf80aa38827dec05324a50e76027839c9f63165c7d7c28503193eae04091a09edb01fc8cb4efb8b1e47921fac5bf07e9387e2c791be9a3b105c2fb473d84a60aea2b0c5950806179201ad0d500ca37dc01a83b521921cf42b08e1f009a3472752c5970bc915861da90c9002601946fb904f036607240df900f20ee3f6c2e087cb00a2165c77d8ea5024a3db42b090bc9edb01946fb803324e642aa75ec4090bcd0fd61fa8fb69d7716fc73bc3f90bc91cf639e8fdb0b2e0f440328df7209e06cc8078e4f8b82179239ec0650e7a37da1dac065076a37da722c5cd03450ed60e6904e806716cc030803308ae0ed41dc403580ca37dc01a8d1d9fb61cf60df904e806b01946fb873d20ee00d480781b3209d1cf60328df70392413a01ad0d500ca37dc82781cd006a432485e85970b82158675d85e0806b01946fb8d1d039a43242cb8e210f96063402c808100f23bec14290ab1cee3a941ed8035024a15841dad1f9011507f613f81fc80cb02540328043209e103c86481b52516403a032c065217a0376205809480cb0194035c405012901968278e1f076a3bec84b8383007a10840358e451cee026403180dd00ea01cc855900f07a6116403240dd876a3bec70f904f256a024c752804701ba3f6c0b781e70e7a1d6c0564e45876a3bec03792b501263db47528047024639147ed406ba09e0f441fd840f215643240358677036a1574807845708b201cc86a83751ced0ed670f8e4f20ee413c0388f0f212e02541e883fb0816103c85590bd219210848a186770f9a1fec0da847f201e115c22c82ab21aa0ed473b4e4f9d7a413c68e81bd03623f6c727900e9e270cdc0a04f11808e024275ed0c90396413a75dc69521ad3ade207804707993ad62d0818c9ca7094c1ae82ba9ca315948c64e4f808e01cc7104e4d8b2e062a723c459235d3916232909702fe413c70f8207089a079c2108aac83fb07f40c34e3188d2272a710c5c10b2e30d694381a3031a44740c54ba18b46063242aca5b138e03fc4f04837847626f2419c5a303151f7603a92b288a70cdc2908144889b113427d84528e8318a434d43b58452171c8c343758452211a064c03109be1f7406491751c8e1d047108c3500e60f442078e4b0b5a20cc7228e491ca212dc718923d0de2393c7298375044e21541da8af902ce2d0a419c0c909be103c72581cb1c851d0606484df0fba103c725926d1ca201cc37a8e450556468c3a043b59c9a2154335919d076917c618e81fb0be24b0a1bcc35706f120ae01e84210ab91e262a287971045157623f87f90fee45bc8f1855c8ed7019c2b0821525451d9e07091a48db719dc3358f98841b172c0d1416d83c21602064c4df00622e84064840f08b2019c1e88f11106e3c22064c4df081e00c43ee816d1c92) (ReplayFast.packedGroup 6 0x63a415c3d31055510628684aca4bb14ac92e463d802a18f29d5c59f27554cde1a99336a7ef149c88f53b980c24fda9b4c46927714bce16f93689c3f14e4979403387b600ca01dc03b1c3d1d161c4874489330e2424c425182ea09420ebc17303ad50d629c9434a59f0d3c9674efb80823bea9e2c5a12789403e01f900e83fb01340fe4e0f871a383aa1fc35b245d50f622f86690b6608542f586508d5709f435554158b3e5052419c05510654dd61999374a73f148c9cf543b8e020cfc38f862b0c32142424d8580a873143c23b8546a6cf4d9c0f753278a5611c499352798eea49e41015437828e4f0405e51a78a72219c43990f321de1f140aa9101042a469aa1ac3550e4d4b3e29892cea72b14c41a486d7272a50b29d5c3a70a424eaaa19c53921e643bc0a982970e4d50c62958544a85f01bc118542d85ce0dbaa15c31306120812a14c53301fe054aa13c24310d1509629685472372208431f90f3243602fc0aa483d8e5e20f2a11c53d28431ccc2ad541f8a8a50768da8726a5f708bc119809d25f5506e19292e4a43b01e490e54198c621c72220c4b50f2d0bfe21984410a110a8e2cc93d485430a8c17f82a08d57038c35554178b3a07fc0c5541580a60ebaa09d413282a07340dd8e54a82b399c0d98e58a82734bc69881b51a69504669781a91a59503e7218e55035a34c2a06c4cd0dd1502e2ac8734a7bb166c9ee5409a2de5002a03d10f2319501621d8632a80701dc06c5117a22e283a905c023241550062c391e4a7ff10ec3ba53fb809a4fea3aec5910eb94ff622d814d13c94fee2ce820103152dfe10c845f16fe2c8a9fcc4a7173d4fde1eb83b8a7eb165c75d53f3896e26829f8c53902a94fbe3c291e4a7db43d41b54e4581023912723c3d91c8d4fae29c932d21e2473a9f4c6910bc14f9e3368988a7cb10342f34009884200223aec68f0bc100261e9803d08fe20ac3fc80090eba02b29f1c66f08ae11fa9f0c5c10bc14f7e9ef93e113ee08f452853e18476090c50253df93e24f7c50d533986e24ce441053df849228329eec3ff08760e9a9edc5770c751dae04c845f0ed54f662e38656a7af01841dd53d58bda480a9e9c2ad0dcd0eae2cd83ff08760eaa9e8c6911d794f3e2b7863a8ec7108c3b1483f907e466c8f253cd8a5a4e9a9e5c5c103454f261a3836aa78f173404090d6a78b0a1c0c453c38c2a18842c053c1a2be012c9cc53bf8216044401753bd83be08ca9ddc38b071e11229dcc50f26ad184e30f86130b014ede36186c50b014ed6295933f236a15129d9c35f0a7e4ec6089815ea75f15c42b286cca42f457c291833f028a012c1d792170c3e1c7a408c74d10214eb61af810f02b54eae2cf8fbd254e4ea605b8148a74f05549d2c77b0a894e8e8438de307ae426a97ac3d307c236e242ad2f510a94e862f7841aa73f0cfc38d537186aa4dc29aec52326b94e6629193989fa336147e881bb1f0908d63d29344846308d41898230a393143c95991c88d03091c340533b8c4a1122980c533267506960d2822ea5bb1c9c96e9300a73b0924304867d88d619f2980c2db26014e6e36b911ea7330cfc0a25397867e457c21f871c90ab215452253698d7a0cac303870b10da21bc3d2879b26d14e568718726a6eb146c9ba53938c9e44143955391815205029c7c51122b92f8635e8be0a71b1afc9a2538b86664e26398837ca6ef14e41aa86df26ed4e1e03c819ea69f4d3c436510186aa44029c2c5d7048e412a9c1c6bf26df175c37f474f8e9e1bfa9a8d0ef22070d448815345864e060416f827090ab278442a9345138e059c52e936f26a14dd63989170a6df147419889f90c0e4dbc3988a60a6a321544f09345138e059c52e91af066214744fc938526a22984195938326e94d463989171087e4d429c2c9f90cc629549c28a610e6212349a853858656145c387938390ce43bc87f8a56a703145c387537fa4fe025a8acc24722b11ede36c824f0f6e1c9a9bec32b25661c3a8c2c2ab00fa46129bdc6d726f31be496e8726a6ef040c3959371a1e2055a9a2c85513c24dc41988a5f13f21ccc96b8a57141e14dc1a8934514c20cac327872910f243e49bad2e514b14d16198873325ae283c28e8a57018a03548b893510d0e4d129b9c6d91e094dc652e8167138d442605f9108a6cb02a49b2479f8f3e086a9b7c5f90c0e45c4530536d8b3a06223cfc7830f3d4dae1ab915aa6d3091c0c081f126cf0c14136536581d605029b1c33106f507ce0ea823d03e54d86054915ea6bf11949a9535d867e45c29adc51723914d6617f826ea6af104c21453558d761be29a9c53b0ab519f61a486430a6a19f29a8c55b10c314ec26f474f8e9e21829a7c80509594d360cb922ca6971d1c40a46178c46185c2c0534986924c4e2989312a68f0d2439353458c9e39e29a1c35706f9215642a89e0a68349cc25e46818bae1a0299fc52b25954cf636c86f890eb124c36b84ad10ea1c9a99dc35526254bde19e92f6a67343bc87fc53706aa43fa16bc2d704960da299bc6450e514cd627f844ea667166c95348178dba205a998d12b0e194cbe12786c126194cb629c92caa543145437c92a10e194b0e1b487bb21de4b0a995c60506d24ca688c870ea64f190c33e53258a06113a991c51b0e3510962098424a643175c37e531f8826190c231531d8322)))) (q (q (ReplayFast.packedGroup 6 0x3d2131d399278203d20f8c799060e098c0f855af86623f2aa0cc33d283156b619e831cab57167431955a9804e008406755a78dba1be2ad2c025003e034aad1c2c7053d52ee1aa94baab430d742f45137869244daa9fc3f7011d127e24f86b0a4330d3ca9f86df02024862884d0f321de4422acfc6c10a2a03b4986559d8642564aa9fc5312a7d56561279594ab370ca49c055878202561aaccc35b2b2f0cbc1be55958db2085aac0d5810f75564e1a49588ab230a6ca1a531d8f76387e87793128f6f1b641a782c9049e04f429c94351c3e1edc43d80bf03a61ebc98e822cab1f16fc2c0551186be5442353c6a7275e1b9aac6c35b1079562e0c880bf0459562616d836a9fbb088c7ee5587869e1b7c90c92ceaafb1674abe5585840a0134ac1c5970319560687993f0aaff071c80e557d808e0632abdd0f321de52ac18b9108aaf3164c2f085710d9151be2e0946eaaef0d0c1b5510986aa44225d0c055174155d62c986c8aae7005c00f808caae30824102956f809a3ad2ab6d51f0e7555ae19c950906f52f2e36c8bcaaad3190c29a86d721de1c8aab3c359107955961a4914eaac70c8c0f854cbaab2532c05e53d98bda4f62ab0c6d925bd197e1a186d90a6a197aaafd21100f601bc208555d8cce4082aadc233045e01e49085559803a004c05e55578dd241eaaaac53906aa054aa19c35528654fc61aa93f0aaa70f4477d4dfb8bae37ec97255518ae21782a5dc36b21ea52eaaa7c32d2419497e03a80909bf71aec92f44bd89ce12f269dcdfb08b634ea8e6c1df01664732aa6c0bd029155260549548aa97116481c554981d60522aa3c63f017e08c2375c5cb0dd5551603e8230aa8705ec0bc822eaa83065c9a68077046119ee428867a9c23407c7c681ed1c214bc688083550a724bc2a93c28d2a4e062aa9fc6df0e5549d63829274821f43bc8804109821e042401754698e0651a2a9ec233045a171c943553b8026034aa9cc01501195426a84939e9fbb028c7ee46b58d6a1cfa9d4c521066e4ea2a9bd273097154d624e8508aa670c8c1b6477f8efe1ddc09b5477866e148440c863d28ee5122a98c5312a5f1b7c967849302024d02a96c8670e1d52ae29c8355295554ae43392e4aa531b6495054aba1e643bca555527851a168414855258da2135aa27c253289d4e4e29a9392aa470cac972552190fe1caaa8fc51f0c4a1c7aa8ec87f0f0650a2a89d5130e1d546e1a4836c8f5701dc08b4217869643bc3d582170ea55466037808caa2f44641b65515883e3bea10dc3530c8a086aa89c4e50e51544629f811302c5543e0e28fe69a6334c472f81c31c8554366c88d77038a365aa85c4ed100612b2a84c2892731541e39d9170a9fb148c9cc82890e3d4c5ea7e8f95262e36aaa7ed4fd0376071c7bd55058bb61a6a973c53525cd540e0378073045908061008148aa031c04a2d510b8696442aa7fcdb51fe206b47cf54e9866a09cca7454fd9af206bc6c754fb875e20d40278202a9830cd40c194c0a9f315cc2bc8656a9ef1cbc313935ca9eb07240e681b31fed53ce36b8e1ea9e337cc0e08d8ca9df13f4a244bcb8dae2f2a6ebc3d51bad53161aa94c4a9db36846da81b51be553ae12982b69d373a6c0928ecea9d307e418e54e782be01dc0b054e5866a03cc05a8140a9c70234a6f80450281538678c8e3504323cb2912d22502b5537e021808ca9bb536c60081cb1819536e5ff8cbd039e3312a6cc6c7051d52e6a5c8da0a9af16f437354d58f0621fca1a54d386a64c4a13cc279063949460379250a9a3064c1688d90a99f1ebc15054cd830a1782a62c1d9045a17a405f863f298a4fc2a65c017023953260cc822e841b01cc10654c780e64a1aa62d0f12201530e1b0911aa88f188ca2354c1816a080aa5fc0fd053d52f607b815ea97714e48e754b99b1a06bc6f954b786860b341b554b5864a1c32a59c6ed191952c62788726842f085c39254af8c52081aa56c59d05250e0689183808e3b189438e52ed8a6a4bb2a2bd457110152aea1a91bd02a552a60be947ea94f0d24a535109a20244249f8533589ee4cd2a53c86710e65296a199456a94701bc048547b817651ea14ec3dd20d1085e18282170539095612a911aa9130334a4452a18d764a829d4c0f32751528603c80d2a93f121c3a0549d82c20274a31549b80fa068a8b5d16b0c21526607880f3005d525e1a382e727da50a2a4ad0f502a9524e9df815ea92317b4102548f866a0c5c13c8202a91b1064a31548b862e0c340b65489819600baa43c15f224a0472a42c2570d61520e1478291290301440c547798ef21f0aa3fc255005d1e7e75c83510f3d50be039942ea8fb43cc0aa547b8a420522a3cc521066e20640a287c70c7a51de078802ea8eb0514a36814682db44ec0b6831ca8e70134726547180f21f4aa37c079250d51b602580bca8d7051c0a2804b244551a612b831ca8cf15a42b286ea8417082c149545b866a516aa32d3ed239d518e0af816100ee034aa30c08d0821517e02783aea8bb009408e419f80e6067aa2dc20528b309cc18e54578f8a0daaa2ac53302a9514e19d80bb0411514619d80bb2271513e1af831c8bef07742fb544d85ce0daaa25c50308914e06302938084170c5c10546b78d6e4a22a24c3370289511e19a8185288b076410254438ca619542c0418f8096) (ReplayFast.packedGroup 6 0xf447e9969aad830c3c18a855906ee1bb2b5fc6770cd63322b5ec7030e025a821e5c70307953f560288fd4ad771c0cb5c54058e0a1c0433186770ce6302ca028c0ead73172426686e4ad6f33ec3788cfc8757015418d830f075557363818701050e5732b5ac70506360c542e2904f045a19827e1c3d11fa50eae7e183ab04115ace36b8d28a6e314e49b856b18d2a305aac7c7050e060e34ac756af8e021bc4af78cdca8171c04a054b958c862e52b56c42323c95aae1ee83e319c55aa667883d7182d259e36b8966a9af1c0ca6b56a79a121bd466a56a599be1bd469456a3899e4662b50c5a10d8d134626886e4ad3f1594372569d8e0a1c0c0bb838b0b461602b4dccf519ce0f5c60653ef883e162c9f78482acff0cccb3f4f1180e63c42b4cc5531f8d5a5eb4b8a8b0c1a29aab4bc6090c0e29b2b4ac3d3083e162c1dc800123c95a4e502824514a1548629c83531d72193c3c19520acf30d242889678ad231434a18568f8c8a46e28e3c3470a5a471ab46c15f10a955de1679576ad1714f41ad815ead13102c94b5687850e55ba903c5b9240d20fe211803d107e1ecaaf8d5f1268d5a160e481c31f2d5a0e8cd83a0a83b14aca0e549386b6524ab40c0fd069a57f2b3fc7310e3559f61279586ab0356041b7567b849254cab3cc3252862507c411882d21f21f14a5a86f306d559de42d94b4aceb2144413567386d6470c2a4485f86661cbc38e48139026217ab38c5bf078d59be8da85489a3b186468e566d818a1e02a0cc73b28314d3e71686c1269d59ae03c93ca82af0d540ab56698dae1302aecc353283d0ea61d483e307ba40a2a74c7c506dd0806a7484fd0401391e0338e46a8530594a1454ef869a5762976c35325d9127e2c993e084bb097424f542586aa5092a1dc52328754beeaa192faa6cf0c9c9b348758a6221d22aec3d30ab94b761a492dc84ff0a14a77827eaccf0cdca4c94a9052540160e081a92009469e1a291a6a36f14ac8db8544ac570e340bc962aaccb0a3c7de828cacc70cac3865661839607240de8d82acbf0c2415d565da94e4d6ab2dcda9035a3f92b19c5952c6550a61a39428acb301f491556578b9a1602b2ad559028d517e222945eaca7071c0d69004875340b41eb90348417082c1d44201866a0a1410056519b5636941ea8da6ac9f0ce438f55f1abe221faa0ed41d0a8d59361888309051d592e2a491c306dd592601280170179591e0d481bf1b2958c60bb9630ac8b2224b21c16b115d5906291871eac7f20d4208563da62e09fc6628bff2c7706ec65354dd869246e2a6dd4dd29b558e6051831cac6f4ed44ee56359ac63cac0dd8f18ac4358849da8a3488e722dc23988b2a9bb53740e481cd19ad57d6a4c8144a9eb53d4afa5633809e4a9ab18c17b04092e66287850d173158be288850d1361546e192951aac5b167431d562b8b9a4f0ab14c50f0a1a2992b13c355279957a6af489d6ac4b148c8af809d286d588e6d481b71fc95886239961fa76a28dab0ed4830ae21b1ab0dc5930b2e0a3ab07d60f0751586619c94fcac2f0a24a8f4bd58a2214345ea5615a2d21c323fac4a90fea1f0a105c0550415584e28793b4ac230ce49db871ea83f14aca0f560f866e03cc0278140a9eb53d4b0781b503963642b07d4f51b2e06c46de53db8ad24f6ab06c5210891582e6b58f592c13071c01853cf8b3a45d29d2c565279d054629693a502a1581e4eb824513bd58162cd83a6a8bf166ca2f560386220c241495601808a0a4aaffc0751e2157f629693a502a552561a39494a8b3011ca51427f84fe5162afdc5270a895436afd95ff2bfa06bc0e3950cabff57ec0e781b92a1957f66bd81bb1ef957eeafd95fd0356070ca8655fd9fee06b46de55fb9f4e3e0c0db8d8284170cd40278053041557e649089deabef0c5c1868292abeb57d47ef8fe7039e363aafad5f51b5606e46d155f5837606dc80e55e580ee01e4a7555dbabca576aa3fc337227651fc18e55f3842a084479055f19012151aaedd5db141957be2b885650d8d53660bb817d29b1545e1929517296957b64ec823f13bd53662bf856d29b144b6a0d8325225957ae87c935a9243275c11d89d88ef714b41a381558a8e1dec0aa490d924224349ad892aabd34d6c4f74beb8a22143c2868beaabcf579c0b3816b13bd579e4dd816913894e9e2968347274d579611f824513e1578e16789c2abc30c8c1928a06abbf0c9495055dd85aa28caa2ec01d28b9576e11c89f6abb314cc0818156a21b0d248869312abaf15f42b586cca9770594a5d55d5897a457233dc67b10f94db6419936d24761132ae9d337228e4e02ae8d1470e1d573e91d91bf02810e062918380ab9b1684364554d80ee04623d5c025002e5532067c0cf0f55572e3389042aa7301bca9c80d0aa770054a9d55c9802a004c068425f831a007c2b4825eab8f011c04640cf804a007c06741ef8f3207baa49c53f292551ee19d947aab8b06ec7f855c3835e378aabdc35d2af53816702923b1e15570610c8ff0ab7f0c8413754b180a2080a10bd0ef2962085aadec33f0a460d84acad15f278250dc91193bc89e343bcaca84f1259556ee24d85088d5b1724356548d89fe5232adcc0ed224156de0ea8327060d56d628b915cab6718a4a2954bf849e0b1ca5f525b8ae2496aa8ec3552a3a4c4aad8c015004a)) (q (ReplayFast.packedGroup 6 0x5b2c60d8d19083e0ec41d585d10ce22f945ed845908222f7e6228aed80de571a2fec0dd05665b2c22b85fd15da315c60d8d0d0cd62f9406e96cb05660ec42fe845715da0eac62b8c1b1a1a19ac5ef8411084230a461e807329bd306e38287012b552bb606e96cb05660ec42fe845707561c14381870102ee198c67693fb0b3a18ec0f291f71836185c4c2898d0822108461081cb18463ebc1bf8aed185a129c4cf4c1b8566115c9fd80dd2d961c14380859d0c7607948fb85731836108461081cb039a06d46118bf5183e0dfc2e58c2d0de230ba60dc2b308ae4fec06e96cb0e0a1c042ce863b03ca47dc2c383ab17ae306c8f2916f19dd47de0048c26983716749fd803f007a306c8fb8c211f5e072c6114cef88ae0eac3fc847e99db0374b6582b30bfa1a6a424c421131917f622b87050e0605dc2cb88490b02263420f842119da17f420f87030e0233bc3638d1a99df1c044d286bb133d33b638287010c6633464d1866f198d21262cb84570e0a1c042e088490c66315c61ec31b062a08bc61e4c57883e199c5f24c3d9966331c3378213174521262e0859707561c1418d8703062a05dc33185db076e107c21085fd1966331c1178213172517f69fd8c5685670374b6587050e0233446738597056633a4319868f19e10ace6688ce701ba339438282b30cc6199c9078cea8567037467282b319d6115c1598ceb0b660eac2fe88490fb60ee402c806118790ace1598cd119ce165c38187050b760dd4655920b197e06cc61ed5c7180917f66688ce70b2e0374b6583ab0e0a1c0c0bb83b7197e17f42d385bb0b8233ac65585eb24f517f638287030e02160490589a5134617f4678868919d616cc328820f04264f2c65543b797ca2f5c4c685db0b010ace6688ce701ba33941d58c3d08b20edc3eb82b3197d0ede033870307720edc2d385b709661b9467742b38e0a0acca1e8ceb0b76195c3448cf099a332fc0e581cd036a33446028cab00e61f4c67656a180ce11648d94ced99da33ba8fbc7050e061c040bb93fb0b3a309c2c085db0c6532a63828701195218ca66ec03d2d5932a63478d0a98af1a3c6184aed883e108462b93fb18350a5e60781cd198d037614b8ca901ba3374576445d88ba1ed266ec0dd2d812bb637b8cde852f0a5c06e8aec995332a414b96bd1a2132a606e87030e025a8466e81cb19950376654829701ba344c8fb8c15039a33328fbc3ab0a020c5420596b52d1a322a06ec29727a647dc65880dd2d9a30327eacfd519cd47de9e991f7194e073406e8bfca7a71c0c2e593d2a3ef06d406e81bb17fd3f5680787c90f16478c8fb85a70b96170c6588d0f00da481c7c984b31faa1ba28fbc7030dca1b9c25982ad240e32c27eac2950c9e06527e1d57301e932a67ea8ca9052e57342058fc31ca230327e1d6a519523f54ae6848b052e3f0cb6b86d10762140428291f709ae13728fbcfaf0aca42f4b674fd599520a5cb6895cd052e47dcb5a8fd50de2304cb6bc1cd2dad3f5614b91f72b9a0eac6888a59094e3f5462a51f78756140418a968d1906140418a83ab2d1a57348fb56d78de2332a654cca9052e5b0468a4aed8756140418a94db08165ad45764ca9852e1bd465e94db036a102c7888ca8ada333b467356a5a8165a92b5cc7010e695ad6023840b07995a9614b8d150da25ac4ae696a49f5f01447d756b19a2a1bc4693429788120a5a35ac6b50f913a9646e8605116d0a5e14b85e70d2a3a942e09459997606cc6674b838c9e19145ef42979706165c1d8870506361c0c28083150a0a011c20695830bc6516404880710bce3c4411b920b0d2a16f426b96b5052e333a5c1d6b11d790eae1e88b832d725b443ba83ab2daa5b0cb5456d5adaa0f6c1eb8ce4adab302c1e98c0487572e0c1e896d10eea0eacb5c8c0919c60f8467996d3ad8633fab68c3d11fa65ae41d5830f062a5b2cb6896d306fa5b0e2ac96c2ada71c0467f86950e6d5b46b5c96cb2da2122475e56d197065ae4b6596c32d51178e2dd85e2ad871c04b6156cb8a0e13f422593fb08915b0e34a8734ad735ae45c183ab2d855ae65c183ab07a23f4cb55d6ab18120f546024c678d260df2631d5e713a2293c0b289ea97070f4404a4297862a0c64160850102c60a5c63181b118cd0a5e14b8c37036230ea14bd6b9195232e465a84b7052e08545c156b996fe06c466d56b589fa3ec4a244fc3861e13f40a243ab87a20eacaff8fc28b5f0c6c1878187031a167410443ab8b5e563c1d58ce72d5f563c0bb85a32cae5b3a1d5c5af07ca5ad4419969d2d721bd437896af2b9a0eac68356b98a020e340bb84fd0e0a141c2d186ad10660eac68456b58e0633b4b5c8cee99db1bd43788cd12b9a33b2690cd230de234827e1c5af1f863012728c6f1182516beb6583e302ee16bcb2b83d12bfe2fe65fe81b517fd16beb6583e307a216842ce85650b0e0e0c7db8e5100b201fc040807517f22ff46078c1317ee16bcb5a8c110bd608642b18793ad7630522b1c1710d460a6c2b1879303295b2eac796cb181a0f44aff558f82ee165cac756cb87c20f44680883b2d9645b4b67ccb12d9b06cc66256cbad760c5418c96c9a3020b02577c68d19fd2bb6b468c8295572bbc576860d1555595e3828703071a595a35bc78d0d6e183ab63c5c70e0a1164330822917ed5b161ff8fd2ad87) (q (ReplayFast.packedGroup 6 0x33dc20f8237006e0eac2c591e50f92165c1c187050e0605dc8d88e4d003616042e085fd195a33ec0db828719a508de00484652d96000c1d587050e0605dc11b85972b1e338c604829707ee33dc20f855f19f20edc576840c8abf1c1438185bb0b0226643448cfe87ef000cac7800908ca5b2c60d868f19fd0a5e00182372b1e330400484652d96198c33a8c1b19ed08de00182371812000c67a8cc107ee0a5a206c45b187d0fde0018cf519820fdc0e58cd287ef000c3764297836a32b211bc177052e0fdc11b8c0f0b3a595c5fc43f7852e0e3400484652d960eac382831b0e060c540bb8d0d19ce30349fd859d184e595c2c08cc5084232c42e28d0f045e084c1fd8b90852f08dc14b838d0e0a1c0c0bb8c0d182217142c085a118260ace3788792852f08dc5ff8009046e301420f8c0d0cce18fc2fc84652d960c6c18a86b50d362e6c14b822f29b601ec3e995cd1ca2305211bc047046d0a5e31f831b062a08cc7228b9b042a264a11bc075011900260018009052e0acc11b83f719e908de2cb958f181210342f1823719f10ace14b800900060acc2af8cf48bfb169c2dd85bd0b8233e467e8cad0bd61a8c0b8873e8abf000cb6942b380120a5cac78cc503660acc6584297852e00242fe855e8c2301c4046455f8e0a18442af8c110b8a195c3468c168c23000c60483ab0a020c54b5a840b2d1a31fa2fec2970012000c2fe8cf915de502c67f45fd80120acc2c2c1cd2c750a5e00482970bfa16145ff82b32c7517f60018cc08b0b000c2af8cc0846f011c31f83ab06360c5478894a3195a30fc11b8219141d0a5e00486110abe0a5c0e68c04852f002430882970b0a0eac41f875f039a2fd4b438c130bfa1bc49e98c148ebf1744a6d46b5841e084c7228bfc8c23000c0e581b5039a334c65686ed18110a5e001829719ee33043088cf50d6a30240e581b519a632b4376ce4906fe5ada35ac61119ea1ab60e68cc08c2333042ce87050e0605dc34893e5181206cc65685c10b0253e445f88d70c8633e214bc1772b1e0a5c686859d2cae331465881b307ef157c606429782ee1844b2b859d23020fdc14b46118bfa329c0dd855f17fd17f60da81cd17fa157e1fb95fe85670fcc8c04009800633ccac78d010012000c679958f1a020e3438285070a0213f40bb85a10d5a5734b5340dd8e0a1c04b1640099a0e1bc4b5d8d088007000c06e8009015f34040578d07198607340e581b5181633546578e4923e102be66181cd0396302c1bf8cd48013037400196cb0b2e32a42cb800305660374382831b0e060c540bb80091a0a02bc2c085c1195e330c1178213036606c46058cd515da0dfc7d88c411a0e314c22f93f8815f006c726800301ba340c0048d050bd616cc159858b070a0eac18d830f0e0208240578cd51f625a1c6298d07094e403c4d888830d6902be661802306360c540e481b1181632bc57682332795002600180dd00121a2468540098e0a483a001c2b301ba5b2c1d587050e0605dc00480af0b2e16ec9058581003639342af865706360c3c3318689041217f420f8ccf0006312c1ba945929be305a2fec6891a3d157e38287010d0618ca057c2b3015e107c210855f1a1a4fec613455f80120acc057841f0842157c2fe93fb0d0a30c22fec2b3015e107c6638297039606d466c8cb31c920dfc01a86f11a35157e06e96cb1836157c68640af80120374b6583b1075602bc60d85fd1a1a06e4662867517b62bb420845fd815e00242afc5fd03731c1418d83150cae035c2e3822c815f00241d58663015e157c9fd8c27037217f460c455f8cc6002415983ab0dda3434662800318860dd465881b315da3032001c58b00ce116423f855d0ff21fdc001878d22de478c3b09695018e157c11c86108ddb002433183ab0bfa06e44c98c39039a072c5fb8c3b1c920dfc62486f1188d17f61ba85fd194e07345768bfc8bfb06ec0da8aed17fd06e622c92692d4102be00482b30bfa02bc0dc45af8b8e19820dcc66310560eac3818cc7198a30e42c58cdd06ea1f2465391e3037606e49038bff197a12cc1bf926b23e502be2fe82b30cc620ac01e80a9001203741d586a117be07348a181cb036a1f343af87fb08fe120c2a086ed015e0dd42e396c71876531c02382eb0b5d02be0578cb297bf1c0c6868c430b1633741ba87c91962478c90384b30dae49ac68945fd80121a1406e96cb0b3a00242fe8cbb17be06ecb664bdf9976333c0da8c0d075606d40d88cd706fe3ebc68896b118aa3f54689482b80ce11644154993988630e40da8c368bfb1c0c1ba93d5131a1164625400985660374b6587050e0205dc2fe8c1f0cc62f7c68c93fb0b3a18ec61581e5199210840048459188a264c6088c231a1e072c0da8cdb196a0dfc7248d2098471a3c692499387621c0c2808505039a07240d98d0f19b632d43e585c128e2135c63586171a4612dc4c94bdf8bfa0acc1d5858b083e2f7c6088061006e47943e487d123c61d646118cc9039206cc0458cdb196a3ec43e58c59024a31aa611cc111a1e16b40e781bb27ae336c65a86d727a6348a5efc2b3083e17e460f85fd01ba5b2c34d866307561c1438181770b2e0edc22c8bde983f17f406e82b32d960eac382870302ee306c68c841f183e343c2cb8cc90cea26645ed85810b8232d40d9840f1821307e15985fd01ba) (ReplayFast.packedGroup 6 0x30de1a48c36987b0cfc0a4437985d60de2148c32d052130ee1eb8d6c934f1aec4d34c3786424c74ac949b79f363e1c0d98d88934f0c949984957865244ac716458d8e02148c891429184a60bac14844a5864a52da1c8c25305d60d5c15b42b3a2461c042b9857d05660e443728d290d761b5c4da43918566163426c830f00120c64016801b071633c42538c5d01ea0a3c25287010ae615f435d89b7120e0e4436886e705d625fc1a4816b283d0e46187800906320a3c652838d0722135c69496b10f96103c65d81ad182d16363808c390d76262a159c38b19e21634004830f063230dc4ab828f134e0acc1e88c38856712cc1c58cf1001232941c68cff0ae60e4415987c923c6481c65d93d3217a135a4d3c5730afa269c37296b298730e3467f838b0046006c04796a8986f0024652802d0036098413580f518b930c61c783911a4e1422617c52101761142616d1b50a8530ae1c7838b2675309e36b93052625304628d8701071e0e446084c2382ca4e5260fcc1f08be115c72b4c1fa012116472d4999a1c218d249bc9371332183449e49378c0a181c49b4c1b8a1230663808736982b40dc7c881ed1c25304e1ac8c5a982314f42844bdf83da2f7a492c45f134523f647e897902ca24925efc423126d26166c084aa923f10fc8af45518d763daa23fc7070e69000e28e87070aa211fc608891f0ae615ac0168023003615f41c5888309b20c6418780030d8e1b9439b8c8b028a03d414782eb250e468c4b38c750536317a48fc5570af215cc4c4851d17be247c32b89850c863d725efc9890af215cc1c68657130a190c7a9491f8aae26241c78391123e2f7c2844c118aae0e341c78391191a3d5c7b18c110a3a142448fc53d123d30461c68f57191a15e42b9802d00460e3c2be839109b2147428486e50a7a3de432b81191ee63ac422b93f288ff1474608838d1eae11fc38385730ad600b4011838f0afa0e44284853b0a7a1b9436381191ef23ddc75884b70d76269a48fc985123e116422b92f0982311fc4414c0f8a324eea4cfc5eb22d511fe2a887070ad60e342be838b0006323463f8c73190211fc6438457133e1b1c5fbc6bb191111fe344847e8aa3155c2a888b297bf26142bc857317ed15462bc8573090a122c5ef8999131a14742a88bf78cae190c6434bdf8e0e12142bc856b091618cc5ef838b0c1a181449e89a3067614742a8831b000608122a8c48b0af215cc32b838d00460e3c1c880290aa214247ab8f730a7a117c0688e3e97bf3dbc64285508aaf303c2ab838d18fe0f545fb8c828aaf220c5ef4551871e0e442a885570a112f7e5ef8aec981f0e2c63d88831e952fe6264899297ef0f445fac5730ad617925efc38d07163d2c1e98f5697b715cc2b585de82eb0f8c6eb417382e605d41834ba3a1de4bb2577c8510cf12bb63e98c8111063d8a4d0c36102bd264e2b9857d0dc9220e2aa854f224520ae1a4836a8fef14a429389a08fa715642a68553191a448a032c45700c91e4e90580d28743129c1d0478d854e49da3b0c5650ade18da3afc07325691bb619892d687530ea4b2846b58656181c288870e8d5b162c66e44e1812e0ddc199873488ff320c0e08c7680cb0f4c032951487ef17b490a8632873f090497c42b380820e7a14bc51b2cfd02be9e3800980065b1414b8009015d0a5e001823788063f4a004c0090006101411b40098006002414b82b32d5e000cb4e8cf50b8233040d98cac85670a5c00486ad00062e8414b81770b46595c2e883f6852f000c5d08297050e00246048c132b1e0acc60642978012000c2d18177052e3024ac7965707572fe460642978012000c3af96af19820724669400980065a7414b85c129b6000c2d18faf17420a1c1d5870507161c0c14b92032d3a172c2e0800908fe47ca004c0091a1a343c62a8c8327f604bc0198c2688ff07341d5c70500060e2c38185a3052e480cb4e85c1001220cc6078c0d18225afc22b8a750c5220d214bc0032d3a168c23f829717fe50143378c0d0b76304214bc47f075619dc33784e100060a5cb4e43ab88fe198c00480032d3a2e841d58cc71836107435a83f719891ad665386630e0216ec6648457199e4ae42fec5410e6911fe001969d075617f435a8cc5194e16ec66484571f261f5c3fd86ed08fd1ad61d580032d3a17f435a8761052f16ec14b476180c2000cb4e85a7075606cc6588cb508ae0ee43eb87fb27c61bb620e84030ee91ad618d831517fe2ff460685bb045e304422b82131726176c5d145fd97f2174400183f71741161622c84571889138666481b319690fde042831b062a536c0e6963c846f3f4c00140dd8e661382004c003106a20cc28384fd0bf2119405d844e800705dc00183f72cae160c04085cd01ba563c11b8009075616146738037083e47943e88759079e133c634805d011604a4641458582ee000c1fb96570b4208dc0e68ccb0de25aec666455f82d659e21fbc2370006563c1dbc5852d9d0a5e0d98cb081bb0374001958f046e05dc6628cc703761674b2b8ca681bb000cac7838d046e002423296cb0e0605dc0e681b31a1a32c460d80dd0b9a185a001c003052e33d43568236852f08dc0018ce3006e002423296cb075605dc2cb83f719ee162c20f91e50f9a1ea414b81e5076e33e42af866323d10ede333928c852f000c671800907ee))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc011857d005222fc20680d10f26057c11790bd06ed1036111858508192126111838d0e02036446885790ad6006c1c580290c7602f44a88cf71a3233a46818c2908ae21224a8c01b005202f40048701071625444ae803119ca2f7c612495d88d222da4a8c9a5131a183449c40d9844615e42b5838d01b21ccc39885550a9e15644a88635181e24dc8918cf71a32340c22b8cd092a30cbc06c854f0aaa1cc439985790ad62544870863292a3448c4a5c31b1cb5036628e80d8923b0f641f28dc891fb088c1c690c521b2115c85748f184460e347a68e3708b63d4a206c223071a33e42068cf28ddf5b546798c0907c2338a06cc5790ad60cc40a288f111fa0364090c9990c65036648e858d0a7600b460880230ad615f414b927f26c60d5c09085730dde036248ec5790ad615f41ac930926c618d493f829691fb0cc40a291af0ad6006c2be802911fa23c446b80230052034ca1f891d117e252c495c92b1139252e1118e7892570314447491d8c8a190c4a548fd86b24c249b180bd24fe257460740d992ce0362478c951224614f42a6853b0dda0cc40a282230d3e025c1be92431f620d5c47840d9804615cc8c3802901b2088c1c690d9215e3c1473e8b7f202923c6011802901b222fc0118573230e1a34111838d11e243f4111838d035a06fc60f8fe291e315cc2be86e50446259c69d468d8062591cb2d42238af215cca7c822311a21a343998cec90c3451c9ad468d8446234428e88f122462184383868d18ae0aca346c22311a21474187814700120c6ca7c801b00521a343428205181e02f2478c889044623442a7853d0a7600b4011811911fa21842b9857d0dca23c4495800291e3247447880ff0dae3c12495c22311a214f40b2888e91fb088c468853d0a76218447e8002920f145424980ed269d218611188d110c225d44bf890713160d2426c89b1136a14c436b931310f621fc4078783223e337407b8101125625c429e897986be057a4bac22311a21474a7c802925ee0cfc396871d28e9218611188d107a22374430858c92e71b5c29892dc92bb1534159c2b31861254618a830f06f924ce0df81a90382365a488c009040523a67be8f8d036635ea220cfdf035e4072111c9330c7e23a4111852b116e22bc2879008844715e42b9866129f211041ad8933005a006c01483312b5e456c34288f9017a51d494e84f709fa058407a8223251d23e61ad856b003634840ec820528b60632220c8e90a56110449994f90c7e33f47b18c8118b20cc43448c6911f23d6479491b906820d541a9834f06ee24440da891b03b21e3478e48f998d2348c2a148e9926612d645b8469117d118e84790a307ae37aa220c93329f21a34343895108ca18fc2958441185a4402220c52b11d224cca7c868d0d0e2544232863f08c6110466d93b31faa0d241a7895c888314ac474893329f21a34343895108ca150c31f8821104643bc3f787290e460c0c1a4897312f225d4209844108c1118e29588e9126653e4346868712a2119431f94dd2372151c4b9891d06060d3c410882312ba43bc3f7872312ea104c23184610f2e02fc25a951112f123a6474832d21350de6196837891d318fc499846511d253e434690d10d0e25448dc834122f123a6a7c868d0d0e18fc47c88e892a34d7463448f9a1a253e4343868d08ca24cc2a4882321f225449ae88f892a325cc4a8850f22ba4d744bf50d1a9f21a1c346863f21a2590c474c8e911e14346198909ba9f21a342bc857325ae198283dcf9f20e73f640da8f8a91f305ac23289330c7e31a4a6e48e98a560d2439488e926ba241a474c8e910f243e471688f899db1bb43304933926653e41c7838b19da1484839960d08961a1482190b703824fec0185073a9f224cc31f85790ae61a34343866126ba1bb446e88bf115e1444294900986923f566168728933b37544ce8de09f2707040184933871e0e2c23289332c1930ae05f92f0926724cca7c86290bf2119461588dd1f2621e487c85110e1e0cac44a4f938c7e44044474f8786563de6ae8910092671194a7c8c2b0bf218a434295af1ef2237428889330e1d3de6a7c86852b5e219c877863f0a561ca41a488ae92670c941958932937326e47bc90d10de641ca7bcc6f10dee41ea4dcd07921b61bd4867499d87aa37ca4a0d0bf126f24dc4dc89410c1226727aec9b9270a2502728c5730ad60e34011801b071639424b3c6d912cd396e00482049caf0d548db4e518bc25182709c2f70e1d375eb55969a9b1343e43844d2589461e5a691c821104643bc87c910112193486004831b061e081266dccdb115d347e19293809a2750a487a93c89a17235c23888be99ff144419291c699fb223c0b3888899f7094ca934cef871a0e2c67793a307aa33d61ee8dca99df0e341c5907d02ea426a676c38f07161a2c341960c99bb241ca1489b499b705a44474cd9848a54ca66bd1c306d53356234854699a74ba44114ca990421522635c62526b931a6288850f1339317e959915c98b71484891437b85d60dea62cc72f273e15ac2be937f2731315e2b5857d0d8d30d60048c3498ab00a4625c523067e4d7438e8c4a8e330cf4313871898a7174437f4c2b8a3e30aa625c627286d31260149436985f0e3c1c58629185d1e7e0ea80c50f3d311e368873c988b11ac9ab4c43891e3d7a61fc6272889) (ReplayFast.packedGroup 6 0x494745458d9d0635140918d508afb36e46de83d91b7515ce001859d27a9155e00b924488bb58d422e8d6d03663c7a22ec1cd036a35821c6d2ed21e23ae216bc2c32af5088e0b7858f00824d2a048c32105ad00a612994aa804720143f4401b8a62124c2868543104243bc40587270e4612e4181845c800700a4468801b0fa6155c2b9857d111222cc45f84d90dca232c36b951d11fa223c4418c110005006e01488d10a3a0244011801b115e22240b2888f0a7a304489188dd061e0514075838d011e088c459438d812222bc1a484d9118a00b446542238446156461c402d8d76145443a4029812222bc01480230dea2224b3c88dd0b1a1c4c465853f01a2223c45f833f06920b9c1c6802d118a098c2869339274e46dc46b845f18aa23c479a869329f91c4e1a486d7283e143446246f581225912377c32105b20daa2bcc64f236d0e2e616933684470e341c586ee8007088c1c6800315da31fc6438457134915ae35d887488e714f428e855a88db175c86640d9817e1c4a048c46d01b2234447c88b70a1e11cc37a88d70122088c2958547104243bc3f79337113a486c05f931f117d11b62b5858d11f21bd406c848f08d915ae45388f90dea15e42b586331146227446b8ea508e603641118645091e42e2451c091065e228a47cd0e10121229e37a88d7012203644688223004600a468588bf01a2486c44e892b0c8e39cc24785210176458a451c8f919310ace1ab82b2912b0bac8d448538a564cda424c3532d1d1fde73695c120a91e4e1ac85e88e2757cca7046f598b2036446884730a561e4c37a809121d630bc63487130a8d1e4e37a809121d603644688c5919fa4ecc61787f718d211cc2a18713904643e446e915d11451bd662c80d911a211cc2958091185e31a445384b5985a4cfa239c09101b2234487084b485670bac39e409186621c4c2918c490e26148c06c8c590662234437a871f2bae024467e94fd06b61382048c3310e26148c37a871f2bae036462c809106ae0bac27040918e2602442c680d918b211cc15946f58122247c38942b388ca23442a4882121de1bd4159471381b22344389962f066202442328573005a006c01484e30816102424380bd28ea2224295929d09ee150c07580f5104a1ddc3c9835b02be518c07b954f05860a1485e8139262e24cc0e681b31f051e4e06c88d1012211942958543104643e44448cfd121a5a0487588a68e270364389889501b22344048846519fa152441190f90ae615ac3c987350bc23d723c9c6b506564b944d647498e923e5c7d481c91b091d263a48dbf037e407a3a4d685037a36b2389c7352b5d1bdea5c81ad038e403237ac8d108ca152441090ef0dea143499f895f2672246a37ad33f12c511064298441037a07040d48ff6888311040d5950e88f34cfc1c7d1b523810ace99f896c81230acc0488479071d11b606c88d119fa14fc685822311ae22fc4658643132611b223cc0d911a233f462d84738a7e1372206c52108950e3e20688d701b22344159885f071e0e2cb0685f90122316c2928472881b198c728840d116511b636b90c0881b103423c8bdb08da33ba23cc2b300464ad4960446d81b22344236847913451036159840d116511ce44a88dd06561444231c7490e1d10361c7838b2c1a0cc429080d911a2008c0a292b5081a11b445f440d871a0e2c677868f08c50ace06c88d1056611cc15985730ad617942064451837a00c2206c5790ad61144206863688a311441598223071a0e2c84e90b9211242c41ea840d27ce40f2228c6f50566088c2fc86f70e26114467780230036024a389c72f0d2d1bde37a840d126d1bd61598bf488a324d44c0860913110ace2b5801b08a20acc0c58030856715e42b582b30c6e21249ae87930566114411186f50dee42cc389893d0c8624e2389c1e920751bde37a82b308a2088c37b903f03d219cc49e46f78dea0e341c5879308220acc2288665127a07b40f48e15206649344928e648deb0e2c2bc856b056618dc228879321620e34424841101221bdc85d87132246250483586f517f200d24a0c8490e2615ac199857d24fe0512424c2b308a2036439a88488def1bdc378906b006a392481e81b5200d21262bc856b0c6e25023c9c56b056615cc2f042b388a20f4411185790ad6006c1c5802918b218ec05e8793031600c41598de71b5234ac6e58de5107f162c41f42b38af215ac31d81bf056640f23c9c40f0819161610f878c88a3036425a88d0881b088c2bc856b0d3e1a6c397863a856722dc46e860d1129024628084fd0ae6103404884092d86212488882b28123103418783150e0215e42b585850f26103427e838d0046006c1c7838b08a225444ae83d10121257620e800904460e2c4ae8ceb197e3254673866503d224f4243893492bb088c4ae858b0012343c64d8cc50cd23bec0f4899e92bb0024011895d1922071cb448bfe92bb00240e081cd2d122fea4a8c009198e32740e08d0c8f271e4c27e916290930c3c18a869506f91e4e00d8029017902460488dd68b0b319c31a440d89fa1c0406c88d104460e341c7838b109211242fc840d1a0a33cc2c28c4108be269449c852b0a224df22c2c40d10920e2c00480310e0215e42b584fd071e112431a830f0ae615f4014879325ae1a3c66181c11a0110362bc856b04460c6c1878501062a)) (q (ReplayFast.packedGroup 6 0x26c617393c8935b08ec43449a5895603aca24442b8a260e5421549a386561834132498b866214748d0898b0289267e05a94b102812666293892a93271afc256498da386151222ac45508ae1e5c43c872293175a2c49e943e93130c94994836c930318c4a28477983b208b489c8573040504ee09d877906d525fe1ac889c8f6714f43e341ed801231dc4a58c7303da1eca4bac53d245e000c0af497182ca0d1c3bfc77f02a525b6173832512cf0594689496386721c6a4afd66d1d7125761a4941e92a31af416d967683ff07e40ff831c92830f6423d91fb236502b60f580ac927b02740258002927305841848146926f146c29e833f028a46849e0922f02be0274001493580f6463a495c50d0a89249624985270975247e027945f075e246e2cf871e921b17bc050841a8007000c86448fd8006524a47cc0032be923c6001966691bb000cb0848d7800652a2468c00328fd232e00194988213000c08448c5800651da45fc00328f122de001948882db000c0b648a38006522a44ec00325f5223e00193d48547000c15146178006185a441c00328751fa600194428f1f000c9df46138006184a3c3c003278516be00193b683b7000c0ed45818006480a231c0030b0100be001802e853746342b7841a84d70f648ce96a084d31444295941f0a8a0bdcb0a42658a2214ac23140698e0a16ba032c09500ca174403494da82e314549a7406580d201940b88009197a32440e18bfe82e300240b88c01037a2fea0b8c009037e0724649406582e201a4004830f06320194447828e80cb05c418784fd00ca01c495a814483db1c1438085910c650196032859500924a9a032c7e9062a01a4187837718321e1c0f685bd0b8201920f6c7e900d20994b618315061e0ddc60c868f09fa141c22486890f0e1c04004831b040a2ebc18c8269056e0aec03993cb0da208cc92681ed154a2d8c5b08b5b05ce4a82134d4d7298e0192133c2cd2975019618d86890d1e5b0c004830f040a198c441878f05360192132c315061e0ddc004831b0a0e1c0c27e870104c255d4132876f2d86306434782050892595495a8265801209946498ca104d23132132c26504ce09ac62842af8b2214020f6c009055e324461081ed198d01960328cc08c6b1704a6345018d1e18d2034c0690a0205c60b88cc5001206fc64d4505887a488a280c501012a05ba280c8a3194e22745ff84fd0a0a140403992970a0e1d7c8c8489d838e2272451c1af113b00246484839992206bc65347cfabd61ef23d9c1c11905158e0e085628e7f243c11c8908855f002439f82af19391cfe0f481e71851158e0d48cb082e30254606416f839a00240e08bfa81bb00240da81c1191d01a600187e900121c1418d85070e060c3c280831509fa01a40bc85c10f964f4c2c085e70eba492c2c185950d121a54102844901ba05c40b7968d18f632140048c7303d22db40df841f0846302c9268c2482df01e427e8507089205bc2b196d52302338a0b7c00309fa141c22487030e0a05e42c0858327a61f3c6818d071a121a8c6828009006205bc1c185eb0b621cfc41c87b3184a06fc9268c0a8f9f0f4c1f080790ac646046044563861e13f495a924d02910abe0f58c1c82e300246618c911992331c65f8ccb199a05bc02085eb083e0e0c2d886a3102a466ca8a83a107c2313c3af8bfe81bb000c3f480690b821d742f3869509fa141c381870502f216042ca84490d12460406e8cc31992330444e8cc7197e115c20f8bd681bb01a42e087e90bce0c6c3448315046646044518009061e1d7410280dd2bb501a63f4870506360c5415781712d8601a20b8c5bf209e1a248ef4069ad761f3c2df800906360c3c942875d24961794102858302e20a6c64f8c8f193a328c6308c951942084c2da85eb00d20e0c2b1429b89fa141c2248319062a0b040d48caf197232cc65581e9083e1b645b3417189fa141c2248319062a0b040048701194e330c6638c911992333465f8c65199605c42da85eb083e01041c1829b0d462f0440a86bb2d050abe3f4800906360c3c15788832d86179c33186890d1e0814459878f117e22dc032cca71986331c6648065197d22fe004830f062a0c643b792551e1e0a4c16082f0916f0c5418c81a9195e32e465a8cb308ae07a45b783d30db232ac5b48f0f05811e3e004831b061e081418a822f070a1c046488c9f0062323c64e8ca30b66115c0b882130bd62d545d286510da6182c3c748b3801222bc4598c8f03662fea459c1a9037e2ff2457c009194e32440d68bfe914f2e0c5ca8b92910732b40048883192d0abe00482af192e32b4441c1a919810abea6b82af0b7a220cb618561113a229c0d48caf07a632aa453c00900620f4c64a489d997e0f4c66148838012140418a968d18e631d40d48c768fd3227468a88830fd200246528ccf035232ec26f88a38a0214143e593d309ad22760048ca50382333a3f4c009194a1fa468a81af11391fa63f48c5d2d7634a40048ca5061e0c5418c85bf2496349c149826b0ac233c425387cf0db25b245d5489da30232ea268c703062a0c6415c82b70b7a1342447c7030e02164c36348838012220c6524889808a0f32441ccdf037a333a3f4cccf001232940df81a9182e1d7c65d47d397c22ec45d9471381ca449437ac3090289163e28e925902bd16362c68eab1aca) (q (ReplayFast.packedGroup 6 0x227ea2e94ca841758141054899866e23e23bdc1690ef522460b493a690730b54966465f859e197a387c35327251c2eb4e90d68d930d34a5f431b8636228a319c357107915ee12d86b086cb42ac103417daaf61eea06ec1d92b65036666b854480572244015857b125d00ae06e80d9112218cc19d8019005605f4387889882fb2264385851d028a03ac0be88ab0ada15fc36496310bf2236444f8c2f06ca20e41ae88a482fb1c2cb188179003205ec015817d115622140b2888b06c214f4a61822f12961a1c2ad470b926222aa1b2c3650e1621b43d28c7290730064015913b1296349a387d2d706b2252c6184633983a224206ec0dd112115ee19e8c6881bb08fc455832f2c6215ec31385f9041e05e406e88d9114a18ccad795a904261a0c62646338e66233492e88c081bb2ff41ab837d0d1e03722bdc92f1839036644888bb18560cbcb1880d90c4e24ba109c8391cf2084480840d9865e58c40bd8177040602ec472889901b20d5c2bd856d042618ca06cc57b0ada18cc2fc817901b2253c4a18949128a0ca428b870f10ce43cc877894d1e4a56bc48795912aa92536399933f129903660bc821306b656a462c868501b2321a472c57b0ada0cbcb18817b02ee080c05d863302f243ac472821306b65364ad4837318b33c941088e3e91cb25142ba857f11ca1b9c9f586d9121e0d6c6458bfa985722ec469c8d3115525ae38095ac91a708fc44c4213a27605e463a8c8d04261a1462c48bb912215ec2ba817902f600840bb88bb0f2630c41978c131a42080c32b92110d0a56ba45dc8ab112205e40bd81770496234c61f88d9064a0d244b5888b06c208bc45d863f0a6a1ca444087c519060daa4b5c24b02f205dc615896906120d7416182cb036206f4b18844112d61a3c7c5496992d24f22615c17902f608bc116863f1855323e9f882152201085e36c821698cf03646334c879c76084c7194c4d82f231346428ff1035e412a642c1a903824032641c1bd03623c1a63dc17902ee30a647481a9037e3642497c8d30e0215ec2ba857f131a31ec5fe8359114a226432c8645125e233439886e725c524be614888b131a14e41ac88990e022ff4452885310fe1e0c497888498f722ac4698c7b11162634442816505ce4fac452835d11321976121865d220531ee455898d11a615ec2ba857f06c20d7c44c88a50cb2090c32286e70db2414a639c2c5049e56fa634c6272c6130fe19e8c3e98630d646184c679c6638ec1098e3498cb0a241774c6186ba0b0262ec687046130a63808c2898b7364c0d78dd88cf719ec880475dac621d742b14c5982f605f4643831c84d711641354c3d82ca525a4b4c7bb21e643bc4704965a2d257ea498c88502d6233248bc24f2b3d244e29691ce91c34fc4aa391008f5b14b428885448e7f148c61e450186d64c5437e41178afe14041ab85750dce1eb41ac835b004200ac08b89130e7e05e40bb86d911c2239407e8ebf03523b1a470c1790472064c47080fd1d8d244e36c81791fde3b340c9890f01fa23923d6c7ad0a020d5c498835706b2251411c835b122e0c242ba8179004215fc0be81770dce3164489828f05260dcca7f90571e664ad436b896909b2259262cc5750ada05e40bb8f7b1f3e0dcc2208f8d0bca06dc2078d7898af1a0c7cc491386ae15d41ac8945047205e40bb8913035a06bc0d58c5729fe412c207924a98af15d42b6817902ee0dcc2208da318ab103c2f249138aea15b40bc81771fe20dcc2208fdf0bca070c2078d8e92131444b3147ad8a020d641ab835b0f5a24244898917121e05e40bb8239032606047bd47ad8a020d5c4528501027a31541a0889f11221b64164824f2b6e1eb497f4c558a020d6444c4c518c9e03149bb496992d2059c475492f82ce473a41cc63f0fee08541098e5c8a0315b42bf8bfb0e020c3c28086c910720df461787010af605dc6508ccb03d2346c15781c11a2120e60bb85010ada15fc5fd87010d9224bc6508ccb02f206a465b450197f60c3c1bb883905d62fec2bf85750dce15b42f0817902ee31442808cbb03523292280c7010af615b40bc817b02ee1a24280822f18aa327c6478ca304261b644a24c5582f206a465c8cb30db207a44984c5182f23144457483997f6158e0bc817701ba20e466240dd82f205dc06e85631935314600c80210119309639486670a8d26de4db8c251fda06b46d84c4f92664c5a626c17902ee41ea624cfa9203e079c70c4c4191d230e66d181ad1fbd30c60bd817d065e0c72617c8d90d7a227a614c35b066644ea612c1bf03523672610c1311a7d307e1878144983b15ec2b690e1067618ccb184c1182f205f48934bf58dbe2fd2607c349181338b488c86ee931b1c04604493f931a0dba497c92f0d7a24fa605d49506dd302619f913a98030c2415b4bfd86ae2fee198913a97f305e478c81771e1205e48f081ad2486358a5fac24f2b452f861ae81d904660cec18e825904b61de405880b5005d2f7e23592fc97b71b6451f4bb3ad2e27ec5028605140d2ec64e9847113952bd62a08bb1212e2bd25d8c47108ee2bc25d7c233111e08b25d5c9e508d2278a5cac2332a8622da4a5c0090636252c101868511392e4e1ad938a97074fb40a94b7f8c62514a5b7c42709e612aa5b1c361245d2d860f08d1c96b730b49764aed8c1a26224dac36112e9) (ReplayFast.packedGroup 6 0x64465438180320e02084c0190211118e00c88c4880f006445f43fd803222da168c0190c2d0b2e00c888283ff00643f4417b80321e3a0bcc0190c25045e00c8786813300642d740558032118a017c019005d00ae0b39680804f07fc0c5402180aa24ba00cc027004205ec00c817901321d7408b802b011a22bc17a8bf90c1e0d7c468402b822e02643ae86ad11a600ac1ae95430d12158c168411781321d74179402b822e00aa0bbcec3035e3b2a08bc0990eba1dac123897a81330ff40bc817708821ab42ba856d0bc2179408b86891822550c1ac82cb081e02621fec17902ee110435685750ada15fc2f08689022e550c1ae86e6822f05e40bb84410d5a15d42b685e10d1e05ec08b83fd05ca0b7c17488e70fa223b208bc02b11a6079408b43fd813205e40bb84410aea15b42f283fd080e0f4435685e10d121a543478f8d203e406c81090170d6e115c2c347d1a1d2045a3aec6ad0aea045c197875d0d5a0dcc5fd47a983024d9a3cfc64f0f3d1dae122802a8ec706fc6d0475f836636323adc14d13751bdea0881b3037e3902356c6f7022e079401586ac8eb306c40de8d768def1ab4015824511550b4600c817b0042009c17982f506ba2342165c2cb05a2256a35bc17902ee3e447f181ab20310b4616888ec8d5b05e40bb94ff189a15d42b68c548ca30d4c883460f915622140b2888a8bd71b74002449f847607541a2849e8bc73f442f1900b035a37b22f1c1c7035e36622c5c18104e115865d187ba893f4bb432791048877473c87a90dc8847075410d440186564d6c306923487e31bdca5c8f8b03763f62165c2cb05c623aa1dec6d900090e8617289a687371b5c002437fa836219c8779348844f4b8498041599f4a1422067c511131102b61b0896a813305e40bb88e918f630e202ec51f0e3d00ee34f85ed0d4100e60c188d6800b3cc401d8f6700723d2400283e31ae60f547aa807507a20262002c05d000a35ca02ec03b08023d9a002c03b1ece0564002803500ba3c8c03980ad1ee200ec7b38c8b27f6167402393cf1e62381c0c68c35282e07e40e585cd1e763d54100878d0ed6067c1128e3c815b3cc401d8f67191607340da81c1039635cc7918f151e76011ca0b8226800b00ec7b380391e923cc40e681b50382072c6b98f231e2a3cec0028e070ec620fc1f88e3c800b02b464581fd044e3dc400283fb1ea90016056800508163d82002c03b1ece00e40028f48815b3cc40678d73007602b2067c03b1ece033c0accf1503823cc2067c05d1e223c8a04cc1c10126011c78a405d80763d9c0da8f30807700ec791839b013201746b980391e92165c02387dd1eaa103c0ac8e8f019e0dfc04985e51eea01bc2dd900f1c7a3c347b840cf8076033c791415980763c8c7d880cf9e7606c4798409980763c8c1cd805d1ae60f4401d8f2300723d242cb80471d6e3aec2f280931d5e3d542dd806f1e620f4c7b88e3d1ec20ef41d0405d80763c8c0d98f30807f01dc0ac80ce8077178c9218d7300723d242b08e8f007e3cc402e8e3d00b600ec3e88759011606fc1eb8f1527ea3d5201dcf31007602641d0d3d1006902669218d730076158474785c100723d242c5840924963dd41d0900f037e108c1eb8f151c0e3d54026808111c9017601d85e3248635cc01c8f490ac23a3c01f807906ea0fd47b88f5507ae0184045875522de403c7ba805d006a06fc41f8f151c0e0134472405d8b2600ec2e093e88077490c6b98f610132490c6b987cb1d5e017401c8f4907c2178c2b08e8f007e022c3aa916f201e3dd424f803b1c0e5a1c21d403b80723d2401d86ad1e2a00d414393c50c4e1b2a2f1d2431ae615847478133024a3cec3e58eae8ac315844668d728ac315847d8843b88763c522c3c41f2a2a199c95d4561919a35cc04cc5e31e7500e601c85610132161c2028d728bc707247984587807210042b0c76f1ecd10ee0df8f3087370e6c78a4401839a3cc204cc03901323cec11b8f15038e06bc6b9875f1e4508de2d18fae8133071404c40399e6200e478a85a323aa08da0acc0d302b258e211bc2371ae50fc61ba8f70807300e40e08f66846f00e4056c1cd1ecd00e679880391eaa0fbc7d58f23035202667e98f1480733cc411b8e3d1d1e15847b08fc10802381c01c85871e4602643ba83f11e2902667e08e07013210042ca841d087602b401a45879f82381c04c84010b2a06a478a93ff0eea00d420e80ad815a1d6c42085e3287a3dc22b0c561080608dc71e84590b0e16a62ca8e4e8b0f38f47988f71042a08c450942378b0e01e4791839b046e3c522c3c5871e2a01542018f3111f23c8c0d985a88ac316ec2b045a9812635ca2c3c39b1e463cc41f8d293037e35ca1cdc1a91e61012602483f124bd001620f85eb0cd616a41ef85870706115c3079695257a3bec1cd87d5000a00fc78a86b71d1e42ac7ba460f88ae17ac3e487cd10821ea43fd86510c1e11ec1a98511283d251605084311f01250e28886bd10b6457249bc33f2c8124c62c985910e2d24be1438eb4921f14c4b3441ff801207fa1d0c03f074105d61ef8174921b0b1cb3e48f980123efa472c0091c411846022861091b3263449b489586ae2252466c40f0ebd055e29c815686370c4c18d48c1886e243245dc009193507c619381f0914b0b2496f48a3a9ce521a1c0c7010701)))) (q (q (ReplayFast.packedGroup 6 0x24da17ec2e705f9213e461881187060e24286898512551b2636c83e78d921ebc1f344ab87060e2428a84aa901b517c49b438787120e1c09e852d0f11201e29f92ad06b6457c9cc87fd8032057a3fac389070e04f429681670f111fce24e810b01e248223efc7df07060e1c2a191c91046224c3f3833b2722109a003c007119d1f7e23488bc89b7001c26d89a90a26265226dc50d0a1e263a1f4c36107fa056a077c51507d1008e011800711fe03bc28788f30a22241425988fb11de217c48188f517621b5c32187de85fb0e241c3854509b6208417e87b48047008c46147178a2225948ae44db87120e1c06c83030f1112ee36b8716870b0cfc291891f0e7e014ca0a83af0b3624da011c007119e12cc0038383070a008c25d8ce109b60fec3f98c02897712cc00384bb09b51fce3fe87f28977008c2868531070a1fd43fe854507060e241c288211046202c40184bb024a12aa3fec50d07060e241c28129025e203449247f587da101460340238a1a008a3f9c00707060e1463e8c7907da136a2cfc8231006167a3f1c193054103be01183031291001e00380ee8fbf0e241c283870a5e118440884b88e2f0b8437c43e790f650d2011c389070a0e1c298884e800f0f9c0118465000e14ec45a88c30a3216bc2ad888d0e6204f43fe88da87cf008c23280070a76232c4bd851d28422352011c3e7000e0e0c1c483870a3a46bc90980a901d6230c2898427004612aa1f3c7df100e1f8c45a80070a3a14ec4658383070a22c41f385d50e2e23523efc8c3000e147490980eb07060e2425584af0a2a1acc14b88da8edb14ec38bc7330bd712242ad459f87060e244664007915a001c2f5859f1179001e49e800711aa1c5c39688da8e2f122428e855b0a7631ac47e89b2800f147400388cb07060e144cb899b06922524396870122be4e649ae8991118248f429d8509098642122f5c8cb1161167e2378535070a0e1c3f944f58676460c0588145016a185a1f4c383071238b436091ee800f001c07788c311ba107446a888706c60e0c0b2888d11a60b9c9d988db0e5a4e6490b939f18ca4182077c8cb09bd002e14a85ea800f002c003834911ba0e0c1c480ef124e237c49192f70e5a0b9c289890b06464e7c1b586b30fe9082e1d396050b3e1c5a077c8cb09be002c46e8383070a4ecc0778f4b1e7e1cb426683bd148103be28d88dd083a232c1d396050ad215942cf86e70e2e0014396800f8db22902005c007083a0d8c4658383070a137c0058929120a0b9c9d9896f0db20014a068f3f1e6a583c177400b9196137c0038349083a145c19288d3124623dc173836b0f7a43e49ad94b522ba24ec359895504160e0c1c293b31e7e50341de8960800f14e409e834911ba0e0c1c4838707d2262c3da888309ea1eec4008879286a23dc255800f0016001c47d84b32b3a1b64077876d020d0fa64658539027a0d2446e838307120e141c3898713161ed444184f50f761f7c40088790dde50d44aa8953095212ac378812507d1262e20e88cb0706144c28b89ab135e1cb49ae96051e95261e28e88cb0a7204f446e8389070e0cdc4c587bb0f7e1ed43a585130a2e26ac4c389af05ce1cb438d86b30bb21bfa4c5c34911ba262c2898517135626bc17392f706d60c8c49d498b8a7204f41a488dd07120e1c3da888310ce21e4a1a898b13560b9c379836b135e0c8c97b893a93170e1c1c4813d0f6a200428e8383134923ee47e88fa91bb198c20e88dc930711ac230497b88ea11ac4c14975853e0a8417c821106d1256e4a7815e91bb0d8c45e853511b925661918368929f147419d91830032051247ec3491291232e26c88fd1196223446d88c911b20d044a4494d81d603b4a2489588bd71ba42f5494987120e1436b93130a6254da476c79711d923f647e893d91a6230a497c46b25cd23f6465888d0b5e22b2406c80d100612aa47cc7332b2d23c62fc893691bb0e141c388bd115a235446e87f3aaca190c3f944f5827a0e241c384f491db21e498948eb85ce23a619293c891cf0b9c89648e58d76545a46ec8bd116a11ac46a48d78f6a54aa27ac4f502a51ff629c87fc91a70e0c1c486bb0a2a47bca0d46f3864a52d437993c8909f1e5c42748cb89b2232c46988fa8ffb14543fe48d38a660e241c286d711a212e2465c4d9119214cc46588d1901e21ec98048cd8d76145425447fd87060e241c386bb25b61ff2465c389070a03fc25d484f901a213a273c32d240912be25784e7096104de1738137237a1be2462c1f704fd22fe1fe8162916f1acc37f43b584a60ed414948af9d3636d2455c24b06dd22660ec830b04b2081489c804d005d222e445909507ae42a2445c3e307ba4212442d0f321de323a422c42d108a4692441c38707121e5a427c6d70971186630c805482e338b40b8887109da2024495484d867e148caca467f8cfe452488042c9859e0b541648acc908314f4084815e907f1444975933e8fd314ac2a347138e2614223eac64f23711f4619f96248f1f36d40db8ff08f0f06cc0df8f888ed70c4489f40cf8f8620243dd90ef069214ac2888c25019d1d764538f728d6f213442790ef21f2544a356c5990bde015200cc0191279185e00c89b48c2700644ba460f80322f822d7c0191315000e00c80028b0f006447e457f803222622bac01911e115b600c88dc8ac7) (ReplayFast.packedGroup 6 0xd7c51e82cd226e193c5384371939e026c4f4827b150216bc526853d14e2220c50b8b630f8e032c04d89e904f62a0428e857f145616bc5268349150a302453c427b900209ec1b885890f6e2802427c2e72c951ede5268a830a8229c4320850f2832299a2c4c371149a09ec54187b70f8620244958a7886e309ec54188010a46026c4f4835b2426458c9e0837121c202c45339439104243bc429933f142e28f40ec810912d6038c1f4437194e2280444d864308e20dc44138851048e44c213dc89b04f510ee327913684f729c4400809b13d222343138937109e293421d8a1706c230fc0ec896b16fe09ec5338a2b0b123352446c88d1137143453c489385ea0af2446c801109e29345008349064620044278a4d139e221e17380d891070d2419192ed04764392427c09b2b1a27a2400ca85100259e4526443b8efa10ea400ca790a221f7c19493b5145643ac51e47dfa5ca45a449547b784920b941b7477d88d2193ca6e464188e2190ca6e4589905a1f14ace443ba1c2299a0ebc6051b11033e3dd845b28f9026e04d8a17071a29c204dc09b0b12033c500877d019e2804ab387de819f075c21d8a83019e0d643db938b150110ee19f8627187e24dcab7913883af10ec500884f0876280419f81d70fbd10ee38081d9223a10ec5bf8a3d149a200497b8a812c524ed22c4c09b150a162450086410efb091c5414641940219043ef8a2b101a2a04288877c8c831904427ca83049210ec52646418c821f7e1228a4c8ed307fcaad46418ed22a0428886408b132a1404d884f14560ca42c48a83019e07641ac910910ce4e0453380bb0fbe46bc2888a808b132a1404d884f14560ca42c48a4d110628f4a538e2d14f1220e0ec835506ba44243dd95888b1316244068a80909f0cec29c843b149a1f0451e87a91003092c54147c1864a4b2c87195768f5307641ae911d298a51a43c8cd2103320b421b6c6d91479033e1258a4c813714e41aa80cf14561e44526832106da1eec3de87c121e643bc3cc87a30f2a55549f887270e5203dc05f86d10c7e1ea45428523067e200454082db0db228f48a0819103a2280404d89ce9003033c3c88a4d0f522a1429c835514560c841b687bb21de1ca431f90f327e202fcaaa80f70e4e1f043ca87bd0f461e6419f85230e021b4416d933f147a45040c8819703a2183c50041d18302074437893452a924d9a3d4c35514562934190836d0f7a43e43dd87a9100228023d4ca2b149a0d54190836d0f7a43e43d1879926b6299c35e87a890032004ada8a668f23033c3c886ed0e5e2a0c42787310f6e2a02427ca2b14020cc4408c1812b9e3c223dbc3590a7207645bf910914ce2084a1c47918662033c5158a8506521e44540880d15061edc9798a008f6f0d640ec94c5193231dc3db878d1479203639986ec8f23033c3c88a848fbf0d640ec9453221217e4a9647918a2228ac3bec83f22ba28f487c877c8b1314441ac853903b203748848a6710423354538417f8e624c22067c53906aa0cdc0678a810a3a273c2c48a850e024fac51e835d04a6447493a831d1402074c0ef86a3149a50b417383230f761ef4ac09137170643bc3cc80bf0c7e03dc39386d1228206640cb856d0132158c2fc829302fe558a351c7312ad516264e7835508762934a8d832504ce1eec51e835d04a652ac161912d14f1033e29c80cf150a1c043518a83087629342c48a01223a438451e8a6728722084416943329d1162621d8a4d06aa1624a9946a3819e2a14380833706aa075c526858906de54cc1678a01223a28f22c4c7c310125a4453c41d78e5e075a067c589150610ec52680cf2a3516260038511041e14e41aa88c70cc619045268cff1312545ca8d85890f7643cc87793f10e4e1ca435185b108b61e423b4c32d0e66075e0eb92988c830d549da95fd283e1f7c51e443baa9e075e17581d7139d026e97b8a830e02092c04d41d7a7d628f204dc65d142e076429c8347027a0794ac0843b06de28f43dd911d06ba43cc8778a2b063a555439495650642093407d86410ea6026c063876903ad200687790f3067602ec5388eb92aca285c541862922711ff618994aa8f53438450082db268a03ac8f580a9048a1ea23beca2b10f21df43de882327e256743d680bf149a2a041988357220218fc1be87331506440c9798a17243628023fac77d10f250d4aaa87df8da203dc159459f86ae0bac0144593850e43a22afc5dd0d41136e175954e8957126ca42438982ca56721c3c35b0a7e1ff495641638a7e05ec0b1417d82fa59ea17ec33f11064eac406873e852302cc05b802e81df164c2c889368047075432840078046001c148888711920bf428887f50a56223429f835b255a057c461810b01de22841c380eb01e612ac1fe8801117a2e8c44d43878a7e0d6ca7388c301de228423188b50a221f7a17ec2fd02d622b217ec3870a2214ac17e43878abe25da1c1ccd30a890bf62cf85448523008c464800705fa236c403884f070e237c491850d0a560e0c1c4892b276a2044411891901d603b4401891509521acc1484387900e213c1c3885f11aa22f4238966f21fd0e1e403884f09b60e1a427c88d02ce221a17ec0070a56213c4be890502d6224c4cd850f05f9224e29589af0a4205ac4a68810909f001c295939901d622b4427816b110d220e0298fbd2666)) (q (ReplayFast.packedGroup 6 0x1b644bd4a7992ba5764506461d8c5e187402a4a71ab3a2822533c5110a1a29fa526c6e30dc2482a51ec3490ddd28ae20785ce84f3002413c4a01a74605d467a907c933b02c450048bf86c222fa0b8c0ed02e1222e445899c942f1af41344a01816a05ea4f4d181209e17a24d9c9b309ad273e022873e936b126c35849b38da22572494c025093a494a316c0b11251168619d81d906ba13d42d0873b273e4d7431686cc8b43189c61f89370b421b324d7c33b09f2127486f8145016a03d24d5c0752a7d22369cf89370c4e1cea3c8c53f06c205840af810b07f91b06286850f167d13be23889e48717150cb3a913081c71b041c581d92bce0d649848c9909de059c3c8847f01c627523c8c4ef02ce1b0487089950a1e0e2caf38c9906b2076419d94f7111a27544c9883f22ba270c43384f521de440431f87930f221e32277c6c10716579c64c835903b226ac27780e38e024e649e0896b01c64a3c07a44efa1c20cec27749ab8d8243844ca850f2bce53dc446852b1326266c23489e4935343bc8a789ca88ff150423f44ef93c627b44f384ef13dd26368fe92a8930f276c41f89dc8717261c87086c1132a26941c5888d131a14b40b389d3139a11dc8e093511041263687089950a1e2632277c4770a1e1aec30291e710da21bc43888050fd620242a184ef09da10a49b29440911b53dc875852b1352059c4ea89cd111a270a4d4c9ef134f26ec4f3899f9de227721c5c6c1134a43844ca899f071611dc4cbc9ed02ce274a1c5c6c121c22654287852b132e0e2c4f649a593b2059c4df499f8d8243844ca899f08d2265c4f2499f8d82261c29594f7132643844ca850f132e266e62f89ee932f059c4c849959392059c4f149939382059c4ed4991931e272a463c8c7267d11e623c8a42931f0d4406288a0931b27b44c5c52b12ed262629484692381261e360898702d2279c4ec90e113c614ac4f2838f88d20e3c97649878d8243844ef897d941a0d4452480c512f926162348a488d8314fc19d86c106c207640b0815f0196267c0bd46c18d8214fc1ad815f02164ab44c28917922e23fa4c2c35b29ce034ca4e801501ea4a7248bc53f06b6057c08594e729ca076ca4e9163253a13f494746c1a1c20d2c0b589bf1392143c4c293b313860cec29f816102ba0c4c0858111139a245c01793c1016a53944ea814113821b04075824f058a4c324c2c34521c2272405f88a113950d2e4e28985017e28349d98a33069643844be4985a76628cc29f816102ba0c4c525891702f64f04a728a53058e288248bc0b1014e13ec86f42c7858e245a4beca0d148e2284524497b8a5658a45058a41146e25de429847718591d8e3b18f8a92df0d5ca8482f092cb007c00980f492c301147e149579606190c57c495583fe1a724a9c72d18d525460cc8c60929b1afc37f4949a28206640b64943832e450249ec36111b124ee8e19430925302d40174927891e1cec7b149258c5a186c02a46eb8e6a45e225ac52b09690ac615886af0dd5248ea67887a923f15a47e64919a3f255c248ac3092939242e1ca8426920b0a448b2436d8a5a0db23a3c7471029240e288854722d24d6a47fc35b22b523f62eb82df0dfd23ee19587de91f30cac29587de91ef0254a8644f58e0646aa111c51d09e9001e00382228023001c0084815800e205247ac00725111ffe00387fe8e8f001c3a34743800e1d0a479c6d9178923be05f80f723b1237e19d88c291bb0bcca6848dba0ee3a5c42e48d38ab23d2a391c3371185193616a86bb26aa4aa4a85885888c3193439185b708c109560ec833b06c2511ca3494c103fe08cc5ca80cd0196234c12a48d5817652ba469c4fd0afd233e2948af8919b03ac9a248cb85c2250a45ad4690dc91d3e166946486db14a45a143698bae4d1416f874e842f031473d409b916a29344658a2b06420db426e809b139e059416c89e911b20d041af8361147a285c12788c91506090c1b482170f75232629e88c891970db426e8339116a293404d89cf02ca27a429e88d911860d8451e86e9142e1b644648a830486191406b9052919348e426f436d950a22d4526809b139e05944f4832509ba0b9c1b68a2b0d7a232451e86d9114a4b2c27289509193026c45a8a4d139e05944f484dd06be48bc29e815f05ce0c941b68a2b129e28041a48a79048a255a461c51d2342051402588bc86db147419b9449234229e407992a106da22f61af8841013a48ba45ac4dd116a2a14398938b06ae28f42d789e9139e046c07e86e926e522d626e85af13d214e44e788b5145622f450086bd118628f496588c78db22292461c33109ba0d5c1be873325e62a0a45ec8b514560ca426e92d101d64384533851705c21af4386930d10da093c3a58a3d06ae23e49b78a82916b13742d789e90a7243ac51e8ef114f122c69cc801922bd22b616888989143193c23492ee91374bb42348c2c911b1aec16992a89003542404b47b7a5ca1e068a3933e8b1314ac234837188263ae4062864f0f0109ee07689928137026c29a8a708137026c4f4827b15020dc45c98a4d11b20d7c1b08a3d142e16245418243266e22043e290dd139d162604d89e904f62a041b888d906c2285c5c98a4d25ee28044418a7086e32a1404d89e904f62a042d78a4d064a14744e7837114020cec8c18145016a02c430b8613142e) (q (ReplayFast.packedGroup 6 0x43ac424ca670a56151441090ef1092576497686d914711c861348917000d09a622e80070e5e054653380e30d9614ac8fe854504d2208441190ef21f2319c5e2872102a24f3463982151e5d31ce4df8a1d142a05c4504415182a227ba633c00718130cbc62c4bc5a36e44041a989d884d357641348a1c8f1f1e3c8138ff90366371a3c7c78f0392302222ec45d01c643845e24c65838e3e7a247cc8b006111762a0845d0e6a123c9e0928a891f001c22e80e31c8a285c8708a852c52123c2c4966b2559123e2a0848f150a31947ac8f931e513196247963e88bb038c22e8c6524a2319c870962898cb038c6398c6521c22a1222ec5e7012a117264fca2f22ba2a2a633c00701c64ab46334c9d86a6282a424c9d914164fac4df4589993e32744248a750b1229aa64fc9ed10922762633c0d718ce327650d89d90eeb4ce450945df8eea49e410240ef81de177a64dc1cd0366403264bc1cd037e3f62618c1d9033230c43c6416f82de2ffa3fbc673217d084e10987f6992b03f452043a5874a104238cc6270e325a1c8744c8ba00a322a649c6f12185324699f8ad8991f390c73381af1ca9322e7f281af207507760ee949098fb53ec20848ad832e22b418e40b998fa45840ec83592ab602e419782050e6a4544a80818c92d7486c60982a512d5183e60981970c1d31360cc8c4c990f1e442a093c10e691c5638a861b24a525ae1ac81d912d6320c32a873499070d640ec832f24ea0c7432b86851a4131f6314921e915b096c0cc88ac98f7353475481b31d4d31e613f820298eb190c5604c738816102422e4c6989ee49821b2c63106ca0f22632cd6b1e5206cc78e4c6189360bfa62cc35b27660bc41bb4c558396073c6d44c4d8dc60af261fd13d1f7a1c7a61dcb27271e2c6a370d435151d15ee24d86e10af53046ac2820892f725ecb1181c9182130e67f8904b035e3e7a618c7030c3a3482617c12d1a8130b60ec832f26224582615c5651d2930969108c1d216219b485c4c1d8cd219cc859403b8d3e00ec330416f82de3032608c1b11b2930260d88da0814f00bc31680a6980f14442878b9c974715145d1882098074f345fec0c514912fee528847114912fe627c944a97c31cec5e2c541091e2a147b149278a82249a5d4c51f0ad92e561a480d8967f14acaf840ad83b202b257ccaf9167e0f5461d4b3f9e9e0f8c6b44af99e7e3d0c1ee8d66950b2a14238846914d52a1653a847714c529c687c8a82937328344beceb9149125ee6dd8ff50366406a4aeca7708d229b2492d1fd1e7122feaf189c48ddf0b9caee45a1867605120aac52d02a90d2e74b907702810b2630d8fd7126d0a2e2f980a5083506760ce803f859200fa0cec2c90339069e08a810d005d067617382db159500fe56a82e11751001e8709629069600fc0718541286220b43e28007033a22fc2d08a712c5250c441687c5104243bc0d3419d8db22572003c03f0a82223436186ef0696038c870962912ba1b44291833b028a437c0788289051602a43168059000e045415e873d033a0c4c49290e8800f257436c943110461f9c1a491b70b62277451c8a3713864f34afe8649103a1b4c17380c101f2001c78546ef8696038c8709629286220b43e2895d0dde1b649d988bfab3a287a377c34b21c200fc38087f32c52038c4ae86d106764ed4377951106be044c88e944f150254ec03c81da8ddf58a42958a37147628e4320838f14820954505434b8dde4384523850f007e038c2a093b5146616841a546efa1c2291c287803f0e02038c9da8a33223a0d2a34bc34910425294416445f943a09e61c68a7682a3279c71689da80af38c44e4403f942e00fc87085410e722fac07180572966054488e89b282a32fac02b95110a56151441190f915062084877910121e6555441687c50a821ce4542815107f60fcc8bd897d1aea3d8c096845b11d229da0a8cf572202117c524967914ed015e9da8a332cf2290a01fc54109c600fc2a0873921c22fac19d80e3099a0fec1fc80570d9605442958545104220b487787c504f2076434b91fd2d6226e48678dff0f1a06ec80946978d96150439c82ef137109e61a58a71034f0d2497689cb0dde289a02bc03f07f20fec1df80e321c22fac05f8a8500f6150439c87f30c5a015c0d38d751ed206ec7924057807e0fec1f68279030603cc02b427981c643845f580bf150a1fcc01f83f307f2133c1df853f00f6150439c833b117e076ca348279029213f4a27897b06960b441a486970c7e46da13cc0e321c22fac05f8a850fe600fc03d81db067609e410149b38d9626ca542c52b0a8a208441190f321f24fc4541c9e713be506c4f74a178a82138a0a8c95d14a6285c510403f8a821ce401f815094f3272c53b8a2702e229ba1a5c52b1496291c524838f141905463658a82807f02fc8709629007e054405a80b10a821ce419d80e3150a05141a584f909ee54920a8c0e301ee26740a8434b81c629e43c8834a950b158c03780791aea3c940db8f3d050a06b478b403f807e1b2c2a087391507038c4d9d1fd1eed00fe19d814121c258a405f80e321be13e427b803f06961b4426b80f702a305444ef967913dd0d2e2958545104245541aa895d13bd00fe86f84f709f2150407194b301e203cc870962906764ecc1fe834b1366523c01f4a8184a60b024bdd62914f2) (ReplayFast.packedGroup 6 0x7423c4ca8b26b62812375c01101721bac63e8a1c8e8b27f44818a7684d309a49ad89f48dd7004405c8549104243bc976852b13fa472453b45898a821baa258cb6900562aba230d0f9276643ac61d4219a5da2d120e8d38f16bd030e55a935b161503063028609156d00460088a168157176c34f4011802211a400383330a1e02ac05c8bab1426272c29589fd06a24f34afe88ad0a8a46dca0f821901ee208c41382150da20acc3cc87a30f2a289c170852303a102ae23b84690a1e56349d993b5178d004600384b3017216249ae8807273e17e435980ab0182143c2958547104243cc4ec89f1027a00449f840c18a1e14ac2a388230f46208487792ed21e6272c4fe89e5110a555445680f706f2102c45788cd144d02ae2c48f628023143c29585471046200c3f388210fde43bc8798a13137e276444b841326d24404aaa94350182030c369878908c202ac07c84b10e8a00422c4c50f000e1cbc2c48807000d25d623b89d283b7014c61f40a783b6029a450c3531141009e2ce80268def1bdca07494b8cea3072211c23d0845139e1ab84e690830d7c42049478646439a455c2e51155002e259800a8f5b059c3d6471f869e1c7a496c16b147923c605c809a91c701bca6f484f993207641ac832f18f1115629a845490930c544a547d5868e2e0a2c7c53b0b1d0e7e1a9839e8f033484a2d471f82022fd2313c2d52b4d0e0619f8380867b0cf4313871e83e31acc47881f0884b1444212477d817227ea360cb210d8215e23a3c323110d10961928886800f001c212874702d627223a3c00714c602e42128c431421001e0038469084a1d1c0b589ca8ef70b6419080d88e8f143c0038469084a02e4509884913fa0d14191852b23891cfe3c0935a892f294c4d189f6884b1c6400340fb8a1e14345f4400792ea1df407d84971336301c39f8425068e001cb3c8c7316b110965908b270a56240c212473f95922a3c2958b3f0a8e208c41690f90f8a1bca324c24b2859125e3be8b99092e03ec32483470efa25d4003873f18e62d4a39fc9750efa03ec3248497000e1cfc1a38c6706462d5239fcb3f0a5a151c411813d08261e5c3528347104243cc0a980f90ef6018c40187e729ba16c4633832316ae24b4258449781f619241a3852d027a1df44ba8abf11c6143c2a3877b29ba2cfc41088230b621b4c87987e710062b0c0a980631582104c25884970f2d192607d877d133625d4547834918ce0c8c212c007161903ee3be89750a562e2407d8b8f1206001c5a84155884a34948f340fb8efa25d44cd8b89163e0d54287941d0da62af4295854710461f9c401882121e6054c07c80fb237216c40aa8947171a2e2c258c50f018219243a38425103a17e405489370e7e1acc07584b08efb1df44cd89750faa2a5c360884f110a32a254bc9750faa1df42958547105a1f144108a97133625d405c8921109d2a5e442942c92fb1f1447547d5933625d43ea850f16620e345e647d592ea1f542958547104243cc4be474787320e5c3a347d592ea266c2958547104243bc9768b328efb1f544cd89750efa2a5c287838d15e12a5e4ba87d513361df42968547105a1f14604877b018a001c557477d952e143c3be8a9898fb27c463e8a1099072b8c5758903155131f6295890298e70c8c633c2e72ce52f4611f942c9337266c0038bd1142225d45318c43910627ea5e8cbd1142625d44cd8bd10a1e14a466a882d0f8a0d244df8c4306465132621c00713e12f462878007133625d45e8852b0a8e20b43e289fd18130d1411d953297a3143c3be499ba766266a3eacae5157a2b8c4ba850f06a61f525bfc2cf267e438c4e7c323135925d64e7816902d625d45478a990a522a5c1c78a9a92eb273c0b5897495ab1b2c83c86bd0d762b424bad3b30a7e26fc4e189cb12ea27224c4d41b22d226224bac2cf068a1b6445092ed017e21ec440815d0f5e1f1407b8974939f266c9d989cf02ce2ccc58f8b310a52143c5ad49cf95c62af4572898f1525266e5198a470a1e12d24c3c6d915a9261699f8aa692d729d43228a12922f19145e848ad9472584c5314849942608ec4fe47e994c618344fe4719930a291a2fec5630e7d09fe29193c1028e5564047425f8086273a0a8c02f01ea027c39f40b9800e054405c930881c7076445640b98172054406e800701721cbc0a880e30a82097c13f93b309b60d6429595c90bfa53140cb9211185917f65f589db1756266a13fc96b1931097e00380b90e5e2fac0a8835903b20cbc071825f0bfa553ca23946904fe07fc8cf82050f261a3c349807922da537c63e96212c1517f6071800702a202e412f872f017e30245f582692c4e261a12fc35903b20cbc90d86550d0a320c8b0820504be09fcaa7425f83b20814026825f2a7902e6003815106b2076407185410bfa553c175891701722a14b1487e910424424b1b45fd81c6001c0a888490bfa1c64380860f23ea098a38cc1d916fe2a14b148718978b0fcc7af4849800e038c4038848922f321c0a848498a82299c3658a7923fa14a42a2882321f2327c23890e118851c66a12963688bb4e3c4f7426993de2754104d3eb14850546134800708ba0cbcacb80970626054442486270e320822424c00704d2565c1ab835b01c621220a8c45d000e53dc0a84721869e3272134c00708ba1cbc07182690e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e05c800d2766036c2348719100e1fa44ae40db801a001c3c893b301724f0428780db0a56472423c8a7e81b712d44fa40c78516108c20d406381da1afc008c2e1064e162a007c52b0692221a006c011137600340078011017226f44e9915f0c1202a413789ca801b003c00681690022018c5758ae915ce05545724063800e0d642c4800f801a004400380b9137a579c1ac956722b6275416187990c1a0cac9ad90eb10da21bc4c987a50f3607d2006c01104d200344ba8926801b00441348af508ee208400388250e96208c3f3849721de50d428784b1001a324499c800e801b457c05493c121de50d436891010b6243cc9f8955500c603dc4708359221214b409e850f041e12cc14a82b3032e054406d81070ee21dcc3b2800d018e4ce440e890115fe0e643a1400d801a10543da842708521a9424c83970c0223d2258c35922b60b0c87794350da243ccaaa80f72212076455a898505662a949c18ab0892f0d642c444778a5a143c57a854684d3004413484770172001c02b83550a5a143c2a391b9283a18fc24b89bd130e0c8c34b89c2892f0d7442644778172143c02b83550a5a151ca0e8c83104620b487c87c50de62752134c011000e559c05c852d137a015c48189d4802309a4008899702ce02e44eb860908ee14ac28791c90a8627bc411915f0fce02a49b489e48023004424b882710a209a405c89ed13ae182423b8680892f09a42a08be104d2125c41080b9000e43bc880863f06b2213224bc52d104643e441090ef01721e2487f84770e8909a605c800704d2059caf395670fb509a600880b90a1e09a424b89df0a56275c1a48746892f001c134882321f2559c05c95e884d320b43e2882121de43cc05c850f000e14b48e7826906aa55548809435096203dc31f86d106ba21342a08739092e0c14af08e53058620aa2fec35d240912c64fa8747146509a641090f30a5a473c00383310962119423482690a461cbc38d92990d660b0c3978359104a1d2c41090ef21e62384884822118a61a7a134c007104643e441080b904d255ec1758a7889632084879852d239e12c4ab3800689630cc40038359104643e441090ef21e602e4134957b2aaa238488482eb01ee0ab40ef80b90a8251d427c84f709ae1b2c27191fd178902ae32a80aa88ff465407a442383c208ba200c8b7126d0ed600480e2873f1c0419f835d04a60c740ef92750a4606640cb856d013217f42b1861f076900462958010860b0bd479e82dd85ba1b3a0e8c35908fe45e2008c50f0a89001e0e88011000e26544e493b30a5628dc4038a6d1de2299210cc6d90c99074610c81d10022001c4d284b1017214ac4f8880723922872137d0ff0f724da20aac605027a11dc295850f082643fc43c87e721f2055210cc1d1000e086413792ad017e02e44e9885310fa1e7421189bc84df09bc287898a84df08640e88a9f131e2bea10cc00703a2086429592ad017e201c45080b9176629d423b839e843314ac28789770022059c0e8850f043211a45a2426da7321c04198835709ce465413142198a56150c41090ef04310746008800703a20c14397935d273e53dc9cc915f0bf21acc07580a908022a8c8bc809706ae0b0ca848abb15720c9c127826f0f4e1fac1364401a2be02a49cc80eb0e5e4e7c359935d0bf253dc4038167161a45e404b83570586542458e8b1b064e093c13787a70fd64da4591430583a200444df80b902ce27644f88a1d27661834505925d142909b69b48ac083eb060435e826d04e20c1407581f501524a720e8c00703a25634200800703a21cbc0088167273e1acc31989dd05aa1baeab0933e83a302e43ef81d127661b063cc89d483a31f7c05c800703a21bac3608aa08dd71b04546873f15211b064c786ea880326444dd41d18d82263c57e86c1131e43ac28781d108022b3a3efc00701721f7c3f7853f255602fc4508a770fd329bc51c87e924b91fbe3ef80110172059c28787ef165e12d42348b468fdf059c1a9852b0fde4d6c43390ef25da1c9c36c8b2a8fdf143c58a8b0f08d212d23efc01102ce02e436080068fb714ac4f789d717564722360d3b30fb61b045a347dba1d64ecc360850f03a22ca4200c1d504720604200479993861cfc4de46eb955e2bf44308c908d83143c294889a896311dc50d4461900e2faa10ac32b0a561f7c53240fb8fb62052008c215002203ec5cb8b9b08e2152441090ef21fe4cfc59093b316f903ee230850d17c64bb443f88090a9211c407d446186a615e41a98be50c8a46da10ac011000e08542308abf173a5634590872f27d6495c5be4461842a004400384612b1a4ecc5e08beb276911861a984610e5e12c41c686c089632bc459e93eb24ae2efa230cbe7071a2d0210ac011000e08545cb85290a221c1c2a293b51042208c5be90f321de43e42309555286a4e3c07b86d105662dea10ac011042a4ecc1a985110af24ed45df4215800e00441a98511042a15e459e421586a614441c68af127d61eb4aec95fd177e208c36880f721f20acc9c78bb4802308543cc86eb08d200444d18ba4842b001c3cc86eb002211a42878215134612c210ac469042a268c5a3421586a60794234850f13462bf48db93eb06622f2487593cd176e085440847998dd61e5623480b913f912c69d993b51791074658a8aaf0f5a208c25890f921d6) (ReplayFast.packedGroup 6 0xd543a1429f8a2e0d54980829f10f22ac4401876485170a2c4e2442b8926235a14fc86126250a2e14f89d101862724279842b0a3a052c306809b27660a2c24584a90916236c383851d0a7a1df43e38b63019615fc365819d05de2b5434989cd0e0e1aec82f9075072a2aaa145c60d013614740a584d9051612a619d814501d6273428b86bb2836219c43690ef100a12bc256839509da4b2c367428b8a3a183404d84d900ca4ecc29e877d06c21f1c5b180cb0b1e15fc20d828b033a12a42f7886d0e961a6c2e886fd0dfe1b6435d8ada8efb2734192941b10e61f144de89c3137e0b3c4d6460d86fe2732279c9d5085614f428d872d25ee48e42ad84df0a361c049e0915f0fa246ec26591d88953145c9ad915d154910ae4e68513069212a421589d489531474380872d25ee0e148af939926ba4e7caac80eb11821acc43a809b0a76156c91c8fc7252e1a4444588548857145c28e86bb28360dfc436886f013620143f584d910aa0e5425484af09e603ac42e814501520cec215860d13791dce36c8adc8e7f075411d867d8a721cfa14fc9c9138a030c4e8867d13a61dcc3ca878906c20d7c0f680d715821df455d91830c8602fc8ec899d053e026a3cac77304860d1410d878906be270a3c4c53d12b648ba14fc4b30dba1ba4829421b859e442c44087c510fa1e7443d87af0db2509c17d82f9043623bc14f477d95820d242098643125d1dce4e289c91376274c4e5956510f21f9c1a384130a7204f48c180a90ee6026c26c88550e8e27323b9c74313991dc62ea86788ecb1aec890467d9392274c4e286f3137a182433e89ca8e8f144c209846712151d0e28986c08c8b1914209846b04291cfe32780c50ca10a6614c8156842b031497340c3842a2744061880d0b5e26ec13f89bf1396270c36c952084ff1ccc92b421593a2030c10a8743138a09fc39f85390e8e1f044e1474783b20d7488487bb11d220a419a87a88e8727144e880c30e8608523a2c7bb21de4bb44e5474384fe1cfc4df838d13951cfe4dd833b1186270c3e08535139509fe97b89d4842b2744061827f042a272238dc30d03be51d210ac9c5137a085412283492a661ef487c935b13a908564de893d13761cb419182e5048a409c4b4821505e51c660bc91708d83124c476427f93a2030c36089bf138a09fc30089bc84ff1c6429e89d50e021cb419f935d1192312c91c915f08e609fc9ee80a1138e1a44b4c8af88e3326f411d89bb0f3e272a360cae3155a2afc4418af089e313c43dd46b5a436556cae48c2c8c9b0c8cb2e46018a2e18020bfd457268d030e4e880c30d821c640bf864d158e1cc4acc938b153e2bec1ab86b52a41193638c817f0c991c6614b93750b321cc431b857726fe4b42326c7310c991bce12489bc8d9f2a544618ad68d83274c4e28349115626a43dd46b58db22b7a34bc2f50bfa0bca326c0d70caa3dca30fc5c5230208c22c4c2df0d9d154656c82cf15c907ce8308e1b084241ba0f6c9bf04862712061c1ed01861cd20f6c0c315e62c2458386050b121bb456286450d2d030e4e4858903da18e44ea81f3156a030c306886721e643bc2d78a9f2aaa4cb4a1a80f715be1b441598aff0d9615420f9c9d503da181428e91af066216bca3a80a9013e187c4de832b26b621bc3cd81f3137d187e4de89bb26b6219c1ac910883db27244ea864d0a2e16bc54f81ed0c3e2b1a352c115056507b62d78a9f25a20d640ec91091932219c8ae8ad303da0a245fb928e8c9b19342d789ba8d2f3dbc1fb8f728c9b1934340c9d50c0a145c4df910310f243e438486bb139919563228c748c9b193411189ba8c9b07641ac89d50c0a145c88488672b361c2496886bb03db2b441ac915b03b20cbc0f6928e8c670764aad915122a6223c311cfaf0409187e1c68afa8777174c2ea83ba8c0308ec1a28aec8b1327542c489c48b1718b48c1458993a62724192938110ce43bcab289ca896355ec54c4499ac92556408c449785ce24fa200c5d10d1e10021cbd2cf02020e5a1bdc32d06f511e60ef802e88ef158c0a444698f62447a15cc2b904b20462230c64f2431038e1af833b03b2038a214c10101fe2772213c2e11441108e0ef85fc882b0cd40ec891129850e6e12887fe81c7038c27a862305a207fca6440e383b20d7c19d91391a4202c4071831d045a033444c4399800e4afa1cbc6df268109be36b88ca84d34f049139398842b0e7c17a400d8dd20e6a003c00d1392003410a800705ce02e40b5826f06462d9c13493b484df05ac41587bb21de4cfc51b4007800e1504007821502d652cc05c800d04de148c19f915f28ea59240ef85fd04c509be0b5967914d909a62868b72842b003c0068a4681b70c8c4d8400f81b6003c00689950efa29ac403846114da2a1453186b50a524aca06dc0db001a278c1aa800d001e2a145358549104243bc8a78a6283eb1eb48b486b4801f001cab3800d001e4ecc536877d146e0cac3db8a64801f003c0068994801f00344e4800f01b7201c06d400f801e0034b14961e81b7003406d877c801f001cab38007001a02e406d8b751626003c3d6410786561eda06dc21514d9003e41190f910422dd4589938f2af60bac5ae400d801a14fc00393b30172003c1b081610fa21b02007c10701b61e54191850f02d6003a0aac323001d0546191832113e5)) (q (ReplayFast.packedGroup 6 0xd449e680c513fa22e419580de847b02e4274816713a626f411e81d50cfa272a274c52d0c1613a4286858114de191c238895e8c170d449e680c512d6395a1b6c251005208641b6800710be00a410c80b913de2794976887921f2275ca9189e68beb2a3455088f915350db64f3850d13ca14ac5ad847113d909461b6809a81bf07541a8852d027a1514afe93b5283e46dc13288210daa1b4c325860b0ea61ffc06f8250843b04f4976887910fa21fc3ce878304390dbe1c684ee86db0864af3836d06de00a224bc0c514ed0dbe05c849686db0db401485f50a1a0dba2fac38d179d0dbe1a88c0286db00a410c95e706de2d242868b4306da2e8a1b7d5e70bea0dbc28689e686df02e4490893b06dd17d659a850d06a617d4af391b68beb193c599459f8a2214345a54581871a2fb2277c5110a1a2fba1b7c3452a660dbc1738a8c86cb13bc4f641f588e229ba0ebc85f073100a6504821906ca0e644df802913b226940eb87ad1042167c0eb85110056282a0ebc85f143900a64d283990052075c478947b0a4e07d407585451042208c877880326022c9c3b28b2483af27644df93eb03ae0d5c12982eb295620843d68a1c83eb14442868ba683af2e1c5a781f5170900a64ec852d0e0200a4561892b104243bc37086d903ae2aea014c9d90a5a00a42bcc92b142900a64ec8701104243cc48980290a1a2e040ebc2eb03ae139a014c82113b200a417587b680531edc1ab8028871f17d42c04365873243844f88a0d064615e20fcc1f903ee113210cc60d14120d9410c860d07321ee450d809b0dae28541c78a12843318341b287b10732217c50e89bf0a221484909846301d61e84505821914291ee619683868f6f4ed450543658c1a0d94506460d8c1a1ec61b28a2106b60cc41cc91650a421ea640c9213244e259491242d385a64c822afc4870abd12e6327891688ab115425c454390121fb487685428c1b0d943d4860d0a82201c26e460d938a1ea41cc83530a560ce4306809b1496292436b94d30a1a006c43d95d908e2203c528939b2a3e048c35988748c1b15041cc851f067202e43db87b10c191edea8f86b314924bb443d874b276628cc3dac2d526791ec62fc93df06a629449938a488f531e9c4e287a70a561ea452993b314963bc451947a9873214841a9809b14a6512452580eb0059003e1c3800e8f4f0cb42a08399070e13723d0c35b05d657949d643878a42484c1c381468aa30d8c17385508dd70b3c375477d8a1a221a212c527119d0e3e238801a86cb0e3c212857907320c8c1b289f08af314ac1a489bf02d6221c294c50d142910961c78a1d2cf205ac4df438f884a0e3c51389c105ce0e643be888313e623c41e486b3095910961c7877d071e59e4518438f884a0e3c1b28398871f125c0b589bd139620dc0ea89cd0a52193c1c78b7f0ca227244e180bf275a118a24bc4970a1a1e7a24bc345092e08ec2bc89fc8f3f29bc44189fe892f14ac8e28497064626f21b2c0bb06ca51ea3cdc51f0c6218323ccd5fb1c3e2082212c4250f3259e40b590e1139627344c489c88f3302e404d852713aa05ac533823f092d10961a287990a2210940b5883707422732212c3450f3608ec41b842513f91e6e28888e514de2734212c52908491e66af0834514ee2754294816b14ce221a3cac7392aad1e2636f92cf24e64fda3c0c47114ed1d163a289ce8efb05ac4e046f98d7a1be442b8859101643e4aea477383763902322c30b249d0c1e0d78fea85330d54322421d86aa075432780c5060e0a6410e46c58672547c36186c50c4a07fc6268b6117511d86062878302ad1d4630f918c8e9f1bc47ce471f86163002234c5310e3e1b7c080846889e30c9c27889ce86e314e41b847478ec24aba3a1c743026a04ac6ae47439b8204a476b46cf85d6094cb0d85e127c216f444a4693a3d23e62340c8a50e4d196629a80228c6f0ba42eb8c268c670be43a8461b868605943a7460d8672541a255c6c30955054e0a990f30f7659ea045c3d1011517be18e8221058117b63158ba88b1f4a6c16044ad8dae4b7ca69428b862e095c5d741d7862e1ff2061d3af2359030606189d1051616bc4e480c103ae1ccc29d851d235e203426c855b0152215423284ac8ad7012c97b82972c92498c43244ad937627344e5917b137e14dc20987f10e8d075e4e480c1095a274c4dd89cd13960d540eb44ad8a3a14ec25641d78a261cc48a789d510f21aec0eb44ad8ab6089e26c848c8183272411380c0885714c436b911f22ce4b92113c09b101a16bc29889cd1376272c4df813d06aa104c32784ac818303044e441dd86aa00b2090c6bd0652089a060d1af25a2012c07585af066210ac04d856b0b1e0d640608c9903b218ccaad8c1322a247d407a88c50f020774090456b953e2bfc58583550a2615aa2c7c681137510ae8d78731052e4dd42c793090c3607ec04b826d2a124ebc32c842a8b1f46bc14b93750b321cc428d83330e0251d431b92d9013e17b427392d7085710ac4e944f38dae431210ac64f042912b628986d709261e8439544a98a361cc42ad442b8dd2195486c829f8dae1dca060c63909520304581829f153d03062548517018210ac55989571f0e2a72215c5170a621b5c14f8035151a2a6454d886b0656104c3218d17085512a657e8b0515422c042098535027a) (q (ReplayFast.packedGroup 6 0x277a3b2d23b237e050a3a9d3af24950c2e185965e8e6b463c8cc807b02b50b7e16f93028e2b0b8425645278a4e24ac28686bf1b0256e2375c32526550946128800c85af1b7c16b46cf85c225320d2c35d03490cb619686ce89e30b6c27846d38a2a1d921cbc531072d1b1628a932e8a6f14dc4af42b187960ac22afc6210abd003e198800e8d7314c49cd405780ae03021c3c331070d037e13080de8cff1c0438a45ff88722112158c317056117d618788488bdb1c5c04d44ef89de28122d8c8fb1461167e0e081bf1bc5164e2958b948a8b1f9c4018b6e8a3f208c3d1934489df4ce44fe44538466066418d410f90ce18fc08743e992d6193c3218a1a873f1e7c525439ba766026a1bdd2eb25d9041e00681070a1a0e641bd838b939a059c4f3437b84c2037c0b192be820f041c006839904a3098406f95e7080e118c0b193a90a4a007c06693ad01360fa407b8251138a28cca978a4a84a305ac12889cc86db0c8c88642d792464b3a083c7a7020d09f636c86fc820f041c13080df04fa559caa789ef05d614ac4d3427d820e275c4f682470a5627b44f283650c860e2a0efc6bb02e7216cb314107801a052caf381df001a059c130854101be05cc4ea89bd139a041c4e1417386b20bac0b9837a83bf077c006814b2bcd077e00681df04c2037cab3816713a6091c2eb8265939611c4104c6430cfd077e00681671379074e16b882082e7553c39c40f980ee5512067d61b0bc9017662a903b0392378a015cfed1b6206ec824400d873200ac19a826101be076402e862911e23484006405d873200ac19a826101be07642a0805d0e6a4c2447894b3001b17f4006405d83b21e6c1e486310b26553a015c3990056017407c836d04c2037c2fa852d0a8a208487990ef2aaa4fc4a1a80f7017e1b4422991cd0ac6055407c93b5019d03e6288850d1601033e5708adb11f62a9a02ec05d04c2037c19c951f09c21b0c0ff80cf08a609f4144809b08c6550400640cf86720174a8f826101be1b0c27081ff16c202640158453051203e41b683392a3e1acc06781730692098406f86c309c207fc5b0809908c6074c28686eb15b5074e1e2819b0a822244afe941f017e03dc36884e31456020a0b9c6eb152103e61ae839f0a3d033e42f89c4805703e4015826101be0d549f580cf0a221eb4b3c95fd279a507c41180f7017e1b4487c93a908a64734078802f02aa2d945dd86bb1211033e07c93eb2a3a14b402e826101be05cc173833708a603ac078897101ee074c28680cf06ba077c5bc951f05121b145bb41df84a60b9c1aa852d064609149e4913718ce302c3dd845b2956585c27740cf85ce4fac1aa852d16d60c8c9e4913718ce033c5e141d38a5a0b9c4b880f727524fac1aa93cd283e221c05f86d106464734017815513e905ce07c802b00ba098406f833708a605cc2868bd517762f4c380951f09c20e7c1ae82530d860a2428f816c82e7114c07893a906aa098406f95fd279a507c07b80bf0da247340178a3302ab0d740cb8a80826f066454040f981f200ac288852b0a8a208c87c836d2cf22c4419592e5166903e61b6802b08a603ac19b805d04c2037c07c850d0b3e2cd458b951f05ce0c8c359828904fa20ac37587bf165a1ddc3a5835d026d03e6295802b00ba0db413080df0a8a20943a580f9166e055458c40f989c20cdca8f86c303fe114c13e82890d66118caa081de805743ac104817304c2037c288802b06b227d4288852d0a8a208487794350da6208c87c802b0656598c13286b90bfe03e20b9d0eb041214441b6963681f343bc879813d06aa4424aaa9101286a074c07c85b102e60e6c3a9420980ba17b4875885f041117b602e885f06da27ba02ec05d0731147e37191a889c315942b385ec88f3152c32b436fa3ea55321a8c42923b90b2e80c8da7039e40d202ec05d0a821cec79984e3257e12cc20e82cb1ec65a4c1258bfa85973af420583ff07e60b2a02ed0eb00ba003404d42cb9eae3da47a58d750b5a00dc1a8405d84c2037c1ac832d06fa017413080df0a825ae49d4836d23ea0b2c1ac832d05d6579423c85fc8597098406f835906da0b2c3ec82292ab64592165c36d275254642a0873504c2037caa7916506de22c4b0c93fb18f61a345d882cb0993279407e8a38859711c464a89ec80bb098406f8359065a01741be428b98721e8483941df8f6a277202ec5410e6a147cb5c826101be0d6419684e100ba18ac145831d03be4ea42bf9165031610dc3dc82310f6e066c4da84c905951ee68f4822123c113862a087350e2258642a0826101be0d6427047b7a5aa08c40cd831a851f094c2fe8009051d1ec63028c448f43321461c479da312210a27cc4f926491e260e481cd1e6d1b863708c9729e11b868258c651b691b5602396008c9753b464d95c52095191e0938c2e8c1b410caa58e6c8c17121c05581170abe2552006c4b30019160623c953c8923078411941f58a9207d453e436d843a0db21b7d165087e58621b6c26101be026c0b1800686a3124420483ff07a2102c7b48f4b1aea500493293d682c70d843f993a907fa47340b142798ac60502128c789138508f65498a9b06fe2a8206fc0df043b12cc95f40df81360db40038251005202e411e885f01be059c4de89d50656272c10e90eb1385037e014800710be02e41b782790052) (ReplayFast.packedGroup 6 0x4d749d788c101b1059e121821a82b7506c8f686d282a3001c53d4109800e28b2083d1d902be0c24a3540e38a3a14f442e89150289037e7168a7a81b31aa40bc40b9871a295a02bc007179500a63a588fc8047001c544400f83aa1c3a006ca4f000f0034007816b02d20d8c4dd821d0136001c9d98251138627041628023137e1e4405b93c123d6275407586c51399008e006800f02d60d8c10e809b000e09444e0816913764ecc4e182c501721d144de400f8046003406c80290662483416180570732059c870810701be276c4f9800f0656026c36b92a11451037e02b80df001e054206fc00d0732148490980eb21c2059c4eb938f0d7a21b4056c7a50021015e02b90e1020e270402b8521242603ac87089bd271e1af411a886c80af074428880df0212015c056825501c612d456541099382041c198835903b2213ca2394690ed1037e00384250a22015c62f40ad820e2702014c02300520e648708107015a288206cc02301b2042406f800f04320546137809a81bf0034084816701be276c4ec89e525da21e487c8e2d071504262888109137e0dec4e5410981be270206cc0290432008c056c9c5015a09bc01140ad81364ecc41f8a328073148c19e80e30d5602b2011c0230a8200e406c81d7001a27bc0b389d481b3294c01cc5410072217c00384dc80734e64075833f278214ac01c80290f22026c4e2839921c2547c12889f70d66288436b82e1064e018e25d885710b243bc3d193590e4d00e619f8029043200e404d800727660ed201cca0d005208641c189c48053579c00640238a560034011802906622a2c4ea839902ce43848b28819016627bc08385871462026c3c08a77121a190c5218109256e02fc1b2402994a6008e0118171001a00a404d80b9020e265c9cc80eb0072276c4eb83690d7e0e2a01cc00d132e175c05c8167137a091c1324029801a0e648708107132e457c05486d70bae00a44ed89bb13ae0b843cf86fd064e091c6138859060207ba014c6d7001a059c98089c105be21ea011c00d2782457c29595e70732438405989f70052026c29f879102f6057450693df017e12e40114029801a27141cc82511442457c05995e714a24f04295890d146604241af815b017e2924238864306c9006e0ec8335082a00e4101400d81b20d24295802900360e640e980dd00c600340a8877d1451036606c8063001a150451081d7801e13720e9c1d300c600345178a290a1a190451341d381b2018c0068a2f14522884295892b001e2084513956901350366014801b073207c406e8063001a14ac4ed81d7144205441338a1f14520d54014850d1256074c06c41d7801a018c5148063001a00a41cc80dd13e6075c2d841f180c600344ed8a2f1452143418140638036018c0f8852b06920e220f8c063003624b43e188090a9211940f883990a561efc3a582d9064244dc31f862518d6100434d41f1803614ac031892d0f86202449587bb21de29f4ab28a6e80c70d4c00d830500c6075c014839901ba281c0eb852b001a29fc076892b10461e8c8fe801080c70c140318171801e4afa031c1710a56006c031892b03e9018e41090ef00c6143453e89e721fe29ba031c455064e20943a588230f46208487782e108ba018c4f389ed01da1afc0f84063a672018c53e445d94de29d435f88fc88ab13bc4eb430586a60c121dad51f0d66231c519430594a6006c1828399067e547c359802901ba14ac4fb8a4b01da147c49543058036150439d800d06090e7e0ec835d09ea07fc0ec835d09ea17a40cc83b505a20812181d339144d006e00d800d0f5a275438b852b271e1444b3c809b10ce21c44e2800f21e643bc40489bb27e244042a3845b1395006e3d6839f0036026c4e689cb000e003c286885f13764ce44e9401b8a5627344e5850d1332124c36b87991042006c181880b08a90e7e4e289cd06420b6c286859283e34d648a7402983e200a21b2c54310fe207a014c52b073e0d94014821908ba24b43e188090af111761b28a0c873f26fc1b2c36503e307c4014438387320cfca8f86b30e290d961b28029043214ac1c188f108ba24ac1cf445d904220b487787c525da24b452441f18732086413081f08713299c3bd438384c2149c274436587060d940148219001e17b21c1c365073227544e5885f25da2ec4b374365870623c41b243838052086461b89c486cb26f44e28883139507c61ad852106621ea48b24029805207c44ec43538a2214ac1c141f180520d9406f89db03e223c44eb89e525da220c43c89df21f2075c22e41f180520d4c0f889ef0a221e9c8db41f1805226ec06f89db06a60d941c481d713ae57e40f8438991e21e6428790e113c505c6870839880530e2406f84ad005228544df8171143912b61c68a78871312b41b2885f06aa14b41c4838d005228544df8a0d06421df21c4c365095a217c0068a6f06aa14b4286892b279a208441690f30f8a1edc8bd8389144d13a65148c37149512b6003809b06aa58a43cc41f183aa0d4ca6982e10f3221e425684eb03e10d9629584e913da276499b887f10120d942a445298f0621fc98944e989d2286c29487748f83039407a47b98de6274a3dbc9b913bd1ad60ec86b48e2f270438b89d485630ac43b547ad801a27023d3c64f13c9125e24b8a1c8f4301c408c479f8302275a3cdca0d17fa)))) (q (q (ReplayFast.packedGroup 6 0x120e9768300867b147442e8145252e01bc91842c58d8a28ba101c2df01ea120c1628023064e00341cc8343059a148c3828203082a4de49a386b311020cf43e289590609080e00682030d660e641a182cd082a4de4382c5350601080e19f8523273e24dc19e951f0d0a56f410142c5890603d4382872f05891c162418705058b077c162470589060ccc7e5832689071c14241802310020e1a382c70509070e6424193ea8e0b03d439780228dfb040440b4669806a147e28f86690cce410237dd18923191be607f810116551b8e0948d488dbb15a4b4f46c58d7a2fca0b6c24102d91aae8228667208d17a62f494ff03521d7a32fc7c10a1119069b890fe843b0874708458f86ba163a319c4210c66450a01ec03d08420f848f286338f0a0d92312c12f02523a1a30ccd4b0246357a304cbdd0c122dc22fbc3a72c0a246a2f8c6ef14da291caef8a648bdb14744a794748bd7416c83183d71b7517a63b18ff08b630c8c3e7836a8b5f18ac30c45938b2634d472c81ad1c95164e2c98d2f035e34b22c9c1c70ee5161e2c39001035a3ee22c3c1c703763dfa227c5f3089d016e02d84591f4611ea2bcc0312ca6570c6ca447b87b611ea2a4cb9117ae031459c45479502224a149c29304a60bca14ec3db053914b620185e682eb14b450081751239150e7568d6f024a3a321d0c515074114b6500852d07c20f4c6ec452d9b9a0f6c83f44fb89f64902286c0fd09dd13a62b2961c89cf1cc4400438381ee0b943ea426189d24c4a07ac38301ea27b41138a8b14fa0984249833f118629041cb89d284c30e0c1138a8b01ea27b41308b9314a1098607a89ed01360e0c1138a8b0a361c049e0915f04c20ace082817a84c30e0c04d80f513da4ecc29e815d04c2089c54589d322be03d44f683830a7a057404e893d06c6474c1f480d300de0bcc3a14261844e2a2c1c1851b013603d44f693b31482457c04e86d9127a001490e914d04c20c84517857f00de29d41f48d710cbe06cc790426181ea27b49d98a410db2098415944698d664de2159c17f0a6a29d2130c2e713a505fe1a4817e844f0acc51786bd044e294416d82610e0e03d44f68a7d0d961454a0d907910da20144e982ef2b720e6a159ca7d13a6089c528941b10da1d2c35d80f513da0e0c1738723267a2902130c2270e0e1cda113c0f503be27b207ac9d301ea026c07f82b3044e2a2c12cc2e10a1903d615980f50d92290207ac2b304c211a4528838325a246bc02584af044e2a2c35e82e106aa14e41ab853b09b24de491380f50da2135c12c96c8895f127407a4469844e2a2c1598165181e29f2138c35d1291089e159822714a229f409dc0ed0d7e0b640b28347064256743de87bf02761e8c3a58271038e1b3a113c22701360acc1c18731066629f423493431481089e1c1853b0e6212a49cb8226856712bc52082b327d6274a257c4af070628bc4e982b32a3a026c2a18a8b0e024fac52082e706aa086c07584e7223a14b2273c383140a0c8c09d84d90112297a159c2b302ca274a159c539070629441598297151612bc52089d31de229f2257ca2f21d62942159ca51145e0e0c2a384af286a1b4436c8a410566045428e91af0afe027c27384d900c912be2a386b3145e21e443d88030eee1d2c2a4837914fa290436c838325a2274c07584d901fa0b542578a5f0df60f8c09c4549945e14e41c187311516274c53e8ef121d629022a3c3550706026c2a3873115164b44075802d14f9151e51783790dd2480404d86d70296046c7824543868e274c173912d14f9150628d89628a5b286c1c68a748a574144ae5904a8a4f1adc33c4345868a059a28fd0530cea4302288c6d711e5143e36b86b924e64512277c2d509dd143629886d70df113be36c834f0d761ed4950863310ad13ae07f930109d349cc35c44dd8a761ccc28c85ea826716340998c211a9904ce0998e831cfd11e68c584788973122435044b58e664b5a146c31900120a32241c00d02ca0b7a1f3c2f119310e1e084839903be0c9c16f841507cd077e2d7848327660e1c4038007096a0dec0118151060a145c1cc841505aa077a25ac33106b6120c29f815f133a051c27e814129ce4ab447f8c590ac6028c94744ad850a1d92241c5af09b911f623e82de89030e2c1c6830088fb0b9c006447b88b20e22238c5950b361a8222ed5ef249511564a58c250cde19dc863443b9f0606cc6c1440187c2100209bc937067e17c48af40c186ba1b8c09b4007800e0302212c007128110560038bda84d7001c1354401800e4fba1dac0071c8d0e660038a3e8717001c50c4389800e11f21c1c007150d0dee0038a6886cb001c2414353800e1202193c00713d50c160038a028607001c23d4301800e29ca16fc00713a10b160038b4c84df01fc038841084cb09940e081c717fd099660681bf198909566ba81251d21094618d823284871b7488f881305a50906381870500a908ee120823f14a108d62cb85e0843b31240f481eb1c15086e28e9448843301ec93741738a2a05ca101c007149e280c11d8a1883eb001c52e41f18d1e30420f7c007145a293c51f82c503bb001c5168a89147e1b1453d40df800e28b406f8a8883af17dc02a41d38a6a10ea0e8ca3113b60774514417d84920b9488641718a620d249bd416b8dae0d549bc4169869205f206cc523273e) (ReplayFast.packedGroup 6 0x546244800c821f15f414e822720c5015e02b879482130d84917800c81bf17ac97a8db707b64162051c6ef117d022619c8088812320ccb3240898e5a1c72014c0890171008e2088175017100461ca80b8801b0244006802901be0544008802306fe0e6a008c0290022037c1af8091001a0d24382847d04a60cdc380944f02121acc056937901361b44a88811301461cf416085852941042606f802900220cdc380944f06be0244129888d273e1ceca8f85230e021c6c09b40df812200341a4870505be11f4014832718c6037ca5980eb02a244b43bf802301ee04241ae84808213457c048800d06921c1423e80110052094c19b831d013e04243598289188e4de2084c5230122004419b888d273e55b4a3a40df812211f4006832718c60d1c9cc8151225a008a048c02921d6004201cc4c109da12fa014c1510052008c38283991de20b7a014c3990e0e080c014866305be00341668705069e1b6439d8469273d00a61cc87070406077c1938415286a21ec3a582d28023043c0848011001a0b7c0a880ed05b200a401181dd120e0e6a014c09101ea043c014870704d2098c9cc915f040600e400f835f24490246008800d02120d24048801101be0032087c011001a054408482df02760c9a06fc7bb21de1b12056c53126f500a60a88011001a04240148973013500a60a881090022003416f80ed05b20c841a48029015a037c1b587bd0f464e3418240df98c64f043c840ad8022003416f81090046054460780ed18c64ecc0f74029860a0e2c1808011001a042416f82d90ac2273a008c011071600a4182830103aa077c19382390cf900a601480f5021253dc01180ad22ba145c870837a815b00441c5886721de120a008c02901ea0e1c1ab81df064e0424376872f00460ca435e8011060a03741bd85170d6a043c3864011821200a407a86ed0e5e008c35e832905be0044285870d02a221b407680ac802300a407a81090dda1cbc01186bd05be484c07580110f4a21b406f40298212054416f82e10052008c1948dfa805304241c381510d7e0b7c07681df064e0da41828383220600a443d438387160764136416b8a6605aa133c33708ed089e1f283db20c9018e17086d70a62018a0fac34f0ebd02e64e38383044e099c0ef88550c9a099c0fa80b90a76059c5304227870602e413381f521c2077c42a833113f22964a91886721e643bc9f8910114ae445c32184b5044d0e0e13381df13c1059e39893970951038e07b8258817302e40b3826703be27841c1833103ea038c399837d06ae28d425a81df0a3a0354399838d0a9238fa1c6c73314ae104c628864f0a6e4d7c04d438383ea038c19884b5141d038e0718a5e83a738d42f68ea882230ba46fd40e383ea04441de81d301c60e0cacd8a2281c721bc3f58867077a099c8d780a903be04441fb8517188a2cec87790f303a6099c0ef885501c60444032866327e2440c99680bf146a0e3431c860f141d0fde877826703be2ce487f8bd683a70ef413381d3000e077c42a811113c2296471493eb0fea28d21dec0e314c10e3636587d31ed50e0e0e987090d762f62071c0b901c61cc45224205884656c2088c0e302221cc4133411194c2181452a40e38172291428e838306120514189811103be0d6442a8097071a3dbc07182051f623ccc3398f68871b198c1fb875c870745e4133c0b91489044605c811102cf21540ef8a44822302e4522939f067e0df404b83572a1228d435383bc81c71824302860716d902e605c89f90692038c0888a570a6a1c9c44087c519b104461c686d1017227e452b89e10e7e283c071838313c202e44fc85b114aa059c51189c7022202e4894838304ce28d49d484630c7a191c0d3815482cf0e0c0718166871b295c07180b913f2220c507836103ea14f40af86d90dae28d4089809a8707044453041e591860bb46b241d38a2a145c5ec41798c5212e205cc11101c6298405c8167938e303c52c40b994460444530832503ca038c4e3816713c214e430d8a350c0202e45074167866a0444530832501c607d44618223146a283c16681d314ad044608881f502ce0c8c07a92f713f1059e0888a5f03ea1cb438784d50a360d240718725067215048b886c302f2295c29a8a5513c22964209813d02ce0e3428986c1146a283c04d838301811c9638784d5000e288c4f0813b14b11c3e0fa89530222297a26ac34901c607d449e915f278222f451a870f2aee1b643dd800521de1c9426a8953114d135649e87452782457c29e851b0e021f4405e91d901421352088c34901c6044445547638dae026a0b3c0e327d6001a088c7bb21de453c52b40e390aa07d4071893d0ec5038e26f885503ea147429e80e302ce476491789390216044418a804b020a00ba0b3c855276602fc0b38a0f14ae127c4fc4167869228d442a81f5141e1d8c0b392f714bd1d8e42a8763146a4ecc26f47638db20b3c53095df14b11d7e16a86d90f6a4de442c84e52a151d1697b88a68c9b547404d4601852a27e43268a228b630d2430085b08c9b28d4032911c8c8f0b9c192896701351806161935b0c0219344338a352af6283a099c58d026604ac32347439c4a3b4476a83b51da51c5e07b84ee8e2b14c436b82e702fd17ce33b90ca8923106c2f9849084f3009419b84632c9209e2387c6e9177a0012362d5650601)) (q (ReplayFast.packedGroup 6 0x3d641f18f408903120425944bf9bbe0f4c6f444b39ace35b41ea8d6889071abc372448189023d0c1eb8f4e89030f741f18f3e884310c420d4389890a001a1a9c353071200321a9c4811f2a175c2598483001a136401884811f2a0d4c721826b1f22212c240931686a70d4c25f8f9086a712047ca84b3262e0dd421094710b563e646bc84830062018422b83b906a61f5a25fc4b309024c5c24184b5801a136442544b389023e54241800d09b203242028f8f0062238c70485d707511086241800d09b200c42408f95096610141fd80c91f1e3e4422088e306ea382436d8f990842121a259cf8d09023e540e78d78892f115c212448788ae000221cc439087a050a241c48709024c5c2408f95090e35e41ee8482890f121c1c484e2890f12047ca803107be0f647c78f9124aa0ad43a78f9a890746047c84481807a490c6bc403d807a00c42408f9108120f5c7c78fc10ede47ac41843898ab23e7a045c46b01e900f60458e0909023e441ed84031f1e1084241803d23d217847cc85a708ae4ee41b4d1fb071100f62408f9107b6022c70484031f1e120c2c18591007a3e5c33391511f31022e0458f0886a71fec1a9408b89023e441ed800d0906100c7c7808b025204d40978eb31f1a3a4c07087cb0032012c9138f7b1c86498c2dc805b083a107c7cb8747255e02c42b88c2b1f4a0e2c2a78368811700dc1ed80610116001c3aa8757083a45bc3fd83eb0712160c22b8692890712047c883db08063e3c331839909063e5c2d98c568907198c1ed83991f2e1a0c7cc845706a647ec9dc448187f21f746bc848100620f849428f8e8903120434a8f9e89030fe42f3447d8db217c223bc1291ed111d6969802c88df37c485a83db214d11a6238915088cf193c32c44558236155c9158cfa81730b3405c44478af616ba0cfce452546067c011443f938a292c006853b01361b5c29e89df0a4a03fc468911e8173004405c81030fc1105616980f488234b4400643a186920e82203c5170dd508ee11d8a0c82ff14c436b817e87a33ff481681a91f690e261e8838886cb0f441b2435387a20d4a1f5c3d123c90ee61e883b886070f4418140b987d602e21f1c3e30171100623780b887fb119c05c43e187c202e21efc3df01710f761ee80b887b70f6c05c43d987b202e21ebc3d701710f561ea80b887a70f4c05c43e587ca02e2166c5d9017107be0f782cc83ab46240ea400187b2000213cc01f04f10fde312861880b70f6c02d43bd906e26fa1d9c1d90e350ebe201883087530f7c319439b8a2e1ec21ccc037080109861a48260846b170411a43958d4600321c6c1eb0ad90226044800c851b0c3c146438b8a8200321c3c1eb2c9d0e0e42f856a86f70d742f743698c6219fa063c0a5018d0d3628e885d008a445217bc49713dd093687080068323406c80f8671203904e62cb9480813f12140064085813600e407f86df03be12cc14a811b0dd231bc1a692d101d6147419891af259e3c1443d887f0e621ddc3d7880f0e961e0ca7780bf05aa20e4487862702720b5c76d824d076202140c88373063a020c8fe809f0afd040e289854480730da44e58643235e001c01c843f26ea121405c846505ee0d3c87089bd13aa0cac30386b70ee100e61b4803909b202e4081846f1395040e4e581df000e43841b4803909b202e44dd853b02ce190c87f887d10a2175433c89bd0c0e275201cc2f701361b7c0ef829502361ba44dd81031de64b3c081887b10fe203c3c1803929de11644e5436985ee001c0ef851d137603d4406876d137e272c628809a85ef001c87089bd06d20bdc12385d706d2272c32181df1376270c33d83570c0e1a8c4ea42f793820da44e58643000e43843318331048e0604ae79159258e3e62016c02d0da61aec28a82f7100a4c2a1b4c0f504fe270a193c69b060b03d416cc455184a0b6435543018a32003216fcda91b5619ac6d742d9984a19ac338904c81bf02e416e82f5012a037a049c017003e024a169c5d501710b3683890690cde407214ec5cd0b82008a11cc0df0171089e23a80b883df089c0f7901a844f19dc336906c840736bc0d68fea83df19ac81041eb8a3600320f3c3a9017107564258843045905d61d980b880030c0c21287f9000250220b0ce9d1e7204bc6e140e788e20eba02bc057019714f400640578196015c21b844706c203360b0815f1146006460f40cb80ae10dc22380cb017214fc06685db077e05d2066c621019a045a02bc1df00ae075407380cb0172121c3d981e680af075433182f300ad079e9379505079d039e0ea80cb01720d8405b81dd03be079c29e8519245e48e4374815f07fa238c00c836102be039c06580b9090e101c0a286cb061e09744518443082e008c2ed85dd00a9079e331805784061c1c02b41dd83be0bca02bc47d00ad075605b879082eb032c05c8175090e0e943c8417580861e42066c2412b75032e1e884df001a032c28c8489284603320b1cc1502c638340f48e1c82c7079c0f58fba821f318408b40cd82c60bba065c10f0212032c06681750a321224a11857f033905d60ef847c821f00340878109019a0f4495a833c821f00340a8853d0a32156c331817502a20f4408480cd021e465c06f806506c214f40af876f10ba110c0738290821f0f441b0810f0e6a14fcb51815e82eb080c38381df0e71) (q (ReplayFast.packedGroup 6 0x2cc5298355016e156c39680f50c6e026c26c8071844e01c205bc53905d2144c21f813d08ca01c491c80f51492175c20990ff10f221ec08187970e96128c37f40b39496003400382e9148e01dc35d80b709b202cc04d40b7801a086c00380952c1e00a40088db70512374a059c6bb02d501de006821b01d6001c01f89e713be01dc26c809b0166056c4f740b385c60d24056863701231acc07a872d071501de01f89e313ce003419b91a10152086c075800700e20ff44f24071805202e202bd5650c86452a01fc00d007e438429e852103be01c402b88192342230c0a280b30c2617bc30b831100ee118c13c80b705e603340488443086a20cc26c84a10d525932066d5db033e03348ec807b004639340518c40819b05ec05181f0816f00fc870807708c6077c2908057028a20648d080b30c2e576c0388485087a156405b91d900fe149205bc03f0a424384038805710324684059814500ee118c242843d0ab2077c30b95db00f6149203bc03f0a42015c0a28819234202cc30b922723b225940694057807e01c4870853d0a42077c184830d061e48c419f833729ce057c3b28077016e0a44066813f117a56940858713086a0bb40ea802328de015c05195791882138c8fe816080ef00fc31e833703be0bd401f85210a7a4384187833f0612057c19b91eb01c2469403b84850912539c186923101a604b40ef8765020a047408380f4825b10bc48f8158823b00fc184830d24620cdc8f5853d02be03848d28077090a1224a7380d306260412083c4e306ce087412589f6820b14f4a7386fb098101de19b803f23d60c2429e815f01c24694a73833f24620c3403890e10a4211cc11f86cb2766047201fc00d007e086c0788723066e468400381df00e201dc0988105044618b4058810723b202fc9c3815d1e4e358c09681d2820f01c40ef807d020e05763778f1b03663592083c1df01463c9a082c131007e086c0798723066e468428e81df03ca041c05e889f18ee0412098c03f043603cc3918337234214740ae810728d602f444f922f01420c542654077807e1c8c0ee403f807e01dc00381df05ea112c793403f8c1e01dc01f813100190796aed922316c504c605481df037e072409880b50bd904c60e481bf117a0bb43c495831e1500fe03b800703be003403881310676237c0f282e3007d04c6006807103be04c4aed460fa2be01dc00381df0d960bd416e89248bdf147418a830f0c260512213c5ef0c1d01de00681df02ba01dcaed8071026324f4098436786ce109a098c51d0eca001c17a86cb05ba47f47d681bf1b8501de0ae800d020e184403b83130a3a51ac09f8071000e077c17a81308c230574006851d2462051425fd5b128e9112e0ef82dc820f147429e8106819b147429e80b7052210c445e80e102161bd406643138626186c0ef800d0896217407091a500e220ec292444b890a0bd400382dd204d0c4e006885d01c2468418683090a7a147449c915f00e205740ef8473234a1b2c08e93b3047e001c17a82dd055f47f4811423f889a112c20b82af291a1e74011411d823a136426791fd097d01c611f80710c22537c42e423f8a7a47640af806f03270c24a714131832604d40988d428327368c0978e9882bb003419d88c303be438400386ef0326460c28e81450a7a05741798da3005213640f8c6e903431d8c81241938676230c0ef8223032628cc11f8a0a83270cec46181df21c2001c37782230342026c08082d7032619c20d0c33b1186077c87080070dde460c29e851d028a057405880b5044605ec8ec938703e2068432c82f329ea1b642de8dc483e31bbc506865911b9068619d88c303be438400386ef044618cc0d09183016202d428e81450c260c4c188853d02ba08fc50586590cda0bcca7a878f019e07c2338d531142919b60ef84d905e61ba43b18dc48cb304a401481b309b20b5c04d46338676230c0d081df014618cc11dc23b0c8f092c07a4633a30614f419d851d028a057405a88c303ba53d462094cd2b050576471861102b9189ea2f80228c1318247a045ab8b56379a30cc6192055148e291908e8c4b416c83183d71b75186e2ac800c8c1f183c84445ab8b56422a263c4c7078d048e6b18d4f0246350a30ccda907ae40ca307d09d07ae3792304cd6b07ae3d32300ceef1eb604a46f245f39ace0f6c79f45f187c235ba2f7c5ef07a60f6c6e745efa1020f846ed45ed85ea3812149c29305e917ae6b383df1ad9176628d93528bab17642ea83e107be36f22ecd05b1b760f8c83445d59b6e0f9482e45b19b8e41841f0906e8b5f0f847a145ab87ae0f8484f4585949a05522bec3d71dcd15b63748511000915ae2b583d307b637522b5cde107c2421225fc4bf214237a41eb908c8ac342c41f08dec8a930f7c1f18de48a8b37e485683d7213112fe25f908307b6374a25fc3e1097d0b3e16792c28a87150c2a2812f0246356a2a2c6e31d0912ce2598d6a8a830f5c6e3453f859a1bfa29bc7c505ca21a2299c2590246018a292d03120720f5c6da45239bd60f5c851450b80720032276c6750be511fe0ec835d223a11fa260c095098107b60f680f485a30c2494a4181848e06041a941d785a2075a245c48b00190e6633a839889c71ee44e244d586ba0764a8140e381c6057a1fac3f50d1608c2260c5e70901108605084208967) (ReplayFast.packedGroup 6 0xd649c590e103b20f9c48c91af016a326401c92d104464a2c3c6918503cb47f46368c8883c319ac82a41dd8b6a115c03680a4835707741a981ab1881077661481c90eb106ae0d581c31b1d074e220957d29e9067e9fd94730d4105ee6c281b31f0905c622b845920420dd472f41619b1606a46cf415d9fc206b46d2415b87a63552095cd5f1aea04ac6e3415390d60ac20a7c10101fe2cbc0168b2c82972594068413d80f6464a09dd21b27b2304a052c36907710276052809d22ed044611380f4820b03b412380f482073f3c22340e38d36163c33040c18ad6148a04cc72d020902460718a25012202cc523409181c628940068007022202444f182e727d628dc09d8a6d0e0202643dd93c9064627ec97b911d01ea1974508409981c6289400382e7027629b4380809113c604449f58a3704a6547404d8539066e43cc877955527e24d1c88080f7017e1b4431f84ab0206108c2fe815503c203041388563013252b41c641038122278c08890f302064fc209dc1110122278c1a3912d14c9044604889e302ca001a071ca6501c6001c52380910276278a071c09113c6001c07186c9146d038e006800706620d5c9c58a6d06520df439980f502222992048c09103be291a048c00701222894071835f06c228dc0a58a1081c7038c536811d91b20032071c13d01360244512800d0a7a001c08e8a3706be038a09ec091144a4ecc51b813d14da0474003413da76628dc0488a25001a04f449e8a108123001c1b1800d0e46024423e8a368123003410d80eb14ca1c8c51b893d142207d41a2809082970474536813d801a0d1427880f525ee27ea08ec2c714c9042e1a3815281730b8435e843f02d602b412c80b913bd03b64de810b13ee0b9c07680630136003408e816513ae4ecc4fa86d913fe577c503872d127a03d41a289f0823b042c4fb834905ce04f408e8a06827b03b409e89d727d627d408589f705ce003439680f50cba27c4031809b067e27fc006851b0e024e641029475029604ec4f9414ba782069c19f835d04a615fc27092750b0904f608589f701da003409e8a070e5a03d419f893d118627c41a289f4827b042c4fb834905ce047689689fe81db27fc08589f701da281caf08063013626f497288730f8a21b43a586bb05ce0d243da836b13ea05949d989d681db042c4fb89bd00c6026c076800d09b20b9c006851b26a64e5c19f939f275627fc4fd80112a124182076c9ff273e4d742cc800d137a146c031809b0a7627cc3668fd701da1aa408e842f13f60e1426c8011083656c474f411d8bb20032085c06301360474503810b025b0ccc9c4800c823b018c04d89ff023a275c09689f506aa14e428a813d10ce43bc39386d110da1d2c0a589f313fe00344de86cf09b20b320a5c0b30d4a118a09ed15d21d627ca096c5390259047600693b32d1627d438b89bc821727fc1ab89f50db20d6c4eb8539068204744f9810b0d010476006811d09ba02ca08ec35b13ae14e41ab89f501ea0474503812d9de226f208ec35b13ae0d644f8910310f61d2c1ab89f5001a0a5c35987b51379018e08e89f713fe124c031800d0e6211d4503406380c627cc1bc89f5072e26f208ec11d13e604b44fa934910fe1e0c09889d7285226f2098c723001904b64de953113fd04764de811d140e0c84006812d0dfa27d419f88c3187a275a096c7af10f64d2208ec6bd00c627dc16d817080c726f4170810b001a018c5038b9302d6275a031c10b001a0ca496980628217003435986bd052e281a083c00d09121ccc083886505860474085814f235e2034059812d010a14ec06c898c825b28e40628a0a823b09fc006410b820e003424480070296122c8d792d1101a02cc025838301aa47f43658965244e38ac94b81291a71041e083800d0912147419892d1016612fa083c00d09124bdc39980b31365041628d87188207298c0628a10819b0d5406640d383b227a411640cd8826085205bd0670a824182007c4d9001e254c003400f939a142c04d800f049a08f4980887921f202dc1bf89d4816f2baca918aa8801f142c04d86d70a6214f40078aeb005a03ac05b886721de202c39386b901730d04a5e40b79c5a086c566400f8a7a026c36b800706fe098407b91d902be02fc1b090e1077a2b2455b800f15f902ce00381df016e14d40598359072a136c05c89e7133e27ba05cc00d016620341ac839509b603d405b91af015243fc43c87e7017228dc1cd8a4281730034059880d01ea02dc87f887b0f5e14741d98359000e0b5436c80fd0c82562c15040b3816e14d4059800703be033414a834f0db202e439589e7142a21fc07e8760819b03348758a3a819b43ac05cc0b30172077c06a80b7001a001c96880cd01ea1ccc04b82c305121c8429a872910f61ebc06989dd1486282c35d821681a73bc436c89ef143a03f43f140cd8a6a03347788a6d13de0a6450e40cd946e277414c8a0a8173139c00640b7801a001c96880eb03be27945378539016e29dc1ca829706ae1acc0fa8a38816f3bc48758a388167003400381df016e0fa439990eb012e542405989e514de29dc2868a388167003439980972a1243ac00385350c9e02ca05bc63f001a4b4407880f3235e14741d9897e8167287450a8ef1141501de003807702ca292c21f8a4700ee003419b91a10152086c07580070a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1364049c093025e0f3226cd6a3004513062608c0d07be3012260c3e507c2339a0adc15b1aa512fe25983e50b5d0f761ed83dd1dd9124e2608493097e0f6c6f944c1a16e428c1ee8dea897f0f6424944ab81ae21ac2c743d787ae1862254c5f307a60f846b4447f85ea0b74312447d83d608fc4984427839206f46be43d787ae0f4c1f08da687af36941ed9028802f005c097c043069904960928e81025e3aa2092c12502523a221d4c6770751084e1eb847f0426109c8e88207809e11f20b1c20702c603b223fc3d7042611fc6ed8de507b237b223fc47f07ca0f6c852447fa1620f7484e43d7842612a423f83d70956001c21cc439085b085412f842c895712fc10a825f025e12ac216ce97087a10b4251830e897f3d441ee8f6489573a8c1ee8ea088ff084c23f8fc10ede09fa254c61b1bf1128e02980e52229084e25482130946186c6fc83e30c36432a251c213095215242b04213895216fc8c08f6d1f6e084c25584a322260a24118917b0c020f842f88d5b27fa37d2255c2130d2a179a251cd3707c239c21fac5e7040a007418781510836159c2f242138952128c2df8fb72302179c0a8868b01220fd400882131429128e2519670895312ac25f91810952402c0d99044895312e425590910b7e3edc7378f6d1dc60a247a284a90eb512fe2558dcf1bda12e62ca83ad232d12ae2558dcf1fa617448c085e2895712ac25c84bf07ca133c26084750c01130674b8542897f0f9400384751fa6582225cd18f078e15941d64475842a097c216830f098611d2255c3e52112186c84c43d787ae42446e783dd21010f5e1eb83e307aa376a254cee31e8a04a46e744a3840a0daa249d0a907ca3782244c2f515020bca242c30120ed11fe30d854487af42941eb8dec81a74604069447d80a609fa23cc61b08e711cc854908507c6378223ac3c7231e15c400f84a088e711cc1ea83dd1ba90c3e2848019861e0062239cdf307ae4252235cee507a63bd205cca53017228821a3c9d9141a287450a834711cd113e49480152229112e144815f00f624d41b092671f8d111e3358677205d10be816866f2125100636b93170f0e24cc6c543fd87fa02421f3cfe9035a36b21dec36507731e14aa9417b82f606fc0d48d98872f100407a4395860244d21c4c09101ea11ac524409d9ffe06cc6ea400d813a003204cc09900190e168b9800c87074a94006400f801e00321c0c8df0019059e0b3800c810b0214006437989ba00321a6c34d001905e60bc800c867b0cf4006436ba6a600321b4c4fb00190d9e25c800c8437086c006434592a6003219dc8db00190cce254800c8447088c0064321927a003218cc8d300190c4e45e800c860f230c00642ef901a0032176c47300190b8e420800c85c35a2c0064297852e003216dd69900190b26a1f800c858f4dd400642b1a5ee0032150d1a100190a668d7800c85134764006427f90ba003213cd231001909de91b800c84d345dc00642638a760032130c54f0019097e2a6800c84b31364006423f8e5a003211ec7330019089e398800c8433156c00642178aaa003210ac5530019081628e800c804f0a2c3258047261e094c01341f58a5613b43fb90b683e300342e38519111e113c02a41e59086212c1184033a0aa40e470b9043006636d2052c4570b6602920ced0470cd60c1a0a5cda71b1e051603685b90329037e00685190b7611e200cc00d09fa05140a38065071200342ac83150e023234032840b0812305c094813518e2337c00c8a5b2d6248bc9488d28807326f412289c48007003428e833b028a00340f280df06760764001835d232a162a001c00d00720bd4111814b01be48ac0019287033a172c058d0e10162001a0f2c00d00720bd4111814b01be48ac19d94e300060c643808315079607c415d80bb250e001c9d781e481bf259406f414b801a0cec28e814512ca00340a5858a83e3076418e8009233d052e00680030676005c00f849d01c207c426c814a83e3003429d85cb0b9a135a0a5d28700ca11fa058c2050135023e98c800c80070034001803905de06740588559011e1b2c8fe90788163003419d851d028a0034001803905de067404782230162136404d86cb023647f41a88ed88163000c01c82ef033a07c419d80b121c207642ef85b081630034001803905de06740f8833b03b2088c28e90e1028e177c05885d52226052c11841f1801a0cec28e89610289037e006833b2631023e00180df03ea003412f84d903e2023a0fac00d00720bbc0ce8981000e088c0fa40df801a000c01c82ef033a2604003822301be07d604d81db823603be374820481bf0034077800300720bbc0ce8981000e4bdc19d853b09b20b241c280df0bce15640ed89af04d20e0426b40ef93020e1400680ef0676088c28e81f50b7e17141f981472abe08c2102c6d708523b6a0fac00d01de13641e781f1803e098a077c00d000600e4177819d13024bdc1c281f501de07c20fac00d070a0bbc0ce92f70b7e07c624685d483b7003428e81f10ab205140ed85d483e300349d793228007003419d851d00060512088c111012102d611782190459000e0068003016a460a001c03905ea003419d851d028e02c40ec835d045a000c15b831908fd00e6006833b03b24b441ac880d193243849c583e7007256848a882770c4500e6006880d0676) (ReplayFast.packedGroup 6 0x1fc0bf85670b46071409080f508e208f417984cd01c507162e280190cad05fe1d682be82df048407a41519f8e137a090c579262e24cc33b843a820f1cdc37040db84ca05bc1a981cd1175034606880d9acc20d4c0e181c51b5503460688d7b06a607347d340d181a236f40e08da281a306fcabf40cfa086078482540cd8cea19bc86940c784c20bfa05bc5e70799029e860861b21b102862b495508017002c00c820501420dac00784de8143002c00c82ed0142022c198837d06ae046c374851101361be478240a181420d24173800b00320bb4102836b01364d24056887f0d661e0c9cf942909c22d1a050c00b00320bb41028b3306d6026c2758bce8017031c005823d0142029c05b8a6f06fe54c42758bad177204c459940b78d7a0ca429940a7819e2b92050c9cb018e002c04d80a702ca279417393b314de048451c400b847e029c05b80a115fa2fc4a8e800a814302dc053823f019a026c05080cf86fe2bda066c0cb016e15b41af94e7014e0c940668715186e001c2318ace819b026c05bc0b7018f08fc53b40b7814e0d2411f832514de44b497280c705860b9c2a88867016e4ecc25840c7864a0d2489692e505ce15448d393b3153102de5608ba511ce2e7a053c23d14910286173951d02fe0c945a34083840a10b4103808f0b42050c28282788097123400cc03f0031011619e80451112528c1444019819a0bbc0418215020e0334063804b003246ec050857f0005006608380c70096020c24584df016e085412f861b0032036c06c81510cbe029c9ae869101a1029e0668107018e012c00c821504be197c09f8151076617f417980cd01b2041c00c808302a208541d980c72422012c12f865f0916137ca9a813f0bfa036c05b85810622029c03b84e9019e1202068c0770901031e041848b09be03340a882150766097c00c810701b60a848af8309066e56c436580d1018e0c3c32f849b00a2075c343823283af08cc34585a503fd031e041810705420cdcad880d1061203340a88490816f085412f801902a2122c8c682db0ade0a6c210844e8107085400c80cd0916007c0098083230201ec62e84df222a0b6c26183c5128a031a041c10701b2033405b801d02a2020c2818f8108364e842b780c784be186c24583f50d31020e009801f003a085412f801902a2122c187865f09be4454265849b28da020ca23819b03fe075a05bc013042a097c30d8019020e036c06c80cd02a2122c06383b30cbe0cdc2fe82f3014602da063c01d02b2097c06681510916093c1ae80c6849f106c2b785770a0644bc37391da8267127426f4107842a097c00c810701b20544003846f0286086c00e80250142142412782f50265093e2628118841745fc11993bd061a02f40a04107ab920054066815104be0854083820b248e13141ae8491061d082e06c8151000e04cc0fdc21b05e9041e24584de81b70544245833a81b3122c04a40cd82a2001c232809101b603640838165141a033452440d993b205444f2800701b2277c9768879110243e43e282e7139e275c1588a8281b3279429a8007047a02cc14c8331012e0df44ed82c306ae277412784610136098c4f380d91de227ba06dc15101220814003848b01b627644f281fb13be08f405982990662104404b837d13b6012c16183570c9e277412784610136098c257830f0676279c4a280111e8d07ee06d89e513b2054400392ed11021f145e840db82a20244083850d08be001c06d81fb02a20244102848b08ca08fc1058319002228541b88a6e81b7054404881070a1a001c9f890f301da1eec06d445f8a2a0ac49f890f30f76054400388eb08bd1456158810702a2001c0fdc1fb068f03141a3450d88ca28341b88a4889fb3fcc80c81b31b7113ee9d293db0dc913c617b879b12da577c4f344e78a2e144c53f44e186fe279a26cc58709b1137611e869e88bb1d4c044845c895308f41b342b789521822136c6e90b861b9435782b683f70d545248a7702ca0b9c8968a6e82431b64aef408b840a08f41b5400b968e30dc0058bb702622f22042c08b09ba2794003811109ce022c26e89e5000e0484088816504b20e2414c80b3052e0b1c0428fdb147207ec13644dd8116001c090811104b2026c537833f060e54c451c408b81160242090c0070122022c26e8121168a044427084e784b21932090c4dd09c20244045811114ee279428b84e707120484276c2590135139e68f897d10e5137623281df09b9138627081df08ca1374270c091011604440038a7713ca145c12c809b0242059452441218166048451344dd8e6e0bb226dc3971395136662d8d7e897f4c5c49984bf1afe0f646c144bf87b6161a259c59f1b52071c81d43cd896612fc2f5412f879a04ba242cdd507ca4252237c5a1017a09fa235cef507be3be21eec0cb12f104be0978d54879b0f7477483e51dcd056e0ad8ee10afa355a0adc15b07b60f8476f435b88d63baa148c35b0235085e08d84290ec60fa477f415980f20342097cd5907b2355a027c12f042e137c1318115021a056410280650676013c13f41599d2e1d9c029856305220f32027c04f086a4a9c2b48158879b4ccc9414217825e3c3c26f84cf09260f3410b9233007e491a20ac6cb23fa1054237421d843a03b21e6c12f090a013c83b8435254e15a47d280650996110c065811a825f)) (q (ReplayFast.packedGroup 6 0x60c80b85830b2e519c01b83eb035640943e481710b6e478c9dc40739b46018480d80d129ea40742b9817103221092037c0a3013e000401d823b1b46406480d806f204248a498d91e929e901be0308043883a0292000c03f012a101402181f9000201ac04a806f24a201cc11f80cf013655cc3d086630076107400780e90212398c71184b71cce39ac93580b082134384aed40e98dae0ba427840738cc6107434f855f02f210147d98072819f198c20e84dd047a3ecc0bf855f080a01ce8ba80e9019101be0fc924900a9010e0fc830100e608640378095080a31a41b4826927f6010c945828a80e701acab984a100de000407a807324d6042410695730f421ba41c88961082101ce07a806b2ae61284000806f019e04241f4812d00e62412096c1f905b20004928803b0b9e18749e7813d01920674247410983f20b64130957306020d3421b8c1a819f000406b40b19cd2398473284871cc501be20785e680ab176c2ee805480d7096404a4049857a48b438f8152803708c41ae8452800301ac000801b11c60a6200dc0950002012400d810506b2076490d832f2a06537c3bc401b812a000400d8049847a182a00dc001003650bc9588410803700041ac812d0002069c04a8259003604ec8ab401baae60b243d0850b06b207e4180844d01360b1c02194df251650bc60982d105de10441bb84ab01d612b40a781770191000604a803b03f2069c12c841d0036113402188e329be0424945823104de0004935858e80030bcc0518027203a405c80c8e5f2036064422c8000804f026c1a887428037025401d81a704b2083c0ac8193004e238c037800d0092571c1b0801b08820bcc14a80b1061a0a0c11780cf0d0a182a067c41d020a0d4c0f095530f921e2c06781af1fda21ac3788fee819f051481a40b1807607e40d3809502b2009c03795c708820bcc14a848f11c61034283800d0326012400d92b1041e107414986970b321ab43638fdd0b4e02243888105038a0d4c06795530f921f343c587fb060602340d7819500da40d2046cfe308ae3faa013c1a702b2064c16880b105e60d7412981d3011a1b542cc86c70e22009a0e9c1f9012a069c12c815901620bcc118819304de49ac0aa40b182b208c4168809503f2069c12c8441279e4fecae384d50ef209bc05186e906c202c20c9c2f503a50566039815903fa0bd42c48193040e0c341198baf05461884317862b020a0aba103c07329c507f69d4928a82b34a2c00a803f02b105160a28fe683c307841e841a783f249240d341f9813e02520d3c1a7030607e411886350b820d7412841f98602238c226840d09fe103c10c868f0bcd069e180859118d2113447194df00e608c40d391130431069e2ee80de830707fc06f407587d201363b190528093003487b403b809201d401d81a7009a060a0e2c1c501e907860d78fe0838b111c21741a78b7e0fbc9578276807701241fc804907da012401d8075009a0c0413482770832045cb1583c307f60714a86407580920fec03a40e999160ef41e881af03823f8203ac049034e01d407480bb009a034406c82f501120964425809b262e0736076824502e7292c52986bb0dae05ca0d3c0e9009a01240c1c09f07f6060a03ac1a700ea537a0d3c04901d200ec026809f03070964425816e8077027c26e823d0b8a182c01d413d848e03b202ac30100a903a61fc804880ab01542a586150bc1038e1db83aa809b0134024813d01d2038a090c7370c9503a6419823728f50136024813d01c604842b283bf078601349fd826908323ebc2e685c90b8a027c18080e904ce4db2074d3fb04d21064281949f01d20bd4179818304020aa48ff802e81d31e4c04d80f507d21b5c236404d9f5e027c13b960d17f2013420c818d031600bc13988c501d20616154829105e50486024809f024204f4071800900aa167413b81fd04b2210c0c2884b034e07e46098696834f167413b809f03fa069a0c2c049013e04f4071812100aa167413b81fd030a069e9b68285011d061604f859d0242061417a817f0cb60c12090c301024104f604f83010b7e0fbc2cb80550243105c2a593fb0819038e02483fb04b2212ca7a4049a302038c09095ff29ea012409095ff01c604f400982bf03ae07340d341d7803213720e6d5c92d460b820d3c2bf23020b243a8941322f603d401482d307d237ba09ed0e1027905fe11e8178827b04840248187050a1042024c0e3024201248c095ff29e9012626f82630242002417982f50092134c1ca93a9034d012609080e300920bd4142828705e657fc8c08e0f091205fc1af80d5282645ec16680291b9a365c6f88d471b5608442538a148243038c8c08e0f2d46048404a88f705e612240bf835f01aa164c8bd82cd0052313c6c14121ad460b8402480e309be4604180809503ae15e42608fc7027a164c98b8933039a45ec1668120839b0d640e6861f022e12a20ebd1810c360fc20e6d1810c3e08c411691510635071613382f482ff0d7424440e38b7e17942cb80e302a300642f340e3a32e16fc7db8f6d0fba59c48c0868d0dee39dc9258e0f0bce159c2c889b7001611f422d91fd06f21bdc0d582f3091254440aa942b0cc245ecaed80291b5d012694280e30866460402488b306020542090c0291b05038e0718475064d038e8c0804929ea17147e482bf209e) (q (ReplayFast.packedGroup 6 0x84019804105e60bd41298001001a002401583a324fe3ebc140816f0f1a0aac7e282a70fb20e3c000800d001209c437081370e6d00ce01580210746096400680010076002c019804f2a1a038c26c857905ea0d1419b84590d8e0a4c2c980f101aa12840ff869f018e1a6a027c033004209640068001009e002434f87410d360344130811705e60aac00782ff0332128407295db0161013e01083a304b200340ff888f03e2211c034801f09421a841308442806700ac01083a3106600cc02780bb03e1013e314800d0d3500ce314800d0d360ac412c809b001a00040ff80d5282603a48bd40098012036a015c0cb0002003401d8021074a0c0410c802b00823064179835f05c6057c7d283948057032c01083a30002003401d83a5005618a441980d101b60bcc17f835f1f4a057a015c00d00020c0434d81ff005653d4179831325020b8a015c3750b8e526c1444021801a000401d8fd3009e04bc010803305c200ac02a83970992272a02ac4b3006100ae006804f007600040108fd301a200ac01984df04c60bac15684d702664694208403389260bf439b4021801a013c7e9800100760c0406880db004200ac2e381170d4208f417982f51f8a0a9c15290e104360cdc0a3928f06f64b22015c4bf0d1900860eb869b05ea4ea4999400d801a00cc26f8379001a00cc00c80010076008488985bb24fa0302010c00d006600ac93e85bd0b82474400a876f2c66137c131845d001600640108001007622cc0d5868d05e60bd414995f72c0619141178fa50226500c17f86f708b2058a015c00d0066137c131800b00320084000803b07ae015414e811704262fe401582f3055a1f2c26b405587ae1a3402a83db07c206cc7fd405580aa35fc0d48d9280ab115c01ec3d31ba100ae11c813d084e06f401883d31afd006e22b8d86801b179c04f852d005601041798021000200f496380f5001a0ab414e92af0cd1003604f800100761074346800d003608ec2fc808c8037006c1a983e70cce01ba01ec5e704b21d8a015c5e704b2027c2968021000200ac19686e9258e00f414e92af0ec619a407a403d8ec600f43c38160807b0d4c7f781ad1b6500ae06190e10bce096404d8021052e077c20880eb01ea03b40c081d0804300f401580550bce08d4296803d27f6008414c800d0475015601e800106020064019821309be1a3c1b5403d8bf2165c01e85e70bc247a407a809f04b216f43b1851e807b00640198fd3089a51cc0fb94528067006420180548057165c0008213013e09642018055253e1d8c01a402181ea00ac000803b083a198c010803d006640dc109904500c2027c2cb91e9207a0294826403d800200ec20e807329ea179c04f804112f6142c043805d036e3f8c0528fea80674fec2ce8faf00663c4c0c440338b3a000401d8631007a4b142f38ebd253e0964019879300e900ce2ce8faf27f60bcc17a873704020164019403d8c3a169c000803b083a033c02f90352d8a3f4c5d0903b0402029402d9047282608ac06b40218cc600ac000803b0ba206eca7a80cf1fd200844198ba107920414100402b800200ec20e8da71b1e36b4036859d007a5b147e98833080618c430e8dab0d8e00ac06f85c30de236ca082c64b06e6048206fcdab1b5236bc16f8496807b00ec0008da7019e00f400c805507ad033e011809f03cd00f66c7806d083a179c01e809f1b5e02946d4408d8cc61194011803d0bce0d4c037815d2aa61f248f183e7255e169c0468da703ba363a046c1ad1fc602349dc403da58a47a46d68fe90b2e06b401e40b1824a048a02cc2a9115d006e33a817a801b027c000804105ea0bcc1ae88b304a6446c01d8023001a1134a39868d041e0a5420e810506a60574aa987c90f16052c07a81ad1fd2199c06f8fea801b010417a82f306ba0004129809f0076008c1808591258a006c94f800d058203e402c826680df080c1a94059800200ec04f804105e60bd4129835d0046164494f82c11f4a22cc88d830128e610dc28482610bd10106020806f013e000401d8059027602c40cc8197025a4f8411a92af07461d2409e80cf01e904ee04f80010076107403985c7032e04b40398375258a08d42018749027604f60df81c900620e647d0413b86a634c40e1901b2032405c1dc847a825b008c38580d0819f08d4957874906a6070caae901a81630d74a7a81ab034a08bc2cb85bd06350166000809f00b225ec06b80410076107411d805d019e06dc046405d89fa0184058405981ae01bc01d809f083a01749f093cb00b204b42c4823b01634064058901a825b094c19b961a80bb035c02080010076027c20e823b0596018407a81ef039e017405290468083000401d809f0082033c09680d7013e000401d806f00821624067812d00e60dd40dc825306ba088419b831c825b03d4096813b12f601746d4823508a104ee22b866f1b4d04b66d781bd039606c46c38def046a366a067c2e905ca2b92020c0010076027c20e8dbb008237046d1866f01e901066dc8dbb1b4601cc1ba8d3308b2019c1da8dbd258a100c11a8dbf1b6e35ec33a80410ab901cea7a9133035501be051806f00e603d41258a331492292c4e280f504b2026c2978101048501ce04f8001007610746d190192036018403980b1814a4082039c09f203600ec80c80011b46107412c80730806) (ReplayFast.packedGroup 6 0x277c4ec85350c9e4bb4328888105f614da018c0510062294c0298a0d14960ba497684eb0d7621ec04d874b04b214fa029c24d00722af42338aa880630594126803080a345ec029816500a1014e17b95ed13ce0e844ef404780a6015406a800b0032011c71a8f330d1245ec79582cd01d213b202ac23f1e65014e08495db0562002caf680d50032001c1a38e3907fa096404d94f32bd901460628a0c808f3ca471a845b1e5901164f389ef06fe277a021c077056d00f600c819f028204e4a40859d0d4100de03b80028067096401e402f8826260a010c35d079e45f40ea831712a1002604a8009042a00cc2b28021085a0e740a140218012008410a825f00ca003c0178473089600dc03d92112b92017a017c151001100860048019001e00842f380428043002401080330aca15c400785d1008a11cc09585c924fe00bc70040338012085400c80650bce00cc239848d078e463416d801f002610c488a404587c604a418c404388ee37ca01bc01901ea0b4c7b4875b1ce900ce004825f00ca10b40108033000d008600783f704a9002600485d10926008401b8deb07be37542e8849309be1334700918d221e00ba01bc3e307ca423c70790c50de2501c86140218012174424980650b9200dc1f183e5211e43140108c92806f174424985c900ca37ac70083df1baa0084017c6f11bfd00862b28571275e1b1c26f83a703d60e142198fc6801300246f58df3005e16fc0108036805f00246f9802f1bd601146f08fb7001237cc2f380470d0637f46f580431a79011e0048df3005e37ac4188dd50426107c0484045876200de418856a805f00240228df2804315c4000400980ca00dc85b8047075e12e48518051001215c401040098972206c0178263021e002426b40518b2a48fa023c0c10b7e00a40038045800215a42f24037806e011406083e123020274818404587b6011481c81b30b52400a022c831060216fc26382188087116c005403787c212142498fd31fb246040d6900c801f011477c800f1dea00dc04f8042808b003c77a8037013e31c412f80451dd60f540198ee4808b003c77a8037013e01548c089ab1d92011c0d78ec0806f003c77a8045006e3be400c8c7104be085420580071d62357c1fb81351dba014c760828500a256c432f841b27423e047eb8efd07063c0478186650589014e0078ef5008a102c6af8037038e3be2022c00f00963bd2021c00f02a23bd201bc00f1dea0064204848c801f00dc772800f008616540228eeb07b647546af40458086003c01b84b91dc9010e00780371dca3be41f283d91abe3bac92a82b51e061bc4782400f806e003c772403780a63b3c01b840f1abe0e6477e8059006e014c2078d5f1d9e096402181b3008a3baa029c037072611941f0835b0fba357a021c0610086014c01b840f012a014a01bc05d00b600da02ecef91c060ea4767405b9df219dc767403788ca11ac77c8393006e016c176955e80b738bc13583fb1dd500de232846b1df2357c0298037083a475c3c2836480b34b1478040539abe0f841c984650122107c77e8259010a002c0298ef90046212c0dd8ec880a70fe43418eeb08ae3c02007c259080a3ac4029800f139a272c04d850f01e9014e2018ef907da3bac2d683ff1dea357c1fb813500a63b7402c841d06020e8c02d82191c5e032c02e862700bf47d488a405da66a071c7608285031d016641a81c71d8101566af83f307c63b9402a8475000e0fdc758405587e610b41f18ee4808b212c764404180660cea01ec263040a01140328041007a0bb4041804f8bce11ca01ec1df00ca098c1028041008a186c39b82fd064202dc0119113009e056c01e81ed07ad00f61f481290b5600f46ee404fa2be4f0410282b28083133c225403b8852026a019c43d054209fc19b85fe806303b44e289bf22f6127a017c00b02ea026a015c6d7085600b409392a0803706f40e48031003635fa013d3a9066e1c0c18081550846099c2ba84370d510036006802700020964425802301a20bd417982ad05561c0c180802b0dc2098401782ff0946086a017c2570e0613e434d86b124b60a0c1bd402b80460bd417982ad0556095c38184450d36496c19b837a804f4c5c00680d105ea022406c88d501da091412c81730135003600080a1001a00ac01780af10662e840138df704760c9c1f486310e6e4152013c25900020cd43818571006604b488e807d00f2028c3748027034100ce61882f2805f12d4011402b801a000405080d105ea0bcc156802b0066041c0cb87030aee15c4361838b071a040c19c825d1096108c1d2802e806700ac00080a101a21c0c2bb85710346007408381e306721e32015c0010142041c36183c8801b000405085710ad253d417a825902421b0c1e4800d00460f3c009818b02dd0036419816e801358cc27c4001800200ec00680090046027c23c40098012027c21c4009805600841d18259001a0004004809b09ba08f40bf926b06ce20cc447840080130004006800900420964015850b074600cc020804f00aa1ba404d90e11066034402c833105e209d41ac816d0336118a02cc0d7042d01561ab90eb06024694198829901ca0df421a82610a11013e208802a8083032c17082c91f4a0dd417f8326806700040068021074605bca7a88331f5e51ea015c02b004200cc0fd80408057)))) (q (q (ReplayFast.packedGroup 6 0x3e015800f0059005604790fb0541004e0b293ea801f03ac18f808e800b292c2778a528003003c0008331000a0d5c130837c801f098c04d40058002098c065800e8003002c00b82630136000400e826300021ba404d86d700260012000c001002e098c04d80132a3a00040098015002e03d4a1a89c511021f144554013802e098c04d80f5003205344e5850f1399000600b801529aa006c00b83550002098c04d945502ae006407b800700260934271801f032e118c2c48e5e803f098c024401b8196035400d82292b9247d410f8225113a13dc88a401b8036098c065836f017e005c000809b057a007c00c829f286a21fc3c194ef1385007e13180bf002e0d5404d852927e10076a79801704c6032c07a801913964774320401b84c6000437480cb06de035400d922d090616f41ae94eb0dba5724a8c818d2a19006e00082630dd2032c06a800b0dba57240cc819725164f8461a80d08033059421f401784c6026c065843f13760d2417380ad0d66005c130939e802f4d2453888788003098c26f800b002e098412f8019003618e448f80008037098c04d90e1010a472c61586e509e50066130950905e9005e1308017013e13dc27f844908061a8427b84ff013e112420181f501e9005e12f800b05ea021403b96190e6e3d8a00ac2630ec5004e07a80cb01aa035c32a917b03da39a2007c6d7001b003401d850a801b1ba408d800d1d9a3bcc00580f50cee19bc33a8ef71dfe218c01a400d8236186c007400b80620bbc0188019040a00fc0068013012a002c00b81d90006511c2ef84df0036034c267801506220c5402a83c50d2e17942ea401b8062003400980950016005c0ec85df006e006415b401584c6034c2618751062a0052005c3370016003400983fd012a001c00c82f50b1200a46dd4017801a0814b2a8013012a003401f80310032137c1a582a12422005c8c082bf232e383c267876b2282016c17985d4802f004c006834b00160ff404a80070032010c23f4015a3261422009c01304b2005a009c0310026006c00a8259109645f493781a480370054009803100fe0f0c04083c103ca005c1ae826d0a8d0056009800d040a00c4179835d002a02041e083b30169005617982f5066e00c4009800d007e09641ae80250041004e006803104b2006c00f8013002e007417a833729c6009c19b8019015608141338015084601140118240804f007417a8337003600c412c801f002e081400994e3007e48442bf801901564ef4211824108d2008e2ee8022804b08141b78557023248ac155822d004a05240ec80bc803b00c400d80190156096400b801f0026003401f8047007a01740018589003a0cfc1858557007204640c386532c92014431d859b00a50076018801f002e00fc01e805d0006026c0068205004e0aec12d80990039017601f83370e7a48ac22a828d21a9011e018801b003202ac12c80170dba49c42418241008e0cdc88e9482808f006c0188259003202ac938939f09061b9436e8017003e004c0068007000616240c484fb0d3a011c916822109ea087408f813f0b190146b24821c808f00fc102803106de0464915926d05a21eaa01ec2b90a8d009e08c922b0f55007e018835d002d00760068007007e009c00740138062096400b8197001a00f400d801901560814009854704da0bd41d983371169004e006801b002601140188259002e065c00f801d007e00641b787a104de0b442ee839f1c9a17a2022c01901cd00f6018825901360034003803f007200f417980a301dd00f61028197076608ba01cc36f0aae03e4915820a803708fc12c800d007e08140188019002e00e400d8557246600f40018498807b08141d9833704360a3c2fe922b2cb25054268826e8073003401882050766002c00c82f500ee0cdc10d80f301e21a5c0a385f518fe320491184591865006e018801706ba003410283b30036162419b8e5329d60f2c2fe401b81360034003803f006200e401b807701da02e4122801a8073026c755802781fe011200bc09b001a001c01f82f30146076a006c00d006203741a28019000215a42b88027002e09642f280d105e60bd42bd8a5b0435005e035800d806203741a2803f0032026c01e80010ad215c4013800d0d120794921800b0032005c1a980470386006e076804500360db44e2401b81da308c0b940178016006400d81cc801b006401880dd007e00042b48027002e003426f4027a6da4ea40c54017807e55cc3d09539013600c406e800b003200042b491750192005cb038039037a07040d480ff01da3b547628eed1c4e09140f482f305ea0ab44258459087e009c8524017807e54e4005801900a2005c9458060807b00fc005801900be017426f803d2a720144306406186a6322c64784591fc606bc81a403d807a00fc00c800c807b00c406e801926da0cdc01e405d80620374102801900ba086202fc019040a00c406e84df0432100c1fc800b0032017463492c52086415422b903880bb03b4122843e80b700c4161922d0145016623182f480ab00c4161934d0145014e003801901220ba40f9405187f60252023cda91b4e115c6d74031807e00c411e80970032011c208850b01160cc404d80eb06fa0d5c0c2814f001d011e018823d012e25bc41e40318016011c018823f068a4e6462580772b6100c602880312bda) (q (ReplayFast.packedGroup 5 0x21e443d86b30fce203cb2085f91492007c6224013800600140038a4b09d654c44ef81311465003e0018005000e003c5254003803a000c01283490045000e005800501ea02443838019000603b49ce8a6e8007002c3838019002628ec3808005000e0b9c07a838113ce059432e800314290076005864680074474001401380421c1c00c801d0136001400940218016007404d8005000e0b9c07a8091004a0c9468f88730f8a12940b295290041004e00380130041009600c8a7e804300844f3401d800a007400340238016001400382e701ea101c048401f89ca12f200ec10106860b9cac38c270a620b5c17c81b500390066005801f000a001c07a8363002e00644f780230c6e026a011c00b273203ac8af80a9000a001c04880f504b201c200cc00b000a001c0b280f5049619242eb87bb21e650a404d81651e56096400c401f803e03b4111838100421d8c374800b000a02141f480d7014d007e0058005000e0b9c07a824906464434010809a800b0004005800506c60c0407a801f21c203b4124802109be027c10c8737023a0c841af83e901ae1ba40264021801600ca00fc00b0042007c07a82d3000a008c26d89cb0412438437940238016008429c801f01ea0b4c0028363002e0b9c00981650cba438407682490646251c08595810a0244dc51c8a1301ee02fc368863f02d2250c02c40218016007c07a82d3000a27941cb824b00ad007e12c809b000a4384031800b064605f407a4005801603d4002801f0042026c4e28a4b09d6277c1ee80f70a1e2922010c2590002002c01080650c36002426780410126013a010c00b0002001400f89c5060208649d9873713be002c07a8005003e0b4c5258a490c8643fc1cb887b10fa1d2c42886cf0cf228842fc83870d660ba437f401f8002008404f801f0a16026c199936b05860bac8fe816b03be276c4f3890713dd008626f801f8016000407a825900ca0b4c1ab8301003e089c30d841105320cc440c8019012a456c1758a5b23fa105432f8965209242d415f88c10199007e12c8009021a04544824005800a077c0058a33004203d4524882f10f61d2c0058a33003e03d2010c259138a026ca988a4a803f028c169827c800b4384000800b01ea03b400289df13ca27740b3800d105e190c4f7825910fa181c1cb82d315dd0016005800101ea00140b389c51466292ca98801f0136096416940058002002c1808005013e096410c800d0e6d001607680050a16002c1aa80f505a6007c5218a390656181c32183970a4d007e16a9306800b271451980fd000900363b1800c803b0d3c167401b83d617da00cc00b0bcd005e1aa834913bd) (ReplayFast.packedGroup 3 0x12541dd85d301f5004e0058005012203d40018a49002e21e43f3801314a64d84622401780160004007809b000603d48a7882f0682005c9d88a328027002c000800300222884524853501ea190c007809b000a024430285172b360ca443395d31ef243bc50689df105e26840898a328023002c0018a49000a024407a8a4b0a2600445298605066e0a84054839b0fca1fac877886f1c26453a008c00b000a000c5258a4901ea190c1c4800f01360ce412c800b000a024407a804b05a6004400d908710ee422a007c00b0006003c5298005000e1b5c04880f522be0cfc054801314420b744868a33060e277c07f930102d6))) (q (ReplayFast.packedGroup 2 0xc004804b06650026004861b001603d416980050222000c05986cb23fa179c85a4009800600140048411066202cc0708014800700140018091001e144c525400f8016001404880f5000629243218535002e21f43a68bdf005e019c43d874b10f2200c0038011001e288445480130c0617ec525827b0d9e) (q (ReplayFast.packedGroup 1 0x3ac8fe870910da1d2c12c809b09760742006c0030012089c0008005000e29fc0ef89ef09d613b2004c00324ae000412c800303be0032000c001000a) (ReplayFast.packedGroup 0 0x58005012203d400686050006002411384e70002001c0ef84110166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33843 : (runProg 6 (evenMask 217) (s33843,get4 s33843 0) p33843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h76 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7599,(R u1 Z3 1)⟩,⟨Z1140,(R (R Z4807 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1856,Z5988,Z1856,Z1856⟩,⟨Z2744,(R Z6883 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z130 65),Z3886,Z7736,(R u65 Z130 65)⟩,⟨Z1345,(R (R Z4889 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2055 u8 8),(R Z6320 u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2866 u64 64),(R Z7176 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z522,(R Z4105 u76 76),Z522,Z522⟩,⟨(R u29 Z1474 29),(R (R Z5040 u76 76) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4556,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5525 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7493,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7639 u88 88),(R u65 Z26 65)⟩,⟨Z1187,(R (R Z4827 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1937,(R Z6056 u88 88),Z1937,Z1937⟩,⟨Z2772,Z7054,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3999 u8 8) u72 72),Z7773,(R u65 Z227 65)⟩,⟨Z1384,(R Z4935 u76 76),Z1384,Z1384⟩,⟨(R Z2133 u106 106),Z6392,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2892 u88 88),Z7260,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z564,Z4220,Z564,Z564⟩,⟨(R u29 Z1501 29),Z5226,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6692,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u63 Z3229 63),(R Z7419 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4628 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,(R Z5560 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R Z6817 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,Z7512,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7665 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z1208 20),(R (R Z4845 u8 8) u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1967,Z6140,Z1967,Z1967⟩,⟨(R u63 Z2789 63),Z7082,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z315,(R (R (R Z4022 u8 8) u72 72) u106 106),Z7813,Z315⟩,⟨Z1412,(R (R Z4971 u76 76) u103 103),Z1412,Z1412⟩,⟨(R Z2214 u44 44),(R Z6460 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,(R Z7319 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4364,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨Z2435,(R Z6749 u80 80),Z2435,Z2435⟩,⟨Z3319,(R Z7445 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z4738 u8 8) u72 72) u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1800,Z5678,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6835,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,Z7537,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7696 u64 64),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z4866 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1998,Z6240,Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7108 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4062 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1429 60),(R Z5000 u76 76),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6533,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3041,Z7354,Z3041,Z3041⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4487 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5436 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),(R Z6780 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3382,(R Z7466 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4774 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5772 u106 106),Z1831,Z1831⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6855 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3653,(R Z7568 u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3713,Z7608,(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),(R (R Z4813 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z1861 108),Z5996,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2750,(R Z6947 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u20 Z161 20),(R (R (R Z3976 u8 8) u72 72) u76 76),Z7743,(R u20 Z161 20)⟩,⟨Z1349,(R (R Z4896 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2070,(R Z6340 u80 80),Z2070,Z2070⟩,⟨Z2871,(R (R Z7190 u80 80) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z550,Z4194,Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5049 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6624,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7399 u80 80) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4576,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3472,Z7499,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7643 u88 88),(R u65 Z30 65)⟩,⟨Z1193,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1193,Z1193⟩,⟨Z1948,Z6084,Z1948,Z1948⟩,⟨Z2776,Z7064,Z2776,Z2776⟩⟩,⟨⟨Z247,(R (R Z4005 u8 8) u72 72),(R Z7786 u64 64),Z247⟩,⟨Z1392,(R Z4955 u76 76),Z1392,Z1392⟩,⟨(R Z2157 u44 44),Z6408,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),(R (R Z7295 u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z570,Z4247,Z570,Z570⟩,⟨(R u29 Z1507 29),(R Z5239 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),(R Z6712 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7426 u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4655 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1760 u106 106),Z5587,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6821 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,Z7517,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7675 u88 88),(R u65 Z65 65)⟩,⟨Z1216,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1216,Z1216⟩,⟨Z1971,Z6164,Z1971,Z1971⟩,⟨(R u63 Z2801 63),Z7087,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4027 u8 8) u72 72),Z7835,(R Z325 u8 8)⟩,⟨(R u60 Z1417 60),(R Z4977 u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2221 108),(R Z6480 u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z2994 u124 124),(R Z7331 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4386,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5292 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6759,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3331,(R Z7451 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u20 Z1006 20),(R (R (R Z4742 u8 8) u72 72) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1813 u103 103),(R Z5685 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6839,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3632,Z7542,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7706,(R u1 Z102 1)⟩,⟨Z1323,(R (R Z4871 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2032,Z6272,Z2032,Z2032⟩,⟨Z2844,(R Z7114 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R Z455 u77 77),(R Z4072 u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5008 u76 76),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7364,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z787,Z4494,Z787,Z787⟩,⟨(R Z1628 u64 64),(R Z5446 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),(R Z6784 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R (R Z7478 u64 64) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z1108,(R (R Z4778 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1842 u44 44),(R Z5798 u106 106),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6860,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3674,(R Z7573 u88 88),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z7629 u64 64),(R u1 Z18 1)⟩,⟨Z1154,(R (R Z4817 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1867,Z6016,Z1867,Z1867⟩,⟨Z2757,(R Z6971 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z3990 u8 8) u72 72),Z7754,(R (R Z190 u72 72) u84 84)⟩,⟨Z1356,(R Z4925 u76 76),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6356 u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2878,(R (R Z7201 u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z556,Z4200,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6664,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R Z7405 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z936,Z4599,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5542,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6807,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R Z7503 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R Z7651 u64 64) u88 88),Z35⟩,⟨(R Z1197 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,(R Z6100 u64 64),Z1954,Z1954⟩,⟨Z2780,(R Z7068 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4011 u8 8) u72 72),Z7803,(R u78 Z281 78)⟩,⟨Z1401,(R (R Z4959 u76 76) u106 106),Z1401,Z1401⟩,⟨(R Z2162 u44 44),Z6428,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,(R (R Z7306 u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z577,Z4322,Z577,Z577⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5259,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6736 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3306,(R (R Z7432 u80 80) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u20 Z994 20),(R Z4668 u106 106),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1765,(R Z5610 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6826 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3578,(R Z7521 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R (R Z7681 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1278,(R (R Z4855 u8 8) u72 72),Z1278,Z1278⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨Z2810,Z7093,Z2810,Z2810⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4032 u8 8) u72 72),(R Z7842 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨(R u20 Z1421 20),(R (R Z4984 u76 76) u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u108 Z2225 108),Z6496,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩⟩,⟨⟨Z746,Z4428,Z746,Z746⟩,⟨(R u29 Z1567 29),Z5420,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6768,Z2469,Z2469⟩,⟨Z3341,(R Z7456 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z1011 20),(R (R (R Z4746 u8 8) u72 72) u76 76),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1818,(R Z5728 u103 103),Z1818,Z1818⟩,⟨Z2628,Z6844,Z2628,Z2628⟩,⟨Z3641,Z7552,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,Z7719,(R u65 Z116 65)⟩,⟨Z1333,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1333,Z1333⟩,⟨Z2038,(R Z6292 u64 64),Z2038,Z2038⟩,⟨Z2852,Z7147,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z491 78),(R Z4080 u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5021 u76 76) u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2305 45),(R Z6568 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3054 60),Z7373,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4508,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1632 u64 64),Z5471,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2512 113),(R Z6789 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3424,(R Z7484 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z1117,(R (R Z4799 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1848,(R Z5826 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z6871,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3682,(R (R Z7577 u64 64) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7634 u88 88),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z4821 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6032,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6987,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3994 u8 8) u72 72),(R Z7762 u64 64),(R u1 Z195 1)⟩,⟨Z1374,(R (R Z4929 u76 76) u103 103),Z1374,Z1374⟩,⟨Z2107,Z6372,Z2107,Z2107⟩,⟨(R Z2888 u88 88),(R Z7227 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z560 u76 76),Z4207,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z5220,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,(R (R Z7411 u80 80) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z980,Z4608,Z980,Z980⟩,⟨Z1730,(R Z5552 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,(R Z7508 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R (R Z7659 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z1202 20),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1961,(R Z6124 u88 88),Z1961,Z1961⟩,⟨Z2784,(R Z7074 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z292,(R (R (R Z4017 u8 8) u72 72) u103 103),Z7808,Z292⟩,⟨Z1408,(R Z4966 u76 76),Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z6444,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2957 60),Z7312,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4340 u103 103),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1533 93),Z5268,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6745,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7441 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z998 20),Z4716,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1788,(R Z5655 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6830,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7533,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7688,Z88⟩,⟨(R u93 Z1292 93),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z6220,Z1984,Z1984⟩,⟨(R Z2835 u127 127),Z7101,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4042 u8 8) u72 72),(R Z7851 u64 64),(R Z352 u103 103)⟩,⟨Z1425,(R (R Z4994 u76 76) u103 103),Z1425,Z1425⟩,⟨(R u108 Z2273 108),Z6516,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7350,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z767,Z4463,Z767,Z767⟩,⟨(R u93 Z1581 93),Z5429,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2478 108),Z6773,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3359,(R Z7462 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5754 u106 106),Z1824,Z1824⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6850,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3647,(R Z7556 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7731 u64 64),(R u65 Z126 65)⟩,⟨Z1341,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1341,Z1341⟩,⟨Z2047,(R Z6309 u80 80),Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R Z7169 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z513,(R (R Z4096 u76 76) u106 106),Z513,Z513⟩,⟨(R u29 Z1469 29),(R (R Z5030 u76 76) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7387 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4532,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5492 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R Z6794 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R (R Z7488 u64 64) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z1128,(R (R Z4803 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u108 Z1852 108),Z5968,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩,⟨Z3690,(R Z7587 u64 64),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z1858 108),Z5989,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2746,(R Z6931 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z139,(R Z3946 u106 106),Z7738,Z139⟩,⟨Z1346,(R (R Z4890 u8 8) u72 72),Z1346,Z1346⟩,⟨(R Z2056 u8 8),(R Z6328 u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,Z7177,Z2867,Z2867⟩⟩,⟨⟨Z531,(R Z4107 u76 76),Z531,Z531⟩,⟨(R u29 Z1475 29),(R Z5043 u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z6612,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,(R Z4559 u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩,⟨Z3465,Z7495,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7640 u88 88),(R u65 Z27 65)⟩,⟨Z1190,(R (R Z4828 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1943,Z6060,Z1943,Z1943⟩,⟨Z2773,(R Z7056 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4000 u8 8) u72 72),(R Z7775 u64 64),(R u65 Z232 65)⟩,⟨Z1385,(R Z4952 u76 76),Z1385,Z1385⟩,⟨Z2144,Z6396,Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z7278,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z566,(R Z4227 u106 106),Z566,Z566⟩,⟨(R u29 Z1502 29),(R Z5227 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6696,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7421 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4636 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1750,(R Z5562 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R Z6818 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R (R Z7666 u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z1210,(R (R Z4847 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1968,Z6148,Z1968,Z1968⟩,⟨(R u63 Z2795 63),(R Z7083 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z318,(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z7816 u64 64),Z318⟩,⟨Z1413,(R (R Z4972 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u108 Z2217 108),(R Z6464 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2979,(R Z7320 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4370,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5286 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6752 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3320,(R Z7447 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z4739 u8 8) u72 72) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1801,(R (R Z5680 u103 103) u106 106),Z1801,Z1801⟩,⟨(R u113 Z2612 113),Z6836,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3618,(R Z7538 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,Z7697,(R u1 Z99 1)⟩,⟨Z1316,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨Z2001,Z6244,Z2001,Z2001⟩,⟨Z2840,(R Z7109 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R Z4065 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1430 20),(R Z5003 u76 76),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),Z6536,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124)⟩,⟨Z3045,Z7357,Z3045,Z3045⟩⟩,⟨⟨(R Z776 u77 77),(R Z4488 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R Z6781 u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,(R (R Z7467 u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z1091,(R (R Z4775 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1834,(R (R Z5789 u103 103) u106 106),Z1834,Z1834⟩,⟨(R Z2677 u84 84),Z6857,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3656,(R Z7569 u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,Z7618,(R u1 Z11 1)⟩,⟨Z1146,(R (R Z4814 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u108 Z1862 108),Z6000,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2752,Z6948,Z2752,Z2752⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3982 u8 8) u72 72),Z7744,(R Z163 u8 8)⟩,⟨Z1353,(R (R Z4899 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2073,(R Z6344 u80 80),Z2073,Z2073⟩,⟨Z2872,(R Z7191 u80 80),Z2872,Z2872⟩⟩,⟨⟨Z551,Z4195,Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5052 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6628 u64 64),Z2329,Z2329⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4584,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,(R Z7500 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7644 u88 88),(R u65 Z31 65)⟩,⟨Z1194,(R (R Z4832 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1949,Z6088,Z1949,Z1949⟩,⟨Z2777,Z7065,Z2777,Z2777⟩⟩,⟨⟨Z266,(R (R Z4006 u8 8) u72 72),Z7789,Z266⟩,⟨Z1394,(R Z4956 u76 76),Z1394,Z1394⟩,⟨(R Z2158 u44 44),Z6412,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),(R Z7296 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z571,Z4248,Z571,Z571⟩,⟨(R u29 Z1509 29),(R Z5250 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6723,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7428 u80 80) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u20 Z991 20),(R Z4659 u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1761,(R Z5591 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6823 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R (R Z7677 u64 64) u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z1219 20),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1972,(R Z6168 u64 64),Z1972,Z1972⟩,⟨(R u63 Z2802 63),Z7089,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z340,(R (R Z4028 u8 8) u72 72),(R Z7836 u64 64),Z340⟩,⟨(R u20 Z1418 20),(R Z4979 u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2222 108),(R Z6484 u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7337 u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z724,(R Z4392 u103 103),Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z5296 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6763 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3333,(R (R Z7452 u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1007 20),(R (R (R (R Z4743 u8 8) u72 72) u76 76) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1814 u103 103),Z5693,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,Z7543,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z7707,(R u1 Z103 1)⟩,⟨Z1327,(R (R Z4872 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2033,Z6280,Z2033,Z2033⟩,⟨Z2846,(R Z7116 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z459,(R Z4074 u76 76),Z459,Z459⟩,⟨Z1440,(R Z5010 u76 76),Z1440,Z1440⟩,⟨(R u45 Z2301 45),Z6556,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3049 u124 124),(R Z7369 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z796,Z4498,Z796,Z796⟩,⟨(R Z1629 u64 64),(R Z5447 u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2509 113),(R Z6785 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,(R Z7480 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z1111,(R (R Z4779 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1844 u44 44),(R Z5800 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R Z7574 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7631 u64 64),(R u65 Z19 65)⟩,⟨Z1155,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1155,Z1155⟩,⟨(R u45 Z1873 45),Z6020,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2762,(R Z6973 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3991 u8 8) u72 72),Z7755,(R (R Z191 u76 76) u84 84)⟩,⟨Z1358,(R Z4926 u76 76),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6360,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,(R Z7203 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6668,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3196,(R Z7408 u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u20 Z941 20),Z4600,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,(R Z5543 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6809,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7504 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R Z7652 u88 88),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),(R (R Z4838 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,(R Z6112 u80 80),Z1956,Z1956⟩,⟨Z2781,(R Z7069 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4012 u8 8) u72 72),Z7804,(R u78 Z282 78)⟩,⟨Z1404,(R Z4960 u76 76),Z1404,Z1404⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,⟨Z2946,(R Z7308 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4328,Z579,Z579⟩,⟨(R u93 Z1530 93),(R Z5260 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6737,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3310,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u20 Z995 20),Z4687,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R Z6827 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,Z7523,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7683 u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6204,Z1976,Z1976⟩,⟨Z2817,(R Z7094 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4034 u8 8) u72 72),Z7843,(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4987 u76 76),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7345,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z747,Z4431,Z747,Z747⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5422,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u108 Z2472 108),Z6769,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3351,(R Z7457 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z1042,(R (R (R Z4747 u8 8) u72 72) u76 76),Z1042,Z1042⟩,⟨Z1819,(R Z5732 u106 106),Z1819,Z1819⟩,⟨(R u60 Z2633 60),Z6845,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3642,Z7553,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R Z7722 u64 64),(R u65 Z117 65)⟩,⟨Z1335,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨Z2041,(R Z6296 u80 80),Z2041,Z2041⟩,⟨Z2853,Z7148,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z502 78),(R Z4087 u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5024 u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2306 45),Z6572,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3056 60),Z7375,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4520,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,(R Z5474 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z6791 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3425,(R (R Z7485 u64 64) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z1119,(R (R Z4800 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u108 Z1849 108),(R Z5848 u106 106),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2719 113),(R Z6873 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,Z7579,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7635 u88 88),(R u65 Z23 65)⟩,⟨Z1172,(R (R Z4822 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z6036,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z6991 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3995 u8 8) u72 72),Z7770,(R u1 Z206 1)⟩,⟨Z1380,(R (R Z4930 u76 76) u106 106),Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u88 88),(R (R Z7237 u64 64) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4208,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5222,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,(R Z7412 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z981,Z4615,Z981,Z981⟩,⟨Z1733,Z5555,Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,(R Z7509 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7661 u88 88),(R u1 Z41 1)⟩,⟨Z1203,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1203,Z1203⟩,⟨Z1962,Z6128,Z1962,Z1962⟩,⟨Z2785,(R Z7078 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4018 u8 8) u72 72) u103 103),Z7809,(R u78 Z293 78)⟩,⟨Z1409,(R Z4967 u76 76),Z1409,Z1409⟩,⟨(R Z2211 u44 44),(R Z6448 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2958 60),Z7314,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4343 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5269 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2409 109),Z6746,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7442 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z4734 u8 8) u72 72) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1789,(R Z5656 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7534,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,Z7689,(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z6224,Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z7103,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,(R (R Z4043 u8 8) u72 72),(R Z7852 u64 64),Z406⟩,⟨(R u60 Z1426 60),(R (R Z4995 u76 76) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z6520,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u60 Z3007 60),Z7351,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4470,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5432,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6774,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3372,(R Z7463 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5757,Z1825,Z1825⟩,⟨Z2660,Z6851,Z2660,Z2660⟩,⟨Z3649,Z7559,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7732 u64 64),(R u65 Z127 65)⟩,⟨Z1342,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1342,Z1342⟩,⟨Z2051,(R Z6312 u80 80),Z2051,Z2051⟩,⟨(R Z2862 u64 64),(R Z7171 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z517,(R Z4099 u76 76),Z517,Z517⟩,⟨(R u29 Z1470 29),(R (R Z5032 u76 76) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6592,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7390,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4538,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7489 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1131,(R (R Z4804 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u108 Z1853 108),Z5976,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2737,Z6879,Z2737,Z2737⟩,⟨Z3691,Z7588,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7606,(R u1 Z6 1)⟩,⟨(R Z1143 u88 88),(R (R Z4809 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z1859 108),Z5992,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2748,(R Z6935 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z141,(R (R (R Z3974 u8 8) u72 72) u76 76),(R Z7740 u64 64),Z141⟩,⟨Z1347,(R (R Z4892 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2067,(R Z6332 u80 80),Z2067,Z2067⟩,⟨Z2868,Z7183,Z2868,Z2868⟩⟩,⟨⟨Z534,(R Z4115 u76 76),Z534,Z534⟩,⟨(R u29 Z1477 29),(R Z5045 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6616,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7397 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,(R Z4560 u103 103),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5528,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7641 u88 88),(R u65 Z28 65)⟩,⟨Z1191,(R (R Z4829 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1945,Z6072,Z1945,Z1945⟩,⟨Z2774,Z7057,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4002 u8 8) u72 72),Z7782,(R u65 Z233 65)⟩,⟨Z1388,(R Z4953 u76 76),Z1388,Z1388⟩,⟨Z2153,(R Z6400 u64 64),Z2153,Z2153⟩,⟨(R u49 Z2907 49),Z7285,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z567,Z4232,Z567,Z567⟩,⟨(R u29 Z1504 29),(R Z5228 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R Z6700 u64 64),Z2382,Z2382⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4644 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1751,(R Z5564 u103 103),Z1751,Z1751⟩,⟨Z2574,(R Z6819 u88 88),Z2574,Z2574⟩,⟨Z3566,Z7514,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R Z7673 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z1212 20),(R (R Z4849 u8 8) u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1969,Z6156,Z1969,Z1969⟩,⟨(R u63 Z2796 63),Z7084,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z320,(R (R (R Z4024 u8 8) u72 72) u106 106),(R Z7817 u64 64),Z320⟩,⟨Z1414,(R Z4974 u76 76),Z1414,Z1414⟩,⟨(R u108 Z2219 108),(R Z6472 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2990,Z7326,Z2990,Z2990⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4374,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5288 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6753,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3323,(R Z7448 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1811,(R Z5681 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z6837,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,Z7540,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z7699,(R u1 Z100 1)⟩,⟨Z1321,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1321,Z1321⟩,⟨Z2030,(R Z6248 u88 88),Z2030,Z2030⟩,⟨Z2841,(R Z7110 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R Z4066 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5004 u76 76) u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2297 45),Z6540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7361 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z783,Z4490,Z783,Z783⟩,⟨Z1620,Z5443,Z1620,Z1620⟩,⟨(R u113 Z2506 113),(R Z6782 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7474 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z1095,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨Z1837,(R Z5792 u103 103),Z1837,Z1837⟩,⟨(R (R Z2678 u84 84) u124 124),Z6858,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3671,(R Z7570 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R Z7622 u64 64),(R u1 Z13 1)⟩,⟨(R Z1147 u88 88),(R (R Z4815 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,Z6008,Z1863,Z1863⟩,⟨Z2754,Z6950,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z3983 u8 8) u72 72),Z7745,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1354,(R Z4922 u76 76),Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6348 u64 64) u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2874,(R Z7197 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z554,Z4196,Z554,Z554⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7402 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4592 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6805 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R Z7501 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7646 u88 88),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6092,Z1951,Z1951⟩,⟨Z2778,Z7066,Z2778,Z2778⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4007 u8 8) u72 72),(R Z7790 u64 64),(R Z270 u8 8)⟩,⟨Z1395,(R Z4957 u76 76),Z1395,Z1395⟩,⟨(R Z2159 u44 44),Z6416,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7302 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4313,Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5251 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6734,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3304,(R (R Z7430 u80 80) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u20 Z992 20),(R Z4660 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1762 u106 106),(R Z5600 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6824 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3574,Z7519,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R Z7678 u88 88),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z4853 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1973,Z6180,Z1973,Z1973⟩,⟨(R u63 Z2804 63),Z7091,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z343,(R (R Z4030 u8 8) u72 72),Z7838,Z343⟩,⟨Z1419,(R Z4980 u76 76),Z1419,Z1419⟩,⟨(R u108 Z2223 108),(R Z6488 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7341 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z729,Z4402,Z729,Z729⟩,⟨(R u29 Z1565 29),Z5305,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2466 108),(R Z6764 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3335,(R Z7453 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1008 20),(R (R (R (R Z4744 u8 8) u72 72) u76 76) u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1815,(R Z5717 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6842,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,Z7544,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7708,(R u1 Z104 1)⟩,⟨Z1329,(R (R Z4874 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2035,Z6284,Z2035,Z2035⟩,⟨Z2847,(R (R Z7117 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z475,(R Z4078 u76 76),Z475,Z475⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5012 u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),Z6560,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7371,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4500,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1630 u64 64),Z5464,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2510 113),(R Z6787 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,(R Z7481 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z1114,(R (R Z4780 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 Z1846 108),(R (R Z5819 u103 103) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2708 113),Z6869,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3677,(R Z7575 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7632 u64 64),(R u65 Z20 65)⟩,⟨Z1158,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1158,Z1158⟩,⟨(R u45 Z1880 45),Z6024,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2763,(R Z6974 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z3992 u8 8) u72 72),(R Z7758 u64 64),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1360,(R Z4927 u76 76),Z1360,Z1360⟩,⟨(R u45 Z2089 45),Z6364,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2883,Z7206,Z2883,Z2883⟩⟩,⟨⟨Z558,Z4203,Z558,Z558⟩,⟨(R u93 Z1492 93),(R Z5214 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6672 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,(R Z7409 u80 80),Z3198,Z3198⟩⟩,⟨⟨Z962,Z4603,Z962,Z962⟩,⟨Z1723,Z5547,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6810,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3512,(R Z7506 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7654 u88 88),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),(R (R Z4839 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨Z2782,(R (R Z7070 u80 80) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4015 u8 8) u72 72),Z7805,(R u78 Z290 78)⟩,⟨Z1406,(R Z4962 u76 76),Z1406,Z1406⟩,⟨Z2203,Z6436,Z2203,Z2203⟩,⟨(R u60 Z2947 60),Z7309,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z582,Z4332,Z582,Z582⟩,⟨(R u93 Z1531 93),(R Z5261 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6742,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7435 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z996 20),Z4688,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1786,(R Z5617 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z7525,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R Z7684 u64 64) u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1978,Z6212,Z1978,Z1978⟩,⟨Z2820,(R Z7095 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4035 u8 8) u72 72),Z7844,(R (R Z350 u72 72) u103 103)⟩,⟨(R u60 Z1423 60),(R Z4991 u76 76),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2231,Z6504,Z2231,Z2231⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7347,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z748,(R Z4443 u106 106),Z748,Z748⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5423 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u108 Z2473 108),Z6770,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3352,(R Z7459 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5736 u106 106),Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R Z6847 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3644,Z7554,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,Z7724,(R u65 Z118 65)⟩,⟨Z1336,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z2042,(R Z6300 u80 80),Z2042,Z2042⟩,⟨Z2856,(R Z7162 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4091 u76 76) u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5025 u76 76),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6580,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3061 60),(R Z7376 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4524 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z5479,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R Z7486 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z1120,(R (R Z4801 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1850,Z5956,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6874,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3686,Z7580,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7637 u88 88),(R u65 Z24 65)⟩,⟨Z1174,(R (R Z4824 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z2770,Z7004,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3996 u8 8) u72 72),Z7771,(R u65 Z221 65)⟩,⟨Z1382,(R Z4931 u76 76),Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6384,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u88 88),Z7245,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),Z4212,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5223,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6684,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3208,(R Z7415 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z982,Z4616,Z982,Z982⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6815,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7510 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7662 u88 88),(R u1 Z42 1)⟩,⟨Z1205,(R (R Z4843 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨Z2786,(R Z7080 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4019 u8 8) u72 72) u103 103),Z7810,(R Z296 u72 72)⟩,⟨Z1410,(R Z4968 u76 76),Z1410,Z1410⟩,⟨(R Z2212 u44 44),(R Z6452 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2959 60),Z7316,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4356,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5277 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),(R Z6747 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,(R (R Z7443 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z4736 u8 8) u72 72) u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1791,Z5666,Z1791,Z1791⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7535,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,Z7691,(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,(R Z6232 u64 64),Z1989,Z1989⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7106 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4044 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1427 20),(R Z4996 u76 76),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),Z6524,(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124)⟩,⟨(R u60 Z3009 60),(R Z7352 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4472,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6775,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R Z7464 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨Z2666,Z6852,Z2666,Z2666⟩,⟨Z3651,Z7562,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7733,(R u65 Z128 65)⟩,⟨Z1343,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1343,Z1343⟩,⟨(R Z2052 u8 8),(R Z6313 u80 80),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2864 u64 64),(R Z7172 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z518,(R Z4100 u76 76),Z518,Z518⟩,⟨(R u29 Z1471 29),(R (R Z5034 u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6596,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7391 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5523,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩,⟨⟨Z1138,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1138,Z1138⟩,⟨Z1854,Z5980,Z1854,Z1854⟩,⟨Z2742,(R Z6880 u64 64),Z2742,Z2742⟩,⟨Z3699,Z7591,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z7607,(R u1 Z7 1)⟩,⟨(R Z1144 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5993,Z1860,Z1860⟩,⟨Z2749,(R Z6944 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u20 Z149 20),(R (R (R Z3975 u8 8) u72 72) u76 76),Z7742,(R u20 Z149 20)⟩,⟨Z1348,(R (R Z4894 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2068,(R Z6336 u80 80),Z2068,Z2068⟩,⟨Z2869,(R Z7187 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z536,(R Z4116 u76 76),Z536,Z536⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5047 u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7398 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z930 u84 84),(R Z4563 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5530,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6802,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3471,Z7498,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7642 u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z1192,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z1946,Z6080,Z1946,Z1946⟩,⟨Z2775,Z7062,Z2775,Z2775⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4004 u8 8) u72 72),Z7784,(R Z244 u77 77)⟩,⟨Z1391,(R Z4954 u76 76),Z1391,Z1391⟩,⟨Z2156,(R Z6404 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z7294 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,Z4239,Z568,Z568⟩,⟨(R u29 Z1505 29),Z5233,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z6708 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7423 u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z988,(R Z4652 u106 106),Z988,Z988⟩,⟨(R Z1759 u106 106),(R Z5570 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,(R Z6820 u88 88),Z2575,Z2575⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R Z7674 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1214 20),(R (R Z4850 u8 8) u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1970,Z6160,Z1970,Z1970⟩,⟨Z2797,Z7086,Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4025 u8 8) u72 72),Z7833,(R Z323 u8 8)⟩,⟨Z1416,(R Z4975 u76 76),Z1416,Z1416⟩,⟨(R u108 Z2220 108),(R Z6476 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7330,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4377,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5290 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u64 64),Z6758,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3325,(R Z7449 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z4741 u8 8) u72 72) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1812 u103 103),(R Z5683 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6838 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7541,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R Z7704 u64 64),(R u1 Z101 1)⟩,⟨Z1322,(R (R Z4870 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2031,Z6252,Z2031,Z2031⟩,⟨Z2843,(R Z7112 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),(R Z4070 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),(R (R Z5005 u76 76) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7362,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z784,Z4492,Z784,Z784⟩,⟨Z1623,Z5445,Z1623,Z1623⟩,⟨(R u113 Z2507 113),(R Z6783 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3386,(R Z7477 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z1107,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1107,Z1107⟩,⟨(R Z1839 u44 44),(R Z5794 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6859,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3672,(R Z7572 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z7625,(R u1 Z16 1)⟩,⟨Z1148,(R (R Z4816 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1864 108),Z6012,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2755,Z6951,Z2755,Z2755⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z3984 u8 8) u72 72),(R Z7747 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,(R Z4923 u76 76),Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),Z6352,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2877,(R Z7200 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7403 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z934,(R Z4595 u106 106),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5540,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6806 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7502 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7648 u88 88),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R (R Z4834 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1953,Z6096,Z1953,Z1953⟩,⟨Z2779,(R Z7067 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4008 u8 8) u72 72),(R Z7796 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1396,(R (R Z4958 u76 76) u103 103),Z1396,Z1396⟩,⟨(R Z2160 u44 44),Z6420,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7305 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z576,Z4318,Z576,Z576⟩,⟨(R u93 Z1528 93),Z5256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6735,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3305,(R (R Z7431 u80 80) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u20 Z993 20),(R Z4667 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1763 u106 106),Z5606,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R Z6825 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,Z7520,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7680 u88 88),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R Z6188 u88 88),Z1974,Z1974⟩,⟨(R u63 Z2807 63),Z7092,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4031 u8 8) u72 72),(R Z7841 u64 64),(R Z347 u72 72)⟩,⟨(R u60 Z1420 60),(R (R Z4983 u76 76) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2224 108),(R (R Z6492 u64 64) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7342 u64 64) u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z733,Z4414,Z733,Z733⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5419,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 Z2467 108),(R Z6767 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3339,(R Z7455 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1817 u103 103),(R (R Z5725 u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6843,Z2626,Z2626⟩,⟨Z3639,(R Z7545 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R Z7711 u64 64),(R u65 Z115 65)⟩,⟨Z1330,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1330,Z1330⟩,⟨Z2036,Z6288,Z2036,Z2036⟩,⟨Z2850,Z7132,Z2850,Z2850⟩⟩,⟨⟨(R Z480 u14 14),(R Z4079 u76 76),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5019 u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2303 45),Z6564,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3051 u127 127),Z7372,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4507,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1631 u64 64),(R Z5465 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2511 113),(R Z6788 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3422,(R (R Z7482 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z1116,(R (R Z4782 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1847,(R (R Z5821 u103 103) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6870,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3680,(R Z7576 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7633 u88 88),(R u65 Z21 65)⟩,⟨Z1161,(R (R Z4820 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R Z6028 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R (R Z6981 u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z3993 u8 8) u72 72),Z7761,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1370,(R Z4928 u76 76),Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6368,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2887,Z7207,Z2887,Z2887⟩⟩,⟨⟨(R Z559 u76 76),Z4206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5215 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6673,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R (R Z7410 u64 64) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z979,Z4607,Z979,Z979⟩,⟨Z1729,(R Z5551 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3524,(R Z7507 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7655 u88 88),(R u1 Z39 1)⟩,⟨Z1200,(R (R Z4840 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨Z2783,(R Z7073 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4016 u8 8) u72 72),(R Z7807 u64 64),(R u78 Z291 78)⟩,⟨Z1407,(R Z4964 u76 76),Z1407,Z1407⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨Z2952,Z7311,Z2952,Z2952⟩⟩,⟨⟨(R Z588 u44 44),Z4336,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5266,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2397 45),Z6743,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7438 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z997 20),Z4704,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1787,(R Z5630 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3858,(R (R Z7687 u64 64) u88 88),Z87⟩,⟨(R u93 Z1287 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z6216,Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),Z7099,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4036 u8 8) u72 72),(R Z7848 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1424 20),(R Z4992 u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7349,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z750,(R Z4444 u106 106),Z750,Z750⟩,⟨(R u93 Z1580 93),(R Z5424 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,Z6771,Z2475,Z2475⟩,⟨Z3353,(R (R Z7460 u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z1065,(R (R Z4769 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1822,(R Z5753 u103 103),Z1822,Z1822⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6848,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,Z7725,(R u65 Z125 65)⟩,⟨Z1337,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨Z2044,(R (R Z6304 u80 80) u88 88),Z2044,Z2044⟩,⟨Z2859,Z7165,Z2859,Z2859⟩⟩,⟨⟨Z512,(R (R Z4095 u76 76) u106 106),Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3067 60),Z7386,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4527 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5488 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6793,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R (R Z7487 u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z1127,(R (R Z4802 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1851,Z5960,Z1851,Z1851⟩,⟨Z2731,Z6876,Z2731,Z2731⟩,⟨Z3689,Z7582,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7638 u88 88),(R u65 Z25 65)⟩,⟨Z1186,(R (R Z4826 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,⟨Z2771,Z7029,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3998 u8 8) u72 72),Z7772,(R u65 Z226 65)⟩,⟨Z1383,(R Z4933 u76 76),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z6388,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2891 u88 88),(R Z7256 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z563 u76 76),Z4216,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,Z5224,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6688 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R Z7417 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4624 u103 103) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,(R (R Z5559 u103 103) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6816,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,(R (R Z7511 u64 64) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7663 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z1206 20),(R (R Z4844 u8 8) u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1966,Z6136,Z1966,Z1966⟩,⟨Z2787,(R (R Z7081 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z300,(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7811 u64 64),Z300⟩,⟨Z1411,(R Z4970 u76 76),Z1411,Z1411⟩,⟨(R Z2213 u44 44),(R Z6456 u88 88),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z2962 60),Z7318,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z714 78),Z4362,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5278 u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2421 109),Z6748,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z7444 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z4737 u8 8) u72 72) u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1799,(R Z5672 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z6834,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7536,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,Z7694,(R u1 Z91 1)⟩,⟨Z1304,(R (R Z4864 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1996,(R Z6236 u80 80),Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7107 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4055 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4998 u76 76),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R Z6532 u64 64),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124)⟩,⟨(R u63 Z3018 63),Z7353,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4484 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R Z5435 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),(R Z6778 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,(R Z7465 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4773 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5764 u103 103),Z1830,Z1830⟩,⟨(R Z2675 u124 124),Z6853,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3652,(R Z7567 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,Z7735,(R u65 Z129 65)⟩,⟨Z1344,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1344,Z1344⟩,⟨(R Z2053 u8 8),(R Z6316 u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2865 u64 64),(R Z7173 u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z519,(R Z4103 u76 76),Z519,Z519⟩,⟨(R u29 Z1473 29),(R (R Z5038 u76 76) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6600 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7393,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,Z4548,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5524 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6797,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩,⟨⟨Z1139,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1139,Z1139⟩,⟨(R u108 Z1855 108),(R Z5984 u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2743,(R Z6882 u64 64),Z2743,Z2743⟩,⟨Z3703,(R Z7596 u64 64),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33843 ok33843)
