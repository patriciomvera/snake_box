import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s21543 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7379562404179991855128) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 90169349013516) (lf 127004935774343) (lf 127004935774343)) (lf 7583899665) (lf 3490077)) (node (node (lf 110511187370117) (lf 8265042150715703230492) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 101166076067876) (lf 131403384938639) (lf 131403384938639)) (lf 1558297154291384394) (lf 3440993)) (node (node (lf 1140957193) (lf 8265042157312772997160) (lf 1140957193) (lf 1140957193)) (lf 105565532881048) (lf 1892455) (lf 105558217089088)) (node (node (lf 101715094446217) (lf 1080962874132234292) (lf 101715094446217) (lf 101715094446217)) (lf 98531217821732469624815622) (lf 1974385) (lf 783705505100316688))) (node (node (node (lf 1089541) (lf 8265105198911463276568) (lf 1089541) (lf 1089541)) (node (lf 10920724715757726105608) (lf 108861583835156) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 102762974726248130400518164) (lf 3457327)) (node (node (lf 13624270987) (lf 756691603917439006) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 130855037943876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101304989) (lf 3424633)) (node (node (lf 14161207443) (lf 7379562415175108132908) (lf 14161207443) (lf 14161207443)) (lf 4362575917) (lf 1908841) (lf 1008923970718318659)) (node (node (lf 103914386137229) (lf 1008911876090396736) (lf 103914386137229) (lf 103914386137229)) (lf 57729259986953) (lf 13724904574675183108148) (lf 8855337954478412857360))) (node (node (node (lf 13221798021) (lf 756690504942682140) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1359910) (lf 1400875) (lf 1400875)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 702640716170477700) (lf 810734799445983262) (lf 702640716170477700) (lf 702640716170477700)) (lf 9002857884217955877012) (lf 1585320401457348696) (lf 79169938022416)) (node (node (lf 702645114753925252) (lf 8265105209906579554348) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953575583) (lf 1049465172316979368) (lf 6641530507245635469328)) (node (node (lf 122058542669966) (lf 131948912214092) (lf 122058542669966) (lf 122058542669966)) (lf 8560262138234951729288) (lf 2007261) (lf 8264843990133075312664))) (node (node (node (lf 13356032135) (lf 8264925057125391384604) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 134152767569976) (lf 130303739076749) (lf 130303739076749)) (lf 6510288921) (lf 3211601)) (node (node (lf 96216999387271) (lf 1080950779504328734) (lf 96216999387271) (lf 96216999387271)) (lf 3825541145) (lf 8929278100447367282850) (lf 900806791725080606)) (node (node (lf 118208171532423) (lf 1008901980485746734) (lf 118208171532423) (lf 118208171532423)) (lf 1630403) (lf 16175177957) (lf 7084306408210998558736)) (node (node (lf 99517413531813) (lf 118756383326216) (lf 99517413531813) (lf 99517413531813)) (lf 16040648847) (lf 3449251) (lf 6420241640352802766872)))) (node (node (node (node (lf 1204357) (lf 8855301930079440338968) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 1163278) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7718215763) (lf 3440927)) (node (node (lf 110512261177481) (lf 1008892084881031196) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 8560181053094384680996) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827027) (lf 3162467)) (node (node (lf 79724123619464) (lf 1008898681950863400) (lf 79724123619464) (lf 79724123619464)) (lf 499763) (lf 7449927719) (lf 1080969471201927232)) (node (node (lf 828746454143238280) (lf 8855401024664405458996) (lf 828746454143238280) (lf 828746454143238280)) (lf 118210990497927) (lf 1657386792662171752) (lf 810727102864588816))) (node (node (node (lf 2483200005) (lf 6346391615862070296604) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 8560181044298291658772) (lf 128104447402149) (lf 128104447402149)) (lf 12617996333166656798742) (lf 3506485)) (node (node (lf 42333143965709) (lf 6641602572536254922782) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 130857453863016) (lf 134702591025331) (lf 134702591025331)) (lf 794719) (lf 3219847)) (node (node (lf 29139004497941) (lf 8265006130714777223212) (lf 29139004497941) (lf 29139004497941)) (lf 4094009373) (lf 7584161833) (lf 6198790635077291409424)) (node (node (lf 120958896808084) (lf 8855446067257749012544) (lf 120958896808084) (lf 120958896808084)) (lf 57729259970569) (lf 1982694) (lf 963849490866536464))) (node (node (node (lf 2617368583) (lf 6641602571436743295004) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 1507384) (lf 15772000427) (lf 15772000427)) (lf 48934106603545) (lf 3473729)) (node (node (lf 774704907479523460) (lf 7379562407478526738462) (lf 774704907479523460) (lf 774704907479523460)) (lf 1396146674166186006) (lf 106994141370981130044981282) (lf 774702701744513048)) (node (node (lf 810733705035423876) (lf 7379562416274619760686) (lf 810733705035423876) (lf 810733705035423876)) (lf 175926223011896) (lf 13355938164705535279146) (lf 702640712344371216)) (node (node (lf 352291) (lf 1080987063388209236) (lf 352291) (lf 352291)) (lf 1925323) (lf 3129454) (lf 7379409281792660979736))) (node (node (node (lf 40133852274697) (lf 810733700471226396) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674252) (lf 129755526299716) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 119311441666201) (lf 3490133)) (node (node (lf 11745239183) (lf 8265105202209998159902) (lf 11745239183) (lf 11745239183)) (lf 35737953542169) (lf 7852564517) (lf 900827139132686376)) (node (node (lf 963857191877664902) (lf 7379562419573154644020) (lf 963857191877664902) (lf 963857191877664902)) (lf 55531042086981) (lf 1080994218402152620) (lf 8264898028930557345808)) (node (node (lf 99517413499013) (lf 8560117987306438590472) (lf 99517413499013) (lf 99517413499013)) (lf 130855441318030) (lf 3293449) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204359) (lf 8265042148516679974936) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 8560172033800502018062) (lf 22542605918217) (lf 22542605918217)) (lf 1089988771729391762) (lf 3195173)) (node (node (lf 7379454317793297612932) (lf 1080949679992766492) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 127554489745446) (lf 417811) (lf 417811)) (lf 1810525) (lf 3309929)) (node (node (lf 9731932296) (lf 783720898799976492) (lf 9731932296) (lf 9731932296)) (lf 1564861) (lf 15638257863) (lf 10939433036)) (node (node (lf 972878684850667656) (lf 7896107289032050409536) (lf 972878684850667656) (lf 972878684850667656)) (lf 8486466154191170060422) (lf 132507124990184) (lf 7379562399781945344016))) (node (node (node (lf 10000343173) (lf 7379409283991684235292) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 7305793441184017317910) (lf 128104447385737) (lf 128104447385737)) (lf 14564384967) (lf 3424567)) (node (node (lf 86321394720907) (lf 774706002963824670) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 9002902928456405270596) (lf 101716973625493) (lf 101716973625493)) (lf 778271) (lf 3408255)) (node (node (lf 86321931657363) (lf 8855337969871575646252) (lf 86321931657363) (lf 86321931657363)) (lf 1581245) (lf 132506789404841) (lf 7084234350616960499728)) (node (node (lf 157232243326990) (lf 1080973869248512072) (lf 157232243326990) (lf 157232243326990)) (lf 119310502125765) (lf 7852597305) (lf 5829873772398985314328))) (node (node (node (lf 10134560903) (lf 774704903452196892) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 1900648) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 3195205)) (node (node (lf 25840603750411) (lf 8265006123018195828766) (lf 25840603750411) (lf 25840603750411)) (lf 1515577) (lf 1876131) (lf 900805692213452828)) (node (node (lf 5838725143) (lf 8265006131814288850990) (lf 5838725143) (lf 5838725143)) (lf 21475369016) (lf 16040943787) (lf 6641539514444890226704)) (node (node (lf 1400995) (lf 90169080578056) (lf 1400995) (lf 1400995)) (lf 5167947789) (lf 1974497) (lf 8264852997332330070040))) (node (node (node (lf 110510650499207) (lf 7379562406379015110684) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 129755660517446) (lf 25841409253391) (lf 25841409253391)) (lf 119311374549144) (lf 3490135)) (node (node (lf 96217938911367) (lf 8264925063722461151272) (lf 96217938911367) (lf 96217938911367)) (lf 4362543145) (lf 15638241477) (lf 1008900880973979692)) (node (node (lf 10330573028832560988180) (lf 8855301945472603127860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 125907571875973) (lf 7449927727) (lf 7084324422609508073488)) (node (node (lf 8412490009117514285188) (lf 8707836055084459556872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510190665) (lf 3211543) (lf 783709903683698712)))) (node (node (node (node (lf 1335435) (lf 1080947480969445400) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 91269397528596) (lf 57727112241161) (lf 57727112241161)) (lf 102762089264516544363790356) (lf 3391789)) (node (node (lf 9597722763) (lf 6346436652957855711262) (lf 9597722763) (lf 9597722763)) (node (lf 1089970077883973778) (lf 127555697705016) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 6241820749) (lf 3482023)) (node (node (lf 10134659219) (lf 7379508371979579588652) (lf 10134659219) (lf 10134659219)) (lf 1564843) (lf 16040911015) (lf 131948912148547)) (node (node (lf 1279072873654419468) (lf 963875879145537600) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 40136939708425) (lf 1990835) (lf 8855301925681393827856))) (node (node (node (lf 11074117765) (lf 8264852999531353325596) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 1343524) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 118211661586583) (lf 3440955)) (node (node (lf 95117487743109) (lf 783713202218582046) (lf 95117487743109) (lf 95117487743109)) (lf 6936804533563976614036) (lf 1827031) (lf 3539327)) (node (node (lf 99516339658901) (lf 1080958476085723180) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 128108474212521) (lf 8264825971336519286800)) (node (node (lf 105014031999119) (lf 8265105225299742343240) (lf 105014031999119) (lf 105014031999119)) (lf 128107668906121) (lf 206715971371064) (lf 7379400274593406222360))) (node (node (node (lf 11208351879) (lf 7379481341585722294300) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 107764488110136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 48933972287513) (lf 3391821)) (node (node (lf 87420906365067) (lf 8265042151815214858270) (lf 87420906365067) (lf 87420906365067)) (lf 466997) (lf 1892515) (lf 1008892084880957468)) (node (node (lf 87421443301511) (lf 95663149383726) (lf 87421443301511) (lf 87421443301511)) (lf 581699) (lf 59930162339885) (lf 711647911599128592)) (node (node (lf 88255274414894044227608610) (lf 107761266884616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 16040681671) (lf 16107962560) (lf 7379454317788934766616))) (node (node (node (lf 84122371432581) (lf 8265006121918684200988) (lf 84122371432581) (lf 84122371432581)) (node (lf 1360147563759878182) (lf 134154915053656) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 761931) (lf 3490139)) (node (node (lf 6420178585566483398790) (lf 864783493069537320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106115288703129) (lf 16443547845) (lf 1008905279020490804)) (node (node (lf 101715094462613) (lf 8265042163909842763828) (lf 101715094462613) (lf 101715094462613)) (lf 1026930679425286276) (lf 16175194287) (lf 8264916043329066860560)) (node (node (lf 3154452519) (lf 101164465455116) (lf 3154452519) (lf 3154452519)) (lf 6510190609) (lf 3375389) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864774696439644184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 91268860657676) (lf 783718705347707014) (lf 783718705347707014)) (lf 7584096273) (lf 3522845)) (node (node (lf 110512261111941) (lf 8855337961075482624028) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 127554355527716) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827037) (lf 3490145)) (node (node (lf 1224988445433233416) (lf 92364614500392) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 101716906541208) (lf 7449944167) (lf 1008911880586788928)) (node (node (lf 119307280490633) (lf 1008905279020630068) (lf 119307280490633) (lf 119307280490633)) (lf 14430052551) (lf 7584211053) (lf 783705505637187600))) (node (node (node (lf 2483101701) (lf 8855401009271242670104) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 118757188632596) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1761367) (lf 3375413)) (node (node (lf 909820592747806859) (lf 756691604454309918) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025198314593222676) (lf 127557845188696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1810589) (lf 3449251)) (node (node (lf 14161436819) (lf 864785691555921964) (lf 14161436819) (lf 14161436819)) (lf 4362575901) (lf 7584161895) (lf 1080987063388209219)) (node (node (lf 121506572181645) (lf 1080969471202066496) (lf 121506572181645) (lf 121506572181645)) (lf 5973286981) (lf 16443662517) (lf 79170474967056))) (node (node (node (lf 7231862348606289805445) (lf 7895963154052764991516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 101166210285606) (lf 3154485291) (lf 3154485291)) (lf 1777753) (lf 3375425)) (node (node (lf 774698310208405636) (lf 810734799982854174) (lf 774698310208405636) (lf 774698310208405636)) (lf 9002857885867424645268) (lf 15101305049) (lf 963877532305375248)) (node (node (lf 810733705035423890) (lf 8855446056262632734764) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226783) (lf 1080992019110232232) (lf 7084252365015470014480)) (node (node (lf 999903581552427150) (lf 1008923970718318668) (lf 999903581552427150) (lf 999903581552427150)) (lf 1044953874296258696) (lf 1941725) (lf 8855139800492854706200))) (node (node (node (lf 7305658333200028598407) (lf 8855220867485170778140) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 108864805060676) (lf 846771849111306380) (lf 846771849111306380)) (lf 5973286937) (lf 3375445)) (node (node (lf 9731956871) (lf 963857187447930910) (lf 9731956871) (lf 9731956871)) (lf 466985) (lf 7852597349) (lf 86867056287774)) (node (node (lf 711652314142883974) (lf 1080959575597416494) (lf 711652314142883974) (lf 711652314142883974)) (lf 1663171) (lf 132507057823917) (lf 7379454313390888255504)) (node (node (lf 95119098552453) (lf 127552476479496) (lf 95119098552453) (lf 95119098552453)) (lf 16040845455) (lf 3482023) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335429) (lf 900803493458673688) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 107761669537806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7718232147) (lf 3473695)) (node (node (lf 110512261243017) (lf 1080949679992700956) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 101166210285606) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827019) (lf 3195235)) (node (node (lf 79724123619464) (lf 8855446054063609479208) (lf 79724123619464) (lf 79724123619464)) (lf 499755) (lf 6912794663) (lf 109956263641155)) (node (node (lf 972861642219094152) (lf 8855446060660679245876) (lf 972861642219094152) (lf 972861642219094152)) (lf 15503909063) (lf 16175194349) (lf 810727103401459728))) (node (node (node (lf 4630683653) (lf 6420178592157042720796) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 1228822) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748167) (lf 3522869)) (node (node (lf 42334217707533) (lf 7084324430306089467934) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 7305793459875714990136) (lf 134702322573477) (lf 134702322573477)) (lf 6510338079) (lf 3416479)) (node (node (lf 46731190542357) (lf 900814488574951468) (lf 46731190542357) (lf 46731190542357)) (lf 12953559221) (lf 7047028777) (lf 6346364587667236257808)) (node (node (lf 120958896808076) (lf 109956800544840) (lf 120958896808076) (lf 120958896808076)) (lf 7047159881) (lf 1982678) (lf 1008885487811330064))) (node (node (node (lf 4764917767) (lf 7084324429206577840156) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 1605700) (lf 11745452171) (lf 11745452171)) (lf 6510288983) (lf 3506497)) (node (node (lf 1171471) (lf 864777994974527518) (lf 1171471) (lf 1171471)) (lf 170428060811302) (lf 1892581) (lf 83567984533528)) (node (node (lf 1237015) (lf 864786791067549742) (lf 1237015) (lf 1237015)) (lf 175926223011896) (lf 16040960235) (lf 8264843985735028801552)) (node (node (lf 417827) (lf 8855446079352376918102) (lf 417827) (lf 417827)) (lf 1663115) (lf 3129438) (lf 711652309108768792))) (node (node (node (lf 79791760533807327459983364) (lf 7896017197248293535772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 130855037943876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709622395033) (lf 3539285)) (node (node (lf 96217938911371) (lf 8855446048566051340318) (lf 96217938911371) (lf 96217938911371)) (lf 4362543157) (lf 6778560549) (lf 107213658619944)) (node (node (lf 963857191810515078) (lf 864790089602433076) (lf 963857191810515078) (lf 963857191810515078)) (lf 46734412128261) (lf 1957999) (lf 8855193839290336739344)) (node (node (lf 125906229502117) (lf 7969876220142187741192) (lf 125906229502117) (lf 125906229502117)) (lf 130856783528078) (lf 3162383) (lf 7084333434206809341976)))) (node (node (node (node (lf 1335431) (lf 8855337958876459368472) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 8560181040999756775438) (lf 57727112241189) (lf 57727112241189)) (lf 64327403610133) (lf 3326247)) (node (node (lf 7379454317793767399558) (lf 8265105201110486532124) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 942131) (lf 107764488110136) (lf 942131) (lf 942131)) (lf 6510321749) (lf 3457387)) (node (node (lf 1543675923) (lf 7895990184446622285868) (lf 1543675923) (lf 1543675923)) (lf 1548467) (lf 15638257831) (lf 5637767235)) (node (node (lf 972878684850651272) (lf 8265042170506912530496) (lf 972878684850651272) (lf 972878684850651272)) (lf 1646665) (lf 2007283) (lf 864770298393133072))) (node (node (node (lf 11074084997) (lf 711654508132024348) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 8560172038198548529174) (lf 128105521160329) (lf 128105521160329)) (lf 119311441649815) (lf 3506487)) (node (node (lf 95117487743115) (lf 8264916051025648255006) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 8560262135479863541828) (lf 134702591025317) (lf 134702591025317)) (lf 15101321431) (lf 3441023)) (node (node (lf 99516071190675) (lf 94563637755948) (lf 99516071190675) (lf 99516071190675)) (lf 12685058221) (lf 128108608430249) (lf 7379382255796850196496)) (node (node (lf 1288081172555022350) (lf 963880277192114248) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 128107668906183) (lf 7852466233) (lf 6346382606463792283672))) (node (node (node (lf 11208302727) (lf 7895981168451274506268) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1933420) (lf 59926403915789) (lf 59926403915789)) (lf 6510288981) (lf 3162439)) (node (node (lf 9961448974183116652550) (lf 8855301933377975222302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4362543157) (lf 1925351) (lf 85767007789084)) (node (node (lf 84023517438318590189256710) (lf 900815588086579246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953575609) (lf 1071986469458493610) (lf 7084261372214724771856)) (node (node (lf 1466531) (lf 91268592222216) (lf 1466531) (lf 1466531)) (lf 7315496973) (lf 1974465) (lf 8855148807692109463576))) (node (node (node (lf 92919001325703) (lf 864776895462899740) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810471) (lf 130855172161606) (lf 61026049810471) (lf 61026049810471)) (lf 123159866572952) (lf 3359067)) (node (node (lf 10671480967) (lf 7084360464600666636328) (lf 10671480967) (lf 10671480967)) (lf 4362543129) (lf 15638241445) (lf 1080958476085649452)) (node (node (lf 84628054252196339615170568) (lf 900818886621462580) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 125357748953282) (lf 13503521126143666995246) (lf 7379472327789397770256)) (node (node (lf 8412526037914533249156) (lf 78074720927756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7583932489) (lf 3375385) (lf 7895990173451506008088)))) (node (node (node (node (lf 1597579) (lf 963853888913047576) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 1212436) (lf 31338833158153) (lf 31338833158153)) (lf 102762974726248130400632852) (lf 3440941)) (node (node (lf 11476770955) (lf 6420223629252828135454) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 129754720993336) (lf 1482805) (lf 1482805)) (lf 6241820701) (lf 3195253)) (node (node (lf 12013707411) (lf 810742496027377708) (lf 12013707411) (lf 12013707411)) (lf 1466539) (lf 1892551) (lf 117653516222531)) (node (node (lf 1279072875734867988) (lf 1008911876090331200) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 5973286983) (lf 16309182643) (lf 900799095412162576))) (node (node (node (lf 13221601413) (lf 8855148809891132719132) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 108862657576996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14430134423) (lf 3473723)) (node (node (lf 95118293082253) (lf 8264925058224903012382) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759972) (lf 14967038111) (lf 878287698908119056)) (node (node (lf 99516071190661) (lf 963864884029325356) (lf 99516071190661) (lf 99516071190661)) (lf 1548461) (lf 132506789159081) (lf 8855121781696298680336)) (node (node (lf 104464276177038) (lf 8855401035659521736776) (lf 104464276177038) (lf 104464276177038)) (lf 1044953874296258756) (lf 206715166064696) (lf 702645109854011416))) (node (node (node (lf 13355835527) (lf 783712102170083356) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 118759604551736) (lf 95119232770189) (lf 95119232770189)) (lf 5973385241) (lf 3440973)) (node (node (lf 96216999387275) (lf 8855337962174994251806) (lf 96216999387275) (lf 96216999387275)) (lf 4362543145) (lf 1990891) (lf 1008913529384468508)) (node (node (lf 118208171548823) (lf 963865983540887598) (lf 118208171548823) (lf 118208171548823)) (lf 614467) (lf 16175177963) (lf 8264852992934283558928)) (node (node (lf 88255274378863047984037892) (lf 108860778528776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729743) (lf 3187075) (lf 756688305382555672))) (node (node (node (lf 92918464454789) (lf 8855301932278463594524) (lf 92918464454789) (lf 92918464454789)) (node (lf 1360147563759878158) (lf 129757942218856) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 778323) (lf 3318163)) (node (node (lf 1187857) (lf 7896071247040891846696) (lf 1187857) (lf 1187857)) (lf 101716973658265) (lf 16443547813) (lf 1080962874132160564)) (node (node (lf 101715094462601) (lf 8855337974269622157364) (lf 101715094462601) (lf 101715094462601)) (lf 125357547602052) (lf 16040943791) (lf 8855211853688846254096)) (node (node (lf 88859811084653856798556166) (lf 107761535320076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7583932433) (lf 3391773) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 1106053) (lf 864774696976515096) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487970) (lf 101164465455116) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1513271052548505616) (lf 3359007)) (node (node (lf 92919001391241) (lf 85767544733724) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664260774) (lf 7305793448880598712356) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810643) (lf 3514795)) (node (node (lf 79724190736521) (lf 1008898681950797864) (lf 79724190736521) (lf 79724190736521)) (lf 105565532782744) (lf 7047274567) (lf 1008911876090257472)) (node (node (lf 119309428007061) (lf 1080962874132299828) (lf 119309428007061) (lf 119309428007061)) (lf 15503794375) (lf 7584211049) (lf 8264925050528321617936))) (node (node (node (lf 1409392645) (lf 8855446045267516456984) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 7305793440084505690132) (lf 101716168335525) (lf 101716168335525)) (lf 12617996333166656897094) (lf 3391797)) (node (node (lf 1155085) (lf 7895963155152276619294) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 130856380121176) (lf 101716973740197) (lf 101716973740197)) (lf 1826911) (lf 3539321)) (node (node (lf 945853788350218387) (lf 864785692092792876) (lf 945853788350218387) (lf 945853788350218387)) (lf 4094074925) (lf 7047258153) (lf 5756068777307456864272)) (node (node (lf 103364630315148) (lf 8265105220901695832128) (lf 103364630315148) (lf 103364630315148)) (lf 7047028805) (lf 16443547829) (lf 1008885487811264528))) (node (node (node (lf 2617319431) (lf 8264898035527627112476) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 118758396592166) (lf 11745468587) (lf 11745468587)) (lf 53332287348821) (lf 3408193)) (node (node (lf 774704907479523466) (lf 8264952079822667284510) (lf 774704907479523466) (lf 774704907479523466)) (lf 3825623079) (lf 123709958095064) (lf 1008885487811190800)) (node (node (lf 810731505810817156) (lf 810743596075876398) (lf 810731505810817156) (lf 810731505810817156)) (lf 105565935485086) (lf 1080992018976014504) (lf 7379400270195359711248)) (node (node (lf 303139) (lf 1080981565829988428) (lf 303139) (lf 303139)) (lf 1044953874296242312) (lf 134156258083004) (lf 6346391613663047041048))) (node (node (node (lf 1122313) (lf 7379508363183486566428) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 118760409858116) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 123709622509769) (lf 3391829)) (node (node (lf 96217938927759) (lf 1008893184392724510) (lf 96217938927759) (lf 96217938927759)) (lf 466969) (lf 7047258181) (lf 1008893184392585246)) (node (node (lf 963857191877664914) (lf 8265105211006091182126) (lf 963857191877664914) (lf 963857191877664914)) (lf 1728707) (lf 16175177901) (lf 756683907336044560)) (node (node (lf 125905692598437) (lf 7231952413996934955016) (lf 125905692598437) (lf 125905692598437)) (lf 130856783528134) (lf 3514795) (lf 774702703892070424)))) (node (node (node (node (lf 1597573) (lf 900803493995544600) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 118756785979406) (lf 1384489) (lf 1384489)) (lf 16309215443) (lf 3490079)) (node (node (lf 6198790635083801870468) (lf 963856087936303132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 107763280150566) (lf 1466419) (lf 1466419)) (lf 1728715) (lf 3309923)) (node (node (lf 9731948684) (lf 7379481350381815316524) (lf 9731948684) (lf 9731948684)) (lf 417835) (lf 16040927463) (lf 109962102210632)) (node (node (lf 972878684850667668) (lf 900825483691229248) (lf 972878684850667668) (lf 972878684850667668)) (lf 14430036103) (lf 16175194345) (lf 8264952072126085890064))) (node (node (node (lf 4630814725) (lf 6641539521041959993372) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 101165136543766) (lf 101716168319113) (lf 101716168319113)) (lf 122610110881991) (lf 3359031)) (node (node (lf 24740957888517) (lf 7379472335485979164702) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573461) (lf 8560172056890246201400) (lf 134702322573461) (lf 134702322573461)) (lf 778327) (lf 3359103)) (node (node (lf 46732801155093) (lf 900814489111822380) (lf 46732801155093) (lf 46732801155093)) (lf 12953559213) (lf 108807456308923179341512744) (lf 6420151563962208682000)) (node (node (lf 990895282651824268) (lf 963880277192048712) (lf 990895282651824268) (lf 990895282651824268)) (lf 5973286921) (lf 1884374) (lf 1080943082922999824))) (node (node (node (lf 4765048839) (lf 7379472334386467536924) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 1622086) (lf 15772016811) (lf 15772016811)) (lf 5973401673) (lf 3522881)) (node (node (lf 25839664226311) (lf 864777995511398430) (lf 25839664226311) (lf 25839664226311)) (lf 170428060811286) (lf 1925349) (lf 83568521404440)) (node (node (lf 2080579607) (lf 864786791604420654) (lf 2080579607) (lf 2080579607)) (lf 175926223011896) (lf 15906726059) (lf 8855139796094808195088)) (node (node (lf 1351843) (lf 76974940848136) (lf 1351843) (lf 1351843)) (lf 5167996997) (lf 25636487262) (lf 711652309645639704))) (node (node (node (lf 84122371432583) (lf 8264952078723155656732) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 118760544075846) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 123159866687688) (lf 3359063)) (node (node (lf 10671480971) (lf 774711499985092648) (lf 10671480971) (lf 10671480971)) (lf 3825639465) (lf 15906709733) (lf 92369916166184)) (node (node (lf 1253401) (lf 7896071253637961613364) (lf 1253401) (lf 1253401)) (lf 97926681079912863791333380) (lf 7584210991) (lf 6420241635954756255760)) (node (node (lf 6641602578041397330052) (lf 8560172030501967134728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 130856783495310) (lf 3244303) (lf 7379481339386699038744)))) (node (node (node (node (lf 1597575) (lf 83568521478168) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 82473304375316) (lf 31338833174537) (lf 31338833174537)) (lf 64327135043605) (lf 3457321)) (node (node (lf 7379454317793767399556) (lf 8855401011470265925660) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12148170899) (lf 108863999754296) (lf 12148170899) (lf 12148170899)) (lf 6510321741) (lf 3342703)) (node (node (lf 3422740499) (lf 8264925065921484406828) (lf 3422740499) (lf 3422740499)) (lf 1548459) (lf 1958119) (lf 117653516156995)) (node (node (lf 1286173) (lf 8855337980866691924032) (lf 1286173) (lf 1286173)) (lf 4899528773) (lf 16443662547) (lf 864770298930003984))) (node (node (node (lf 13221568645) (lf 711654508668895260) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 8560181045397803286550) (lf 828755251310133384) (lf 828755251310133384)) (lf 14564384919) (lf 3359035)) (node (node (lf 95118293049483) (lf 7379481342685233922078) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 9003056050843736145988) (lf 134702591025301) (lf 134702591025301)) (lf 1843423) (lf 3473791)) (node (node (lf 99516339626131) (lf 963864884029259820) (lf 99516339626131) (lf 99516339626131)) (lf 12685058205) (lf 132506789388489) (lf 684626313297985552)) (node (node (lf 157236471259158) (lf 1008916274136907848) (lf 157236471259158) (lf 157236471259158)) (lf 119310502125705) (lf 7047159865) (lf 6420169582758764707864))) (node (node (node (lf 13355786375) (lf 8264916049926136627228) (lf 13355786375) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 1949806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332287332377) (lf 3211591)) (node (node (lf 9961448981879765196810) (lf 900806791993557022) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 3825639465) (lf 1990887) (lf 85767544659996)) (node (node (lf 87421443301523) (lf 900815588623450158) (lf 87421443301523) (lf 87421443301523)) (lf 106115624304824) (lf 1941613) (lf 7379409277394614468624)) (node (node (lf 1351717) (lf 1114120) (lf 1351717) (lf 1351717)) (lf 59928551661581) (lf 1843393) (lf 6641584554839210524696))) (node (node (node (lf 110511187370119) (lf 864776895999770652) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 127557845188696) (lf 61026049777679) (lf 61026049777679)) (lf 778333) (lf 3391835)) (node (node (lf 11745222791) (lf 8264952085320225423400) (lf 11745222791) (lf 11745222791)) (lf 3825541145) (lf 15906676933) (lf 900815587818102830)) (node (node (lf 10330573028832560971784) (lf 900818887158333492) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 109964384813188) (lf 16175194347) (lf 774698305845559312)) (node (node (lf 8412526040113556504708) (lf 82472767504396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5167980561) (lf 3424537) (lf 8264925054926368129048)))) (node (node (node (node (lf 1597587) (lf 1008889885857841176) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 101165002326036) (lf 57728185999397) (lf 57728185999397)) (lf 102762974708232082422267924) (lf 3457325)) (node (node (lf 13624254603) (lf 7084306415907579953182) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 108864805060676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241755165) (lf 3252619)) (node (node (lf 14161191059) (lf 810742496564248620) (lf 14161191059) (lf 14161191059)) (lf 104466222563498) (lf 1892519) (lf 123151745450051)) (node (node (lf 1279072875734867980) (lf 1080969471202000960) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 7047028807) (lf 2007157) (lf 900799095949033488))) (node (node (node (lf 11074183301) (lf 7379454319987958022172) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 127554355527716) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 122609976533143) (lf 3506491)) (node (node (lf 95118293049477) (lf 7084360459103108497438) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424759956) (lf 1826975) (lf 878307490117713936)) (node (node (lf 99516339626117) (lf 1008900880974118956) (lf 99516339626117) (lf 99516339626117)) (lf 1548445) (lf 1080992019110461640) (lf 5829873768000938803216)) (node (node (lf 122056462221454) (lf 8855446071655795523656) (lf 122056462221454) (lf 122056462221454)) (lf 972888033719779464) (lf 1693417238545760312) (lf 702645110390882328))) (node (node (node (lf 11208417415) (lf 783712102706954268) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 127555697705016) (lf 130303739125925) (lf 130303739125925)) (lf 6510288969) (lf 3457357)) (node (node (lf 9731956875) (lf 86867056361502) (lf 9731956875) (lf 9731956875)) (lf 4362543129) (lf 1990851) (lf 1080949679992627228)) (node (node (lf 118207768879239) (lf 1008901980485681198) (lf 118207768879239) (lf 118207768879239)) (lf 680003) (lf 132507057873069) (lf 8855148803294062952464)) (node (node (lf 88255274414891845003001860) (lf 127552476479496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 16040681615) (lf 3227907) (lf 8264898033328603856920))) (node (node (node (lf 110510650499205) (lf 900805692481929244) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 134155988795496) (lf 131403384971407) (lf 131403384971407)) (lf 778315) (lf 3375457)) (node (node (lf 1140973581) (lf 8265006128515753967656) (lf 1140973581) (lf 1140973581)) (lf 106115288604825) (lf 15369543845) (lf 900825483422728227)) (node (node (lf 119307280507017) (lf 98961684267060) (lf 119307280507017) (lf 119307280507017)) (lf 12027736550504451858498) (lf 16040911023) (lf 7084333429808762830864)) (node (node (lf 96218610196615) (lf 118756651761676) (lf 96218610196615) (lf 96218610196615)) (lf 7584096329) (lf 3440925) (lf 8264952076524132401176))))) (node (node (node (node (node (lf 1138821) (lf 8265006119719660945432) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 127552744914956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167571) (lf 3408159)) (node (node (lf 110511187435657) (lf 963856087936237596) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 8560172045895129923620) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810635) (lf 3539297)) (node (node (lf 79724123619464) (lf 1080956277062467624) (lf 79724123619464) (lf 79724123619464)) (lf 864792845361676440) (lf 7047274535) (lf 1008913531800387648)) (node (node (lf 119309428007049) (lf 8265105214304626065460) (lf 119309428007049) (lf 119309428007049)) (lf 13490512007) (lf 7584194665) (lf 7084360451406527102992))) (node (node (node (lf 4630618117) (lf 6198817663272125448220) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 8560172037099036901396) (lf 92919941079177) (lf 92919941079177)) (lf 12617996333166656897046) (lf 3424565)) (node (node (lf 24740957921293) (lf 8264898036627138740254) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 129757942218856) (lf 101716973740181) (lf 101716973740181)) (lf 6510338135) (lf 3187075)) (node (node (lf 1220629) (lf 7896071249239915102252) (lf 1220629) (lf 1220629)) (lf 4094074909) (lf 7584161865) (lf 5829855753602429288464)) (node (node (lf 120956816359564) (lf 8855401031261475225664) (lf 120956816359564) (lf 120956816359564)) (lf 4899512329) (lf 134706416615604) (lf 1080943082922934288))) (node (node (node (lf 1543626759) (lf 6420241642551826022428) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 127554489745446) (lf 11611234443) (lf 11611234443)) (lf 5973401685) (lf 3440961)) (node (node (lf 774704907278172292) (lf 8855247890182446678046) (lf 774704907278172292) (lf 774704907278172292)) (lf 3825623063) (lf 843877) (lf 756694357796782104)) (node (node (lf 810733704834072708) (lf 8264952088618760306734) (lf 810733704834072708) (lf 810733704834072708)) (lf 1581121) (lf 7449976939) (lf 702640711807500304)) (node (node (lf 319523) (lf 1080987063388209228) (lf 319523) (lf 319523)) (lf 1663051) (lf 25636487262) (lf 7084261376612771282968))) (node (node (node (lf 22541666230281) (lf 810733699934355484) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 127556503011396) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709622509721) (lf 3424597)) (node (node (lf 10671497359) (lf 1080950779504394270) (lf 10671497359) (lf 10671497359)) (lf 35737953542185) (lf 7315693605) (lf 1080950779504255006)) (node (node (lf 963853893275631750) (lf 8855446057362144362542) (lf 963853893275631750) (lf 963853893275631750)) (lf 46734412161093) (lf 15906676909) (lf 756683907872915472)) (node (node (lf 99517145063557) (lf 7305739390291907379208) (lf 99517145063557) (lf 99517145063557)) (lf 122059348295822) (lf 3547567) (lf 8264916047727113371672)))) (node (node (node (node (lf 1138823) (lf 7896107267041817853976) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 7305793436785970806798) (lf 31338833174565) (lf 31338833174565)) (lf 14430134419) (lf 3178789)) (node (node (lf 7379382255801213173892) (lf 1008892084881096732) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 434227) (lf 118758396592166) (lf 434227) (lf 434227)) (lf 122060556353738) (lf 3211625)) (node (node (lf 9731948680) (lf 783720898263105580) (lf 9731948680) (lf 9731948680)) (lf 172627352502314) (lf 1908967) (lf 1080973869248479299)) (node (node (lf 7969822186296669536392) (lf 900825484228100160) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 15503777927) (lf 16175177961) (lf 8855247882485865283600))) (node (node (node (lf 9463472261) (lf 7084261378811794538524) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 107762206408726) (lf 128105521160357) (lf 128105521160357)) (lf 14967054551) (lf 3408183)) (node (node (lf 42334217805837) (lf 774706002426953758) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 8560181064089500958776) (lf 103916265447589) (lf 103916265447589)) (lf 6376054815) (lf 3383707)) (node (node (lf 46732801187861) (lf 7896107278036934131756) (lf 46732801187861) (lf 46732801187861)) (lf 12953559197) (lf 132506789404873) (lf 6641512492847125954576)) (node (node (lf 1302559) (lf 1008916274136842312) (lf 1302559) (lf 1302559)) (lf 7047028745) (lf 7852597337) (lf 8855446040869469945872))) (node (node (node (lf 9597689991) (lf 774704902915325980) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1769560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973401625) (lf 3547567)) (node (node (lf 25840603766799) (lf 7896071241543333707806) (lf 25840603766799) (lf 25840603766799)) (lf 170428060712982) (lf 1990885) (lf 1008889885857701912)) (node (node (lf 5838675991) (lf 7896071250339426730030) (lf 5838675991) (lf 5838675991)) (lf 21475369020) (lf 16040943819) (lf 6198817656675055681552)) (node (node (lf 1368227) (lf 76974940848136) (lf 1368227) (lf 1368227)) (lf 7315497029) (lf 25636487262) (lf 7895918115857467949080))) (node (node (node (lf 92918464454791) (lf 8855247889082935050268) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 127556637229126) (lf 1433647) (lf 1433647)) (lf 123159866687640) (lf 3424599)) (node (node (lf 11745222795) (lf 8264916056523206393896) (lf 11745222795) (lf 11745222795)) (lf 3825639449) (lf 16443580645) (lf 94563100811308)) (node (node (lf 13745439023113) (lf 8265006135112823734324) (lf 13745439023113) (lf 13745439023113)) (lf 97926681115941660810297348) (lf 7449960495) (lf 6641602564839673528336)) (node (node (lf 8412526040113757855906) (lf 8560262102494514708488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1071978770662473870) (lf 3457297) (lf 783709903146827800)))) (node (node (node (node (lf 1204363) (lf 1008889885857775640) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 90169885884436) (lf 57728185999399) (lf 57728185999399)) (lf 102762974726248130400632900) (lf 3375405)) (node (node (lf 1006739467) (lf 8855446047466539712540) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 118759604551736) (lf 16308936883) (lf 16308936883)) (lf 6510321693) (lf 3457393)) (node (node (lf 5570224147) (lf 7084360466799689891884) (lf 5570224147) (lf 5570224147)) (lf 1564851) (lf 16040911047) (lf 123151745384515)) (node (node (lf 1279055281468375052) (lf 105558754033728) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 57729259987013) (lf 16443662515) (lf 8265006115321614434320))) (node (node (node (lf 10000375941) (lf 7895918118056491204636) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 91270471270436) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14430134471) (lf 3391803)) (node (node (lf 86321394720901) (lf 783713201681711134) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322458773) (lf 9003056051943247773766) (lf 134702322458773) (lf 134702322458773)) (lf 15101321375) (lf 3506559)) (node (node (lf 86321931657349) (lf 1008900880974053420) (lf 86321931657349) (lf 86321931657349)) (lf 1548469) (lf 132506789388457) (lf 684626313834856464)) (node (node (lf 157236471259150) (lf 1080973869248577608) (lf 157236471259150) (lf 157236471259150)) (lf 128106595147913) (lf 206715971502136) (lf 7084252369413516525592))) (node (node (node (lf 10134610055) (lf 8855211860285916020764) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1998964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5973385289) (lf 3342663)) (node (node (lf 9961448981879765196806) (lf 900806792530427934) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 3825639449) (lf 1892547) (lf 1008895937198424092)) (node (node (lf 118207768879251) (lf 8265042160611307880494) (lf 118207768879251) (lf 118207768879251)) (lf 565315) (lf 62129722466349) (lf 711647911062257680)) (node (node (lf 29140078370853) (lf 101164197019656) (lf 29140078370853) (lf 29140078370853)) (lf 100344827939107644646129676) (lf 16175079617) (lf 7084306412609045069848))) (node (node (node (lf 110512261111943) (lf 7896071240443822080028) (lf 110512261111943) (lf 110512261111943)) (node (lf 1360112928808026126) (lf 129756868477016) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 761939) (lf 3440987)) (node (node (lf 11745353871) (lf 864783492532666408) (lf 11745353871) (lf 11745353871)) (lf 106115288703145) (lf 15906676901) (lf 1008901980485607470)) (node (node (lf 84122774184073) (lf 7896107282434980642868) (lf 84122774184073) (lf 84122774184073)) (lf 1026930679425286276) (lf 16175194343) (lf 774698306382430224)) (node (node (lf 1368103) (lf 1146892) (lf 1368103) (lf 1368103)) (lf 7584096333) (lf 3490073) (lf 8855220865286147522584)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080947480969510936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 107762072190996) (lf 57728185999369) (lf 57728185999369)) (lf 102762974726246480931749908) (lf 3359023)) (node (node (lf 11476787339) (lf 7379454321087469649950) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 129755526299716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1843421) (lf 3408249)) (node (node (lf 12013723795) (lf 8264952087519248678956) (lf 12013723795) (lf 12013723795)) (lf 4362575925) (lf 15503777959) (lf 131948912214083)) (node (node (lf 10478164998020038557708) (lf 963875879145603136) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4899528713) (lf 7852433461) (lf 8265042144118633463824))) (node (node (node (lf 13221666949) (lf 756690504405811228) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 129753378816036) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14430036119) (lf 3522875)) (node (node (lf 6346382602072256233604) (lf 7379508364282998194206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 9002839869819446395028) (lf 1843297) (lf 900799095143686160)) (node (node (lf 6641530511650192507012) (lf 1080958476085788716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953575599) (lf 1080992019110461608) (lf 6346382602065745772560)) (node (node (lf 122058542669974) (lf 123151745450060) (lf 122058542669974) (lf 122058542669974)) (lf 1044945627757707400) (lf 2007277) (lf 7895909108658213191704))) (node (node (node (lf 13355901063) (lf 7895990175650529263644) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 130854232637496) (lf 130303739125901) (lf 130303739125901)) (lf 53332287234073) (lf 3178833)) (node (node (lf 87420906365063) (lf 1008893184392658974) (lf 87420906365063) (lf 87420906365063)) (lf 532537) (lf 1990819) (lf 756694358199435294)) (node (node (lf 118208171532435) (lf 963865983540953134) (lf 118208171532435) (lf 118208171532435)) (lf 1614019) (lf 15906726061) (lf 6420223621556246741008)) (node (node (lf 88255274414894044026257412) (lf 101164197019656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14966907023) (lf 3293443) (lf 8855193843688383250456))) (node (node (node (lf 92919001325701) (lf 900805693018800156) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458746023) (lf 91270471270436) (lf 131404458746023) (lf 131404458746023)) (lf 680011) (lf 3408225)) (node (node (lf 1140973577) (lf 900812289551695912) (lf 1140973577) (lf 1140973577)) (lf 105565532881064) (lf 9003074085041038983332) (lf 900825483422752832)) (node (node (lf 119309428007063) (lf 1008905279020564532) (lf 119309428007063) (lf 119309428007063)) (lf 12027736542807803314182) (lf 1080995317913796782) (lf 7379481334988652527632)) (node (node (lf 127005338443943) (lf 129751768203276) (lf 127005338443943) (lf 127005338443943)) (lf 6510157841) (lf 3473693) (lf 8855247886883911794712))))))
set_option maxRecDepth 524288 in
private def p21543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154327437f897a06f21b6c37f06d91a66581868c8d071a0c54483a5150900ae34684e500561a3c328836e8d27112c230880e8d1b139429645178a2e0e42342c3d116891a0e1ce8395150d071e0e38b5286f313d41bc467b891212341f346578162007a309c4a1034d071e32b8613038d19e6541821714fd19d628c82068a3f147c1c8464f8a220e422e3caeb174516d628e85a88a8b00245b243818a8a16d209fc11b027d076625685c6838b07140ec41df838a077a0eec1c503b907ee1ac8380838f071c0fd46038c9e180a31ec6850c7919ce34286828cd31a1433445f78d0a17da2efc67b0bbd152634c85488cbb1a6432e46158d3218522f7c6990bdd189e35186268c771aac31d45dd8d56177232cc6ab0cb1120635784808c5b1abc31645498d261522264c68d0991120633984808c7b19e4240463b8cea1202187c63d061d18e631c830e8c6f18ec18745dd8c6e0c3a001c5dd0005177e2ef80028417073c1054b53809a2d4a599c35f16652bf619f8afc964f0d7c5934b2d86be2cb2127c1d1049d081e0e78206840b073c10241f5839a07d20f9c1cd03e507be0e681ee83e307340f84203839e080a1bac35f06e90e461b083908533074c14c441186ca10420f6c1cd03d918ae030862a96470d7c591426d82aa007a133c267062a09b25d7c48707d52eb62bc8590970f0ed41b08431170d2eae01a83ba9753120c24383e686ef13d41bb46018c020c3c342863c8c830a6c0a246138c82184a5d3c1cf0a3a081258ec1cf163919963558664974b2bd41a44ba39682123c09084109743071c13a81fa86df0d5c1b74b9780ba2dba33bc0ef003d19be21284810cde1a8c33b46a78b2613e45cb4635830218d21f6c3df091d0fa61f4848b07d917ae35385ea8d2b060c31ac031012115ce2b986130c821a52263c6af0c6a0c3a1bfc4c706fd2e7e0c18031011d05a60e78168973b13bc2c68b4a86f30d7c1bc4b9b8a1e14fa1bbc35f00760dda5cccb6b16e12cae1b0850f07662caa354c49f16851a2e354868b099108260e78208972f0ad42d34b95802e031a5c9c0a5022110f621e848e972303a40874b8f8342051a5c6c5150d2e2e2e26d857e971311cc1c1846e95b30d7c56c45e98cf617a25c3c51b00aa0e4234ec02f020a16b22f6c69d0bd90b0e004800502c50afe1618313057d2e1625485cb161b2b340da416980c22c320b2c169002205925c1c1cd007207b25c0c4ab1679187634c861c96ff0fb41f280a101f12df62a5857e817f026405f4b7b896e07025bcc0ed003d082e1a1820a96ef132c266c4cd0afd2b5656a827a96eb02ac444413f855a04fa5b9c11902892dc604c80f88b5b026406145ab8b5613542d64aef95de123a592c35f16492dbe0e7851d04152db6241848707c90dee1af837a96d712f40df463f8d720c3c327863e96d30b345b3c6b30c631a8c3184b6586be133c1bd4b6386be13e41bd4b6184ca09b412380c0961f0d0c5874b5f896e13125aec09901811a6e32a86a90d352d6e0e88247003d2d6619f835496af038c0874b55802613825a9c50b06ff0d641bf437386be0dca5a8c1cf0a3213825a7c04f167d1ab635686af0cc52d3612282828ccf1a8c3334b4b8a1a14fa350c323069917862f086a086db0d5c1b6437d86b20df2329c6a70ca52d2651c8a51042629020edc1c503b52d1e0e7851909c200541044b4586ae13941d2836c968712d42624b418b2a123a59fc245013e03e2064c11902810316062800701912cf659c84c0967705340da4b39869e2cde34186850c952cd62138149961618220a1c1430012052204ac1cd006613ec159822d03e5024e04a800501252cce01f8374887710ec2474b318b9a2cbe565867c8beb1a8c2fa4b2d89e20dca595c43107212ca608c8166964f13d41b94b2589ea0dea591c4fd00820dda308c6a90c211f5616987d49643046c18e4b1383c6007a302cb130c092c7e2b58288963b14741044b1b839e082a58cc11f02c52c5e2508ac0962b03dc1444b138d5e19f2588c2fd15f92c3e25e80f7038118ae0e7851f0415179e2f3862a8ca31aa43284b0d8a3e0822336c6af0cd9186635586188ce31a143384b0b8bc219ba319c6710d0a18ca584c32f03552c1e1968af6960b189c35185fc95ff128c57f4b038ca21aa43474b018a522aa257fc33d035529e629481d71505278e294806713c5298635686af0c4516ce12282848b63143c29e45af899616a22a2c5450b5e16c452d454594ba16cc53a45438a86132c2a245b594c229e42da8a7c8d2f14542d445e38bc61a5a57ec32d06a92bee17e8354958f0be45634af983a2074c18e4af7848a09a257ac6450bf71aac2fd4af386022922578c1e10666098a577c121037d2bb632286258d561892575c36306ca123a574c2d915cf0a3c1504ae5888e101c20d4ae3880e109a570c2a515bf0914199831c95bb0cd409c81a895b706ac0d3833502892b6627c837895af2b0c1a846898d720d2c326c5e70c99176e2ed868909912b562e686b50c431a64310461f8d5e187a569c119003d2b463218acf8d5e1812566c6b70c1b1a143064acb8d5e1ab2564c2f7158f0cac1aa4ac586660992561c6ad0d5e190a560c33903552afe191834f014e192c0ce85e58bca180255ec4db099a0cf425181a90b8a04e42d34abb85ba0d4255cc3c907c9) (q (ReplayFast.packedGroup 6 0x27c1274cef83d2099a676c26519d70a9418e4ce98492154a673c33303c232e41604b45968a07c401983c484d70c6c1354ce58aea15dc2704ce3866a06a2670c1e1047d337e25c83ea97f309141324479998e2fe2013c395004d0a2e23c828a83f70e940fd4cdd89f20dca65dc4a71975332e0708c7097c30c9c5f04bf386662fca349c45d0d2532a61948c908a2b14546544bcd86722f325cac4bd19952e3e27b8b94855b0ab45c74cb189f232c25a2c0411689147e030851e99b70d0463e41ff83fe16ca14fc29f04a9324624e8c9099b312741a68af519210dde591837704c5335e0d58c8f018533562568c5f1575334e190834899a3126c63b4ccf8962333656585ca996b127465a4ccb868603dc0e14cc989521302605c3391815331e05d8c44998b19f42604b35966a06d2661cacb0b91330618c831104c932fe25e8cbd81ce070265dc44515c532e618d831303c209925eec33317ba0aea65bc8710152263265ac0a9033932ce229898e861f090c1a4830f058a09da5cac03904c207d2105c20b037d2b6601b81a1172a2b625c7c11b171d19063088640996300fc1bd411980a204640bb8166838f01340e341db805a13ac0ed4b55802a2d520e3c50b038d1cbe658872f02561d02658c12f025a1c92657c4f5195b00ec1bd4cab825a0772654c54b0b1615fa653c38700c5326e2768c9a85870b0c5424ca5896206da476c253042223b2651cad10699328630e8648993f12c46078acd167532761b083e49937163c29f4c998f361d14057877297c712c45f146918d221a325a8c54b16a1325e0f4826292571dcc42680a9125532562558c789927144c1034c91815e067253fc38301ee29fa2a7c54f091d323e57f803718c132360af8161003d322e25484970c7532262d185a509c1321e2548c8598322cbc2604c8389aa132c2d34c8195fe128c19e81a9006e0dec5b185610b8931fe25d815b037931f625d815b037d31ee24b8c7698f306dc302c60509812e160a58b8498ef0ca4053819c98eb038c1c683e898e70294065810c98e301bc0874c6f880e112420d4c6189463182611c2eb184531b61908c2c88ff021408843cd89462b72145c47f079a1062143c28b06320a1a622c33518892d065a0841098d7119c6204c6982ba0642633c5cb17b22fb61758bec98cb128456e4c63925e26ec2ab89ac98c30cf40d44c5f9586172a62ec13118b7103c0924c598b3e312262bc33f15f506ce25881b298ab01641014c538486155c057825698a305a41f44c4f8ada313625885cc989704cc09d801e98930c940eb82ed0545311e1e580a2988b04e40d24c43867e2b1a5c5c4d5171531062508b42987f0a3c31f85ca987b07f41814c3b88a6203261cc599178d2c7e2dc8bd90b9506ce0a885cf159a06ca30dc0cb163d0966192828f05aa075c14e861b04b118e63188638986f18840fc8276853f0c3414f4c358ada1722619c5150afd30c627d84f70b8930be15084c70c4530b612182569847167c1908c23185719141a5461b8c4e186a611c6190c4a308a614c0e1021d309e2bc80e907d530960a58407088e109a611c257061a0a82608c5e70d49158e1e58c108abb158c2ae84e0984301e40884c1f895a172a60ec671084d306e5658c198952172a5fcc33901760694098813700da02145ad8bf88d5b101c223841b0d5a172a609c0b91825305e289853c982b15b42e64c138166007a608c0dd014519ae2f3866a981f12c42e54c0d8a5216ea605c4a1162e06a401b80b50262007a604c1f70595301e3188608980b14641024c038b962f642db4bff86722ffa301c6030cd5300632686a497ff12845e64bfd88a621fa5fcc0bb034a09a4131813717f12fee1318bf989ee07ca039c2fd00e606425fbc1e117e62fd62df826497e7078415d4bf196ce0b2a5f7c0bb15fd2fb62cf85b897d70e2c2704be983f20b2a5f3c28f03f20b2c31886b30b952f962338b428c6f0a3c0fc86370c4209e25e8c34317a12f8e2e58acd036d2f86094819a97bf0b045eec31b04c92f6e2dc8bd98bc21aca5ebc28f098d2f561928499015e2f4e097819e97a303945bd4bcf81ca0a22338c6710d6d2f3605d81aa979700f40f64bc989e607ba327c4a103550ede1db864e828f00dc0a381a3091d2b4e02b8ad2883f198c20f4bc782360a62140c0590501197e02c865e978b00e40f8464189d619025e1c4bb03812f0600281f2971f165c14c4ad9806e2e3a2a8c03b06e913f627e804106f510b62a8824e885710b4215848e951300fc56c422984522a221f6c3db07d92efe277853c977b04640df4bbb80a602425dcc4fb03e52ede1998af6976b055c0924bb389e607c25d8c33f159110f621c843c8cf3143433c4ba389fa07ca5b2c32d06aa0c641344b4589fa07c2542c05102f6023234cc03303d919d630881dc8c8300b432081dc8cc312fc2ec42818502146458d465f850219d20fdc69903f5101612f80d78a9a2a12013c02707a2035a1b6c4c10c7619fa06bc4050cc2197c328865306d90356244848d07d5000606b800101a92a262898208950f1544542c09b049d1ea622584530f512a0e1e78b448d0b194c5a941fb804e1a12069c14f03f5000e00180d294ff15e41f4480f868206ea357c295024919e62c6853c8bdb19e454040038bda000a355c4b703791a8e01a83748c9f) (ReplayFast.packedGroup 6 0xa1651b82f913c60a1458787dc850b28dc4f1833f048a33b42af85670ba62b7c12e8297050a2d2c5a38b48850b278c19f8245050a147468c49e393c623c42e98dd3921637462b68dcd971a2952580cd990bf1278e51b82f90ba6278c152cc050549278e51b8dcd05f20ccc6e78dd113c616fc12e80310522366a152c1f7040a33d467b851300ce2c041524dd1946e373417c8dcf13c607a401782669b9f275468480670fe9278e51b82f901f62a140468b6b0d150a963fa89e312cd097619982a504b937361a98a3795fa28da6cdc33303d2366a00ec00d003a05026e5c2e5171a297a580c8250ada2c0251bc3331b262e9c51b4da38a1e368c2d44dc9815206622f8c067029a0b8451685f113ad371e05a80a29b8b15e41434dc396f20dfa6adc8bb193e1fd22aec55d0aa7154c2704a37946e356c6d8c2e3149128de6d88be3146d2c362588b0d189936e61998db7192e02323eec8a7193e1f7212ec25d06391a2e6dc8dc30fea1a2c45d4db980a2015c6dc4dc39a121f7434588a69b7336e46848d5b141137060df8057038136fe199813d017a06926dec08d1b6e00c40d241df948228e45258a4d16a613ac32a861103bd36ee5208a0904ea29526dcc8f10fea019c4ea4b99973206ea6dbc02f011936d65bc81ba9b6714c42704b3f967e2dc41344db197c6229a6d7c38309720f926d6c31b04c536ae0fb820519ee144c10f8a509b5300bc0474d1b8972346a6d3c06705c2275a6c6c6b1183d291e00380f8946f363445d49d3904a35843e849d18822123a10dc4af183e0544586421593a2086c10a8a3693a3274c10789d0842f291c10b821513b9291e523821f13a53696478890b1ac2229a6d1c4cf0a7d368631685f89b1b07e46c645f1866601442f8808c9b0312f40df8d81038117c60f485f09b3f0b944034d9d8c620b3a6cdc02f04c536665658c349b2f091414185b3019615ac566cacd194936560f58bdc9b270d041aa4d8d85c6290a6c5c1e11b16362611f8d89046d362e0f085310b1e16a42c98bdc9b13014c5b74d758ad62c561228343162935862b68d4d159b2b346264d5f85e6292269ec56b0b91116622c817495c711245714d17829a0b3267cc14b037d31b62588b3a94af19ec220468b829a28aa2f8c031057115661a8834f06460ace16e87c085230c6c16040cd879a03320a9c8b31a9a245208ac245066e15942e282b304c9033608a86d702da295c16882fb1ac2190c3228acb0bf6345c2e58c0f08ea33e436c888910aa20e405580cd161e3632066c0ab0c862b2c3228c0f0b92307c30c862d04e607e46c4856f0ae2072c1488293059e03340a985f10d1615646364cf9996a31dc49b4a57822a1b5c07d834f0c8a03146af8855111202ac16f8a048db722cc66888e48daf0c8c19088548a4b0c8c6ba441585be0d32110cb79038104562ec8d9105a20cdc2b283510c8a17ec08a824504ca0ac415984fd14ae286c5258415111e0c8c67e411585f60b4419b816d0dae0d4432186450c92191c5678acb0c5a17ec30a85e11b1633e469e8c1f03f236246a68be90b920b3c066828d03960454149856f0ae2054c2f88221058216742db85250d161c5c65a86d884430b440ea80ff04411b5e16f813b0266049c1a886430c8a2b2c31685fb1b16307c60785cb08ea066c36d86d7112620e45bc8c7e9b170b7c1918d8b10c1364616f8a489adb35b444b4d8f8aca32e2139c62d1596131c13985c89b1b21841918d599ab206726c5c30906462fa44224d898c8a17ec3218d3f19f1361e0ad818c9b0b17e4668426b866609ac15c4d8383c2099a6c0c15516f135fe16f8350849b09342a94d1b9a3611026becca118d935ee1c183bc9af334cc6684d77866e2fda6bacd33196935ce2e08aeb191135c62ce85b69adf029c4fb4d5f8bf6357a6b6c323138e35ae5d28cb49ad3250c66889c89acf126c67e4d65866e07842b28b611972358e09d82b89ac30d24669832310a9357e1918cfd196a334449b4d5d864632d26adc8f1019e229a6acc4750b95355e1c183e89aab0bc41a84d5383a6140a30dcc4d0c3632926a8c15b1729353e60788b29a9b12c4680426d82b209b2693cd2712cd352e41c80cf10c12de60798b789a7f18b430f81f905b634fa6a4c1e1046d09ce1868273059519de07a86769a8f0a5456f40f188d20642075c0f101d535160f4813b057d350e11b8053047d350630e85fe8917122c6744d3f97d20c3413b4d3d90c232d44ae4d3b90c207e44224d3983d22d7269bcb71000a16b269ac135027a007a699caf5069d34c6568834e9a5f2b440db4d2d85e20bcc3ee4d2b991a06fa694c54b04c9349e06788ea9a4b14640e784e104920c72691c1f905b62a2a690c31b062a0aea075c0eb003d347e099801e9a3b0aec15e803d03e117de2fb864a8aa70f242a94503852a007a0fdc50303f5346e24683e49a330a1468982889a2f23bc4828cd9108934560a581f7059d2c7602c8b1c9a2701641044d11835606a401b85ac9a1f2bd41a84d0d9412342e47e895118aa34260fc8a409a0f27dc07e8a089a0b04044fb4d03852e0c72680c0cf036d33fe0a881b099fb223c65a89be99f709ac1604c9d863a2be412484e086c70d8c64e4ced866633b267cc905196a211267bc9d5148233d6029820295c309141998ae104c533ce186827899e3))) (q (ReplayFast.packedGroup 6 0xcdc08a80fb16d60b142518c61054e0c741258cd6819b0f3438380cd19fb23446a788788e0f0be408a83cd066e008c62b87071a3233f41718d089a9f12c408a89290b96353c4d04d4d82d6062a575c4bd15d5352e00281409a87003c00280c29a4f079c6b14d1d896206d268cc2e311dd34264538909199e361267ec2e3108933de2978385077d33d601982b898a33144231845b1369314640e845710210b0e07d814d00ce28ac16189d4983b28dc5244bc585be367a5bac2dd19a51c1e07d80c50e0e27e2568c34d15a231b25b5c023150b0cac5ac4a579a061382381c3830db712e452b468b81ee3712320c56b01960a1a2f1cc51050d173634485cc8b13178c2c442c9980e0b222f7c7e7193e22ca2bec57b0afa13822b7c5b5050d141e152805d050510b601b8039057d0a9668c8288804704540118aff03bf1c1c4fb4023822a03ec01180c5191e16b407f8a088047008c15281df0bde17642c0820d13aa08ac1168233005e290451c8a510a0e0b1463081351902292c1d2868d0c821a3a162c11508590a960ef85ef0e05077e011829b01f60be417b83530ba60a94032809319ea1a2c67b839315fe27dc1628b6b00a22a140048021006600d40b383830ade077a162cda503f2356a152c9d5058a374c1528dce858b0b143fa468b80460d4c17b82f901f633d46db86db0d151c1e2b78855015224da216c0fb0189027e04f842c8e070c1401146db96d601446db45ef8046033417d8d088ae335f45f5456f814e2dd2011c02318c2323c1e6856f0db636443838703100e268422d82e50bde296c25d84350ae11096338842493a7103c247456f8ade1b6a110c4bd15d6088236dc6db13a62f140a988d11abe1f425f5c321069d2f1606689f582a623424e9c0230946174c56e86db13a627d42b68dca93eb174c4758d2717c51b6e01184a315ba356a336c60902e317d40b8461f87d60fa41e48bea8bdf201c2f2c9a1134a11262568c1f0892101c2edc14f183915be2b7802289cf139c5e282b88ae304d45bc81bc8adf0cd46c944e7857213ec15e442787960fba187c12718c10a4e15d84f71a39054e0678be28047008c0a98879019a357c3e0427b9a82095a0b1c05702c5040e027808c8047054c08a829b020609ec149830f084e029c19488071342008c4f1430f82060ca406580cf061e109e05382df17310c3e4038d671342234422d89e306fe17f40a585f505ca05c2149c0a706520a6c06689a119a217e4011866d0196033c4688c7f06fe26940a58407088e12b4213427b822a24a449e80cd06461f9c13bc34f15ea278a081c951122a25841918d788047090c2fc85ff0bf6179430f84c70bde1874322827b04ee072c081825704aa15c42b7821109ce008c0ee860f05260c3c38285da8c1715b413d42c580ce23c2142c3410381054e1958d9302a635b408a82c5050a20e436d8b0111d50a166a182850bf235846b442c581f6031412182c51072352c4448d4d0156182c4fc85ef0c420b8c0818277108a0fd403281f7047a14ec44042c581f603141218329014e27e44fa8cfd0bf2187c13b82c5098d33f61948cd119f927d606786db0bf2131c16282c714062e5c4fa4d6d82a625844308cd10bf22b2c6b2cc0f11753566203844702a2109a0a9c11502a5353e66885e50d6d350e6b0889682a7054c30686b71a9d2a461a08ac6843b087454842b39166029c41c4285959e353210bc21713ae290c10c8a5c822b0acc08a82850666128c2e28bf78aca17622acc0b51a86007a08ac333022a07842ac85bf17f115662ac82850bb1156615985591b1604522acc2b518c10ace1428d6517ee21e43e085590566369a2acc28517ee21e443085590aca225c6b287c119cf366455d4bf79b9215642b282851b55156607d81150ab207841998ce71b62360a2acc5bf0ab12e66191834d0c86191456585fb1ab11566199811503c22fe46b28b991b720b446eb8d6d17ee15644308d999b32190a6ebc11501f607841998d8304ca2d840e88249001a00bc64485311bab147411c4bf786462e945fb4db981f60a1408a8db90bb137266b283231a662fda5ccc0fb050a359408a81e10666201c43c89a11ace266c22d849b1b9217f42fa83fb1352360c6dc826516c20b4418c800502e2052c0a68b9911a136e60f083331b1e360c15c8db1806e2d826b2c115050a03ec06682fb1aca36ae4cd83fb13512cd620384af1669369e1a88643161e2b3c63688389acf201c685887893c7126c4f14bf78646359c5fb4d0d96e200145ae45f18946318415a85c4822b0a142f881150609342e09589a0822b0a1406688fd022a159c2b289a90a522e6c5284115850a03342f88d09048a0f3419980fb0bb22edc132811503d2120c2438b5d0af20a1c0b483ee9a1323f44a88d0b1a1a3424067820311a234b60ac837e882716dc20985ba97ef0c8c67e819b196a04ac40b4b4789360c8c4f1c12b033517c607d89e30be22d1c696828517ee23f46d388069a5b09146dc804f00a60a0a68cc57d04120a0a2f8c9e3062e0d0c5a385f117ef34b452445f1850a03ec47e88070be223425a3c285019a36c447e4adf999e17e2155c31b0556099251bcd2d146e23f24e9c9d30fe928de17a880693c70a1452489e3019a34b24f1c8fd12a236ac684428586660a1417b835505ee0ccc18b831917ed) (q (ReplayFast.packedGroup 6 0x1145b685ad0355387e2b285909c2b011470a83bf007e01042e98e1f057e16fc2c84e1f87860c1423485aa9c2b01145b6858f0a5e38541268b409c2b2db400384bd15722d06005800d0d230cdc149cc890b8907c65b6813d19c501160228e1516820e0c1ef83db066e1a442c885650ac2170c2df81f113a20a4c1bd82c1030a0f12348c3b316ba1a425a2c26d03722be2022ce15027600840b68b4107060f7c1ed8581066e387c2c885650ac2170c2df80c513a20b045a281690089388624b84930e91387e70a813b00122d041c1838500b60d842c783b30326062c0b581b91c3a0314348ca4f13aa27dc08086909c3b002c0f48ced049232245ef49d1852a274270ac383097e2e2440d8a4e9bff15841bd49d1852e27425a0c3cd097e2e245a04b97866a354c15e82bb039a34d25a0cb971682164459283c496830e0c1ef83db0b1e0cd45a084a3026a338a5cbc4bf171204f419a8b970b220f1465781a4972f002419a838307be0f6c2c78b418a3a128c5a085c48a3b128c247423b839a073c11d420b8a3a2e5c1054c9d839a3852455c0c514a227dc4ea83af020232620fdca5113ee29540fd8a4a819b033406346df992a1b7a44ec67f0d0e17ec3268351119622ac654882e809b0c1464a804d1491226e44c889d1bfe226a5dac2951769001e003800501f123b61338a391482294c4fb89d507a623b2551c3f9131927861998c9c8f7b278422f84510f79278623087b8913f32545518a8f13c20ebc44f4e1b83260644099816a8e1b1174229870c9c331174225845313652ff622e8bfc9c2f02240874d1f806e347a70ac1cf0469384e5c48111195e0efa702c5fb1951380629d8e050c560f0a5efc33317bd33ae08e83ec913f086444f4cad8062347c0484a45852a0b024fec031058123fe5298a411472292c4ea83a3079e084447f49cd822232b41de404d85be3802013ca65148a29b44fe804d004d206e230881a81ff03f407f89cc94131a4452747078e0e2822302c4ab0c0a06d240dc44b10350abe1578cea9c23062c15881909c1f0b7c3eb46c788c21b1a706c13b02662de23b2c3ff07e21d923ecc46108ba1f6267dc333007600fc67d426b860a09aa705c2fb045611bc1e24e0986360c541604045948229544fb89d50a1204040224e0799720bec5f94d059a0a27526a4c44b08a6267a552c39109aa1042148cb6104ce099401b8290886f10dc1f647cd82b611a4220450395f2140c18e47a985f63522348c7a9070617a6229845d0f390ec613a8aa480d7118422987cc808b01141c983b3076201ac5288a4b0bd208643484e058a7608e427e83c49c07114c3ac4dff8642090c6ff8bea900b11844024ca3994606da700c2e3113937fe2638642996711746594dfd87f223fa6fdc4530eed37e622988dc9bef02ec0884df5890a0492402c4531009206e229881a9be714842c84df181ce31fa6f7cca915ea2faa30bc617185937b6042810e983b02bc2ab8c1c8b13162435a4637864a18da648cdd711e12d2e641857e8c2f324430b42c9829a0b22266cb4b0a1a133200cc59f003132f625e8341197937ae24e8be085930b246364dd78ada12c41478dd70d62173a5e5c28f1bad006e5c18bcb0349004e009801b09c1291e0278a47011d058e50381628497092c47a82d311f937a605e813703492d56019808c940f005c00880f880372d5400d80f894070f841dd49cf9406273c10c8a069bcf166414c40f581ea0a1a5e9c32717a533ce0eb88fc97a7126c5e94be983f20b8c6798be897cf1a2460f4bd997b216ea16ac2d517cd34ae25d8d2a9bcb0c9c6044d5f8252357a6f1cb0f116537860eb8a388c6f15b4121863689b7136c2b44ddf863e0a826eec31f0642247a6edc38d00c53766206848e9a5b2de4696801e98df04b4637460998da18243188d169baf090c19285dc9ba7327c4624d17851e0b5c68b4dcf864a30226e5c2d7054137266308c8f028937165c585a69b730cec18e4db389f2169a6d8c5371b65006619381df0fb9004e00c801301f136ae16b82cc9b4f166c20782989b4b0b141a64d9f85b20b7c4b74baf89062eba6c9c0170012030230dcacf1596186a6c8c2cd02962e526c5ca610539361616b829c9afb0c7c13e4d7986460d3a6b6c34f0c860bac6b4c28f04e5359e1c183c29ac715941324d5f825a223a0efc12f03bd356e0a1812b1439353e01780c095f70d0457d4d41829e2ee268cc12b1305063e045818e98130b6414784b1181e2f8c61f86b3019609043188c09050534562c985a89213167c484468b972a34543454197960a065a684c12f19fb167c1504bed888e2fb2648cacb182930766168d411921301e2c98c830b5105c60b885fc84fb0bac1a6409f84fa027a5dccb69183d2dae27b8b6a974700e427981f296d700cc0f947dd864e126c097819a858701045d142b382a212bc1668c070369092e16a82db12dd077e58282a0822b09a413280391771033601c80370571008e0118b0f019a2bfc08a81de819b092c2ec80cd04962f1416182b3004604546478c6109460cdc07d8a49056a17142c585ad050e2824115870781fe2752161c0a5019a092c5e281150bde0b0c5cc8cd310720b1666786428587092c67e42b3849603341828c1c8497033408a824b15fe2dac17b89f70bde0acc05387dd05861f02125c023067e) (ReplayFast.packedGroup 6 0xbec602823b0aea15dc2c680130b82032c07380e301ba0f8404f82f90552238c1e1834505f60b4444f80450e1a2ed426e801f0016044232fc1210b1a170435d8ce10cbe085c199858b06be004c11d83e10786037407186e9189607aa35dc23b0d76004c11d85c101ba1bac0c9813b018d1bae088801283d70cdc1af85750aee07aa27fc5fb1c650f1619b80cd018e0c5c005423b824215d42bb858d0b16004c2e080dd07ba0f8c1e282fb0476338411f81e7066e0a4c0638110878b04842e083e30026037407385750aee15e42c583c505f206140888c61068a0cdc27f835f19da0c6c12d8d73058113fe2c58579068a15d42bb858d013e139e063800b866e0034005803b0072322427f8a56878b1704090865f0026037407180e70b1a162c273833306be331c10b80cb0886044447180b9078a2ed4234801f0dd31ba41f886ea89cf04842e0865f0b1a085c00980e70af215ac2e983370196110c08883cd11c62264273828d1a72226a44cc127113117060878012878b12a4260867d159e2b2c10b8ca5183e22920b5c45310690486009810f01c6044419b812109722ed41b1816b0aca0d7c609416b8242174c1e68b4500260444087809911c603a405280c7006e00ec01c819305a20bec5d3816b0b1e35ec47f8a4e82d70f145a48c8718f238bc65941218ba62d140098111079a043c04c80e701d20d1407180cb1c360b4444e858f1a9a031c676825b02420cdc1af876317be120c1b18d1e8243043c07380e31c3613bc2e082b50316293c0b5812107da273470c4d4d801200dc6a6489d8b221594022c4a911c601142608c95113901166a480451b033294567864306a12ed60998bb4968b0f345a0c8e3165b110c643448b983619f2009cb2d168a122c00984bf0aea15dc2c6858b171211cc5d483bf0ec62d045b14d398956130433e8acb1899344e0678c94976f29444ea83a914952d863398cc8968b2cb42458013097e2e241f44b2d8916110c00983cd0e0e2bae7108c86843f387c199858f155e0d7c10f49e7868a0c72245c01309162bac3838dfe8917004c4f3421f8b1a2ebc288858f06c2087c245869095d70f0c557c58d07d1282625c844093cf1c1c504455383a60c6c14b85528d7b120c3b141eb99120ccc1af8bdd057a07ac35e49e593ca0e5c4f34aad955a0e64557404180820dd22aec4e10492157210fc565066614441f5835f090e0f2410f4763866e1712361c3cb07cd1af614b8ce48d7704e40c9421f866e35cc2e24027802e002406140138ba6004c013858d043e338432f82170b160ccc1af83e30aea15dc1f08d7319c22f7427e83bf0ec50d7e0e68e30804f087c199801307c615d42bb83e10af216342c580cb0b0217c41af83bf11c6009c5a28d0d1a0a032c57588ab1c29009e19984bf0be20a4418c80f3037e009c0bf847285230ccc1328d3904d1009e19985f105a206fc6768af91ae60a440f4825b1a0a009c6c0815b0d7a1aec3618a4186462f9a148c3330521009e0f0825b04123414013435f86be0ccc27e826516c20c6401f8e1c91db128c2e24365842e1d8a10fca41002616342c583e1050208f468988ed165a087a149c51d09460d941494b2d89fa0efa520c01307c216342c583370be20a0447684fd077e382a013c8ab004d23b6062823911d922ae22e84610e6508664ea8a510432290226ec4dd09ae16a2236cd3503510aa61a282a8802722ac2b28013019638b41e688e308da2cb45758b4588863852596c33301de09145968bb695d70ccc59f800700ae38445b0446d897e38b41e688ab0aca0ccc00980ed15d611b463e831904d22cb6132803901812bae45585650b2212fc00988ab1c5a2bac2b28b2d097a0d8c07b8c5501da0ccc527870d1bfa23fc0c581e9168938d619981e91a8a0aac15c4e3386460672718c1d104c938b60098e2c9c5f0c8c5d2819c9c5b12fc2398a4f0eca17a2715c4950926265a714c4950926256270ace151c520fc464a8754843f29244ea8a51043e1d8a575c2fb193a12f41b18dfd15d606240ad846c976b103c5da4e29992a1d5a713c45d10f938561ff83f9192a235244cc4a9098219f433f8acf0bf63854652819b06522262711c49509261e8a70acca5104d31e622e883c85530cdc251831d05521712455cc7900260f344558b2d1c17031468289f7149627541d38c989bfb12f41b18e0c8ecb0ffc1fc845313551d8e3b28dfd0ec537fe2f48a4e9a270cd42518d1099f7124c6434c79897e004c23980bf018a293c68285e897670fe41ff89ab08aa202a2d6c3370be102fe57f8c8f0b59004e009853b1c3e02fa575ce0d032507c6334864a817f004c29d80bf0786110c1df85911bfe07c44f0c8e3190d07ee19f862a817f12fc009853b0b220f6c1ef8383017e08342c08dff0b5a07ea4e8c4ab18f2238e24b84950926221205fc1e7047e08e4705803f066e170c2df89d1058101060208cfa808b112c22988e2802702fc70a80450aca1644199856516da17142d185a50a5e0aac5d98b5d066609a45db831904922784575801297670ccc5b685c50556168c2d284bf06f60ef46718add056e11bc13284b906322eca155c33305552ece1b189e0817f38540228b6d017e0efc19b8dff0b8a16941bd40bf9c2a388c2c7852f017e2ecc68988ec9c4b12546434cd986523362711c3351c2a)))) (q (q (ReplayFast.packedGroup 6 0x16ca5a8c0230f3d2d3601187688183003c00280c0966b111c59a4b49893a02a47174b459a6234021bfc0e706fd2cde1a180e503752ab61a18aac9663115c1b3849908412cbe36d83e91633052c2b58b0c962712641b383d69607167c00e4af988a62a62577c0cb021d2b962538a9894830bcc5204ad395861a82568c383141113de122828315ee13dc13140ef848a02d40778c468a6b0c8c29a45f782ea17dc1a64aad896e2dec26e81be8cdb19b40da4277864609da4f1cba513c5106e24d812f08352aae0408075003d1a3e04c803709b919d60e08651862206aa308c04f020a2e7a296cd0f18ed00b624f84b7067a06a43278c8f16f606fc04c84dc805300a43288611195600b2015c0290a5a00ac347812d0ce92a6624984c089f300ec657837b09f2171226ec4dd15a508ee26e823a88db1374236455d89ba1572348c4dd0d21154e26e8552951f13746a94a8789ba3832281c4dd0a052a0e26e8cac94af137469a4a2d89ba34b2136c4dd04d9280626e8dc28afb13742be461f89ba187a4f7c4dd19c927ae26e8db48ab313742ac467789ba19da4f4c4dd16f103ae26e80ea93cb137469249d789ba2d424e6c4dd1815240626e8c8c91ff137464448f389ba304a23cc4dd08f1229626e8b5a89c31374270401f89ba007a44fc4dd193a36c20bbc2dd15a10146018805102ee023a44ec11d15de0c440d4489b89ba323c64648998646125c699819c903704ac0cc47d989ba09a4132809916251f5e18d83150571195e26e80b70cad1f5651689d702de28723e6c7cd0faa1f5a3e6c2ef05e623ca3deccaf1b66171227bc4dd09ee2d423cdcca90fba2372388c30906991c362258c868cb7199c32d46ed89261a32375c49719922cdc35046e9892e321a36fc31f05d20d32363c343179d1aee25d84108d5b0e9c1ca89da8d2712a460a45b3867e16ca346c453190d17b61968c56843b118464342138652278a107c5ed0426083c10e42139516084c54c465f85e638ba329c1d71401104607284108c7f0294086460387a20f3c4ff45f185fa0aa22e0c0cb19491656043810e8af7049c05281988ac30ca460e42a9865e0d52149c2a907ee0a4a2a6cb370699152e24d85418b3e2b9229acba5033514760eb8a8088371f74301841a8a0b139c55689e889ff15945fc44e793ca0e841d48aaa89af16042ec4399873227720f7c31f03dd134e14782d90565134625d87cc895f021c0c9446f99722fca228c341178510b619f8b4c88230d0c0e043e38bfa199c20c43df87a629a21e2c54b0a9a0a221d8c4cb09a615a21c0c0530c69034e32980d286df0dbc485852712010dbe294852b137900b6016836e86c72a0c58185050b0e1a321b0c2df05b225a21afc32f034908e62868519047105c6095817113c50ac6229849319910abe5978c0e85530aa43d083f10f4d0aa61ff83f913610a7e40f882508a2204a149c3fd08061e6a126c0111a9508ee1a08d2a841305343024205851e35020f7c2eb17cd07ae121863f18290056193819a8027081410184cb178100360f681ef000a132c104400b801a0cd400a800b0b1e17c2005c00d0ba6128c0098335002a002c3758305016206a408782b101c603a411c823b163504862578d5881af15ec126404d864a0a7a00ec4ad0d59003625f8013001600542e9800d0b8200740748111014a0b441828e0111c6293c4028e2f0f790076182856503c211cc29d8591050208e2006c013043e174c00e80130016043c0658111014a0054182800d0a76201403588e3194a1ef427f8606803b12fc2e9800b002a0c14006853b08e6293a006c5d30026043c074834501ba044400685910aee15d454384e6801b174c00a800b060a004c08780e9068a0cdc06e81110ab6158406b80c71a062be4157800d1baa138200ac013024237dc00e858b0026048400581110172013400a8011028207aa026c121003a163467085770af2002c1038217009a0074471856b04b5087e073810e809b110c3ec8d671035007600981211bee0484199800b0aca16441af81cf009a14c46c78bf303c2168c15c801d0ab9013609080130aca16440e7800b022202e41bd804d0886206c6bd8292809b004c09085d3043e002c47180e701960132149c50f0a81073e2778d948243002c00981210ad6162c2c685770aea0cdc154810f07ba0f8c14981cf193a085c37686c70926096a154c1210b1615d42bb858d0026170406e809f078a044212dc4a916621302090c0130242096c1b08111021e038c06e83db07be0cdc15484a3191e318428e846d19022e5c11d81350b2a10442688c9d0b7e35ec2a0859085530aa42df842d018d0aa61b085910a220cdc06380cd085a16942a9425b8242002c009825b0b1e16fc1c0425b8b222db43b184ef066e04441f480dd01c6039c4e682a919c608ec2a08c9d1a6a0d8c25c825a8553033458c8d1b04b71a4c527423b89ae136469a421593d60e944f741cd87622a3a090c1210026002c25f858f1c2611ca090c0130b82038c07480e70196110c00584bf0b222e245b6847308de1d8c29d852f0a6a12e42d18c9306c62ae42708121039a1b7c10a8a48824312542498710808b0ca40ce400b802604842c585790aee15d432f82f9066e002c1af810f01ce038c06e83e3068a33b46b984dd0222347c12d8bde801704842c5865f0af2) (q (ReplayFast.packedGroup 6 0xdb601f8a8906f223b20d0c1a109521b2c1b641a18dce10940d0448189761bca0d1c6310989068601387210342068c17286ce8347128c0d080270346120456e86f88903009c17585d30e09068e0138723004e068c36283fb0e2d068e013871d09460d5c1ae835b179a1bc46308aff024e029438b86cb0832155c32d41a1804e068437281a30e0a146c36784b109020d3436f83210df21bc401186c501762f3c093814d0cd9120601381a10dca12c41ae835b0c861b2c240451b804e1c740d1870506ae31841e6812703e21be20d1c02706ae0cbc0d186cf0946318457f851b09f2299228dc357030a13e452c41a398c2009c0d086e5024e1c741ab835d03461b2c20c41a38962198c5678b3a8343009c0d086f50e09068657f8c61068e0d5c1ac81a114b629b45328027006e12ec2ec851b0d4e10fc2d488ed037a15142b280d9017d06860d081a309f20d5c1ac8a9c8df732bc47641f1863e167c0f8834c8deb12ec228834115fe318426c81be8de7128c07381bd0cea323c05889008ddf14842dd46af881e057c09a86ae8dcf009c36c86e7004e321c36c46e789261b5236ecc6115fe02c4369cc8f1a491b2e01386cb0e3a126438b465181b21942365c4930d95036606f80d9003d0db61ae835b06d91b2e24a87128cb7196c1eb44f5867a128c27c8bcf007e32c41bd84f511d91b060fc82ce8cdf0d741ad84ad090113163598c0e883b0d741ac835b095a19ba20bc35d06b62a92013c5d5004e280c37f85d10e120fcc3804027883a1b4c01384170e2a12cc2628040883b009c36e86d3083a2ffc20086c0883b009c36e86d3082e1c5429384a10dde2d0c5f284430d960bcc5e08cd283e307c420e46dd804e174438c44c58886009c23384c48da7280c013870a898b1b2c38983e30da5113648086aa882f1134212430f86722c5c05a81a9017a2aa2020c49f0989009e01386f5093e2d7a013c041061e009c2e8871e861f17440138a0308ae1c3a020c6f5004e280c1ab835d06b6174438f86e7093212c424085f90cc6105c2ce830f0dba1f7465486fb0de60104532430f86ae12641ae835b0902198c1878418954b12c424046f58dea119c2d546f5940611c41ab83590dea2a762188a628deb280c1b985af899e16ba013c6f509321aa454e8027193e1b3254ec44308ce109438d46f5804e12c4370cb510da31ac460746bf8b3a23b221cc64d1afd009e37a8a03004e0fcc368402795fe1b84647849f096e280c35f8aa5004e2d0c058837f120211c2013cc8f18c22bfc19e835706b2350c0138cd714022ca41e5848f087213e454e4aa5991e318457f833d06ae0d640988d2509f2280400783cb02b6123c5528a9c8d7f280c5ff83f307f61afa692c1311459347e09685f68dc3280c1f986e08deb0fec1918a0307e61b8435f8bd10dea343e6cc834e99cb190c6be4cc7893e311a5a3cdaf0b1a0f0a501ca030d51106e2cf841a87c70d5c1ae849b02560f8c5a34a0388ca16aa212c35d06b2307c256842486e30e0c5048d1b0db61034207858d140627bc1b889e8997319741eb4cad85e61a825fcc0cb17c511de1c18b2e883b107423b842081d703ac0e14be18b3a16f252fc2430642297a5ddcbe11b422de25a8c35b06ba18ea3fcc2df05ca0b643fc4603893e17121efc3df0c052ab60988656913b2274247480d96a225e23fdc7fb155a1ee4097880c955b04a4096887e8ff721943fd812b12e91a3e0828db6844f089c5dd44d989b21a3a555c4d915552aa626c8aac9137136444d47d989b21f6232bc4d90cad137626c84dc8477136411d446d89b211b22aec4d90ab91a4626c8690950f13645434a8389b22a0a52bc4d914ad28b626c8a2c84db13641364a0189b228022bec4d90af9187e26c861e93df13644f749eb89b227aa2acc4d90ab1088626c82208cef136433b49e989b227a2075c4d901d5240626c890091ff136447f48f389b223ca4e6c4d91399138626c84e0803f136400f49fb8b06161c55441a7834a069c1888483037d137e2588b1e89b3136426f85a88c07180c4fd43df8c060f7a235c46b16852b0e60c8ac31af12f661a18db883cb07945fc40f583fa03d2114cc1f089e2f6204bc1e9151d000e023809700050186030822891db0cf44764651837a06ec2418650977700cc5dd4cab86462cf240dc2eb0a9910a625684288a97126c40d4205825e152a0e8c2d7040900b60e8802c870308ac1c04559817a156230fc4b90c3d327609d8e3480832c9c020446d866a11b22aec9ef0ab9073e27681ce99270bec693454d8a9a1302320c6410699323624e8e2e99130b4c1478dde9903306c32140fd864612ac1a780fd1a5d13fe19d84fe98f3125c55f4c4b864e32d2623c465168530ae5618aba983b119c6c34c13825e2c0a0bfc17f0609302e191849d033516262c48c4c96f70bc45f349ff893614d2320c643159e2b2c320425396f627fc12989f6980b113c2dc4b3582a22cd24f1c32313c51906652864118993006065810a97bf115454c4bd5877a08cc1dd4bcf8946069a5e1c34d178330042dd46018c022f525cfc4b1048630fa108ca8113be08445454b9782962ee222cc06908b1297e2ee8c2a83a715b452f41d183a2074c19e831c9713033c6c04b7b94a6094e1298a3896f30a3c6d549d780ae017c5d442898512275c1414b5b82d2) (ReplayFast.packedGroup 6 0x2b04330871f00af015c5da81ad0972002c1c18081155601d42b288a507960a441f3471f835a1c7c2f48aea958306b438f8e2112c6321a554c38300162eac1ec4aa588f62be238fcac30e3d2a8e6408414953b240462d4a2388a620524edcab916da1a4238fc48b0e3d1d9620183f911151c7e0d683f9056222122a6c4530a991b9624b849310e91b6e09785348d87263c43887dd12d11a86279853c8b8309145ec43ff88ba1e4202bc661035a238c350805707fe0e0c3b284a9190a12e422189631c061b9458c86da87ff1b0c02bc1ad0d4219841ff83830eca17041c188e30972096c2b58daf16fe2db41f4848d00ae1c7a2e0c1ad07fe1a842e04765867615942bc84ff15ee0fa438ec03916b9170622188e3070612a42e586b70c1a19cc38e85c1165d01ae221838300d62fe459743ff8f7a06b43b283fe8d4319840d686a10d86276c0ad846906e1276e0a1872f0dd70c043fc8a1c8d8706b4361879307e21e42361c5e911c63324343864d1afa3324343864d1af21d02350c661035a1b0c35083f9132e21cc00c896a8d43238c643844306e2056c3fc84a907f2172c35c864d069a1a8418f88668d8706b44718765190d0ffe1fc83ff10fa25cc17586ea87b30e0c25c8371120203b436143a18286288c1ff87fa87330f6421543978742276c1cb839893b729bc1d489da8743298c53383a113b1296e20683830d2e346a397c72f0e921cdc094878a8dcb110c37285e893d70c043fc8a5a84d707a46c1826a83b7183c0ed415782ba055c26c441d883a27aa372c3830dc92a26229894c87130e241e04a2d88060fe44ce44d982ce2bfa0d6c4f509b212fc3878a89088617a44b181ad026e380c2f4844307061c6420685a70cb60eea0d6c4a30b4606b4002838900ea28b42d44a8989b229867118c869473032c23b41ad867204e45da81ac945b132c287837b0781258e22984610e6d226622989628147058448088a5014502f605a80bc8faf27a420783ed141103ae1a180ea817b02f448047bd87fe2a8a391c48701451c860188bce8e3f0fb45968a0883c702f40f182668e3b0fe46fc8cc88e2f1a1c3268d7c8df3057437c41ad835a059e05a81668dc3159457b44d98dc21c5c38f8c870672110c38e8485158206a45d9838308ee136436d471f8926125464f88148e3b110c38c83830ec91c6e7158c868e332e145044717879a1b8438c871709261254365897c8e2f1b8428d87168e33146c715871798c22bfc09880b5003e05741c68b2d0db72f8c06586da8e270ce4242840f158206a405e81448dc31c4c370806b0e0a321a38ac49504391c4e37184bf180e1c3e5fb88ec8e170c646e088a48e13114c46647058926125446e46e18dc21c141e688c11186125434647058e0235f4325867305620fe446e470187f2232a039c15d00e51bfe61e867708591bee621833f048a318461c8db88df3055c00f46f787ee1d72379c38907791bc62cf8c1905b22f6a0c6c15702620632373c469003e2aac63446e596fe057468d46e38d5e36fc500841d93d2058448088a508391b8628d86d998fa0c5c63f815b01da28b46928c5a8dab2da460c42bf8fae2fd415f44db83c22bc413385bf1a41026e66b809b063a0ab61568bc711da133c26d4221897a2ef411045bd88ae167c2de46cf858a35fa016c343005907c6175845706ce07c2366c5fb0c8a35f2365c2c51af91b166408bea82cf02f400f413798c204dc0b38afe8d4f114c49d455f8ace157c270466f8b3e04b46ef4663858a35e200cc28f05b2006231ecd9d0d65177e193819c8a370ce46f444c98a3613221afc137017a0d7a2e6c2dd16910c3e0f08ac4804f12841874003804e000a264c0270991146e01385de89a334fc321441f8196052c355441d8796371a20bc56b0b990f8e17b8ce081fb03f444c435d94c2303a0b3c0b51a49047e08f816686b70d0425e80bf0381059e02e816686b31f742fd867f15f1006e00d8a388343127456f8e32821702140854027804e12a40d0835d06b6322c35885ca86af32e42ff40278342009c1ab870506b21b3c38e845b07c50d6601383570e0a06841ac84b1095a1b943908df10d8a149438b4359804e0d5c38281a105be2b4c2e54357804e1c7401381a106ae0d7424d83590d9e04ac20b86c500461be43ee85fd0cce107220bc1a1004e0d64367812b09360d5c1ae84170cc6107622d8418882f009c20b8cbd0dc90d660d0849b004e0d643728cdb0e42111c20e4359804e068424d83590bf21f7437c8c430dee0d741ad84b10c7a1adc62785d30e450d6601384170dca19bc66d872083430d6401381a10e3a116c36784d10dca1b6463083cd024e1be42cf86cb06ae0d7420b841e89a30d6401386d903421c7422d84470d9e1c84630815b026e04c45004425867202ec0d64379897624040e1435986b2068422986d486b306841bc81a1084a1b2c0d084d106da0d5c1ac8c6115fe323c098851b18fe026400f805b14c5146e25486e10a3513460d0833d09460d5c1ac8aff079a0e0c353851b09a210343de8a628d4f12a4370466d8a1e14fe32d853e86db0db466e86fb179d196e27784ed11d915161c68a0886f311841bc451b88a61b8a262c0870221109622584530e35069e0d38c7f026e04c406c437988a61b320d3c15b18fa31fc0d383170622037c0d48df50cad))) (q (ReplayFast.packedGroup 6 0x862003c0f91006118400384810dd221ca07cc4c907e20fe438a80f88a63118412d40f9892a1cc440080e71aae15ac07c45159952306c2fc40f98d4203e2264c4c90a2a12a4299894b119626742988c4e8a67132428a83f7193e234a28aca2d0a2a252c4ce84a90d2614c635b867317be265a28ac3f107ee26543cc80e7017913f671582088993200c1fb8808891f125424989c086d7125c24a885a86d30dac1b484c888a3162c47643d98226000a0e0c24303810d9623086e883eb24040df4163821a04440718090809f12ec357804f016e02c406c89010379013e25d86af02c6194448080d9009d0706194828f0c0105be63a846c82c70cd409e81a481f30e0c07383d9155e1c7a028c7a70ada1e02027c1c106321c8c33a4007801e12e4028838304560d940fa800700160d14027833716fe15dc04f8d030b51001e028836503ea058c00780bf11c6001c50381411a6e0e0c25c8a5b1a0a258c4ea8a1b145603e40b783f70e690d961158051070612e400781f501da03cc330800b0d3a0ae41b2858d0b1e14bc4ed436596822aa215cca57179d07d61158051070619841f48ba90aee162c2ba869080af07d401e8039179d0146007866100a208ac0058a47066e0ae459d80568573128c64781ab1a86023a028c66109720144115800b01260cdc1b280f3011e00cc01881bf062e0b042df85a50b4627bc15c8590886700bc3904365897206f2028c4bf00a203b444d847306c90ae62c6858f046614c429b855305710d964718a4f170a22aa115c3010ff2292202bc8ab15d501460b086610972003c02b800b0126023c0288033005e0cdc0e0831705820ae42df85a50b4608ac12989ef1b76243448783f50ed9015e33081610972003c05080570b1a2abc1f58baf08660f2c1b289eb167622aa1b2c33d19ad02863158b1b0aee0fa202bc30100ae024c1b24057846e08f4019808e80770cfc122854514122d44152400f8142003c02b86fb08a2015c66d803b1c4200ec64384430bd211dc70143a1811614ec247400f80ae174c00742198ad6355a007c00f174e0a4c01d8515001e015c0508cdb074211a41c18219041e13f41dd4219865a0d4c17c821887431d9c24983a08433086403a808102f61c2c5624515801e368a1d0c76b0ebe1d9c3a7856d08a634e207cc73b04121d72050c03b12c6298203bc56d04b5003e347871d0972003c02c82810c562dfa007c68f0e3a015c007804f00ee03e4050832d167e14546d740778e3a1a3c02784b9007601dc5bf856b1c4617a412d407781f2028402b832d0716170a007c3a1047a01dc299800e8b8712e459f855f0b863762007c68f0e3a0e0c25c8a07000e0e8402b8ad1001e1b9c347871d019600ec7118963192a1bda568c32d167e2df45bf40778d1e1c741d0807686ef2c8c1bb82648e5f196c29e46f78dee1d5a1d0c0570d1e00ec38e82fd05ee05141d0872f14351c7605e82928d1f015c66d84bb068206fc01d843512c6293a2d9cc5b13d1153e37c8ac489f30924694448f85fa08f2228c32d18ae12e46218245067e2c6437d84510b86123c1ee8b1d0b651146122832d0e3900ee02b803b067e09146dc85990d2e16d42d940a38376057c1bc83cb01450d5618d8125114900ee02b85d309f2114402b854f0076013c1c184b9065a336c59f808d8a2a2dfa01dc4f90a9e013c01d8057065a1a3c0468b55000e00c4133826306aa0c6c2df82c08a9f00ec27c8c5500ae11440658ad30432153c2218ad107f2100c4e088e109263252568c6f513c1153e6bd84f1173513e602b85d309f10d561a08cdb06060d5201dc03b0ba6015a01dc45100ae0cb401d835506820c6418b8d7709f2153c1c184b91a0a296e0278b8d16fd1a86221825a8a9f281c003809916e21b9c6e480c089f302f422844f396e6318205ec3830179114602b85d305250a7e20685a880ef12e403b805916be143c041407784760a7c5bf851900ed10760f082be847718ac11d43e787062ea214fcb1b010508ee0418511047902f625c83e907ce0f246194083847a1a8411a4077847a08d427986788077015c2e9829f00ae0bf425f803b08e60d4c19680bd00ee020c116823b16e22d3c13140bd80ae0bf425f803b08e60a7c05e8d051a1a12e41a98435037d02f617b82fd06a612e41d081bf083a02f40418d048743281c6e4429f80ae0bf425f803b08e60bdc6838707076a0a7c25c83e70796353a14fc71309720fa45d4854f186500ee02b85d3007508ee25c81bf02be27a201dcb0700ae0d4c17b82fd053e00ec52d805705fa0bdc583829f065a341c1c18ba909f22f5201dc32d097611440df815f074211446828099047600ec6bd4a5b82c6296c568470b881e229458c43a1810608b438589010132098a14fc4bf07421184201829e960f015c2e98b06883b12e40df815f08392e165d98c86960f015c17b82fd160e0a4a568c16315a12c1e6478c610e262dcc568471d960e1c741324b69914a379c18e4b5f80b2013c11e4b5b848a0cb45fd8b0696a30f845ad4b3b8e0e341c0608da896530e3445244d58a1a135430f4145940e001c0a24b199b4e0c72569c40307f2241a562c46915a12b0614781291b950a461fc81ad8d1a265a02bc291035a238c02b868d0f29015e3308ac10522015c3de4ac1835a0a4440289e08e3f0eec01a83c28523) (q (ReplayFast.packedGroup 6 0x110c40f88130ae212641b385550d7e10820d0c025101200b43e98ccf0c861c72012c025034237443f541a1804a06843f7827b0fc9068601281a11ba21f820d0c025034237bc3da827b9b322faa0d0c0250642155c57f80a50ae20d3c3218acb183e0fcc3f98cc70fd9009601288030b56331c1f98800804b009401681a10fca18ac3e541a1805a1b3c3e28beb0c862b2c60f83f30f9e331c3e44025804a1f943dd81a1018a35bc39a41a1804a14c41a78643159612d45e880e90f9631342b5827b07d5009601280c5004a1bd44fb4153893a38ca012cbd102a606843218645159e2b2c2fd8c1f07b20c8c01243d989621efc12d83f30f71009624e8ca91816067401283d8834335e437d41538f6237bc3e24027804e06843fb8809103210e45ff873b02a61f4c34782df10461b8c579443990121f0c24e85250e7610e43e986f70c8a17ec71980a50e47039c086443986460d3c3218645159e17ec6528c731c65068601381a1100610e43f741a1804e1c8c0d08bff0e551c8e0d08bff07f610e4396471f88ca35ea21cc43918690bc65c9819c804f1c8c38f82f10e761f7c40488191aaa149432187c31596009c60787d285e31c7c39388030fb6355417886430c5a1ca439287ca8e5309141a18b951b72052c14682cc8e4b200c39287da8e4f1c7c39181a10e56009c1fd87270e521c961628d548e3f1c8c38f881910121cec16f8b490f86009c3e98ad7181d1c7e39280270e3e200c36787ca887310e435c472b87f61cc238fc7230e3e0cec1fd82450b56331c1bb87330a4e16c453383670e6d1c960d088030f760c8c1a786431596303c3e58d3d16291c8e5e88bff0e462f445ff81a110061eec33187ca8e471f4c16286f68343280c0d0456f8882103434b856e8d930aac08a44ef8676159c27785c4834306841f988010f721fb41918d0e83430684364471f86761c7a0d0cbd101d2043405283f303411c7e2b381e4834320043dc81a10f911b261f983fb0e650f6636480fb04de2f441ec87c48deb1bd405580a90f651bd639280af0e551a06120861a8cdf1aec33743d99a3a0f64652466f983e20845e887f28be717cc433812d110917ce094812b12f908861a082208bb714842c786f48b1b176c60f414f829e2b8a2a9c9a30b3e31ba18ac31b062a0af2283c30d053913f63b88ca90e8508862518c8f04423182279c0e50a0e2cda264cc8f09e5118600385aa86cb038c38f400788aa0d9423088030b1a001c23084550991001e003845506ca118440184fd0d02154a27ec46108aa0d944018ac30f75118633784fd001e11822e7c321063e246a27ec0070d76173c5f7846188aa118464f86c5115d11860038b0f06ca1154465836508c213f22e1c3fd131914c61908323109d0186074857907d22eb4030828686cb0d9422a85d3103214c420187348a630d9422a85d30993001c35d8815092611543e584c90b850d960038b0f06c9123e3d38c7712710d961b285d308aa123c47084030ead123e2e98365091e100c1498e230991123e149848f09910d96003833f08aa12a40748365055231841688461024e14c454c810f00ca05d42f98ccf11b914c6003833f06ca3184093846105520b44298436588aa327c1b288328e2b0b94192828f025a33f2337cb0f000d11560038b0f0e2a19bc22a83f90e4d11563378715000e11541fb87d288ab0fc422a87c88e430ec464d471f80e2043a38ecbeb0fd11bee3d98beb0f6d1bde4048d790f8503860708cd68cdf1bdc38a86fb0cdd1c2e4e98dc88df70abc2558495000e0fdc26083f10886204c07484768def1c5437b849507e20fe426487328def12ac24a8ccf000e19f4260857908be1a82070c09d19bd036e06d80e1003d1bd65f088ec8d0302ec285427b821a043c1e5827a81230c84414402f805e0242298c6810bea05d40328b9088bf03a46ab42899a8e33b42b38ae11a0623cc070828888ab03a42bc8d5684f700bc063406b89720e0c0358d56843b0b8c36040f9995202bc13d409f87e20fe43b9406b813e2ae46784007800e38a40358007043a1fba003c00708aa238c37a80f908aa388c0a9870488ab01ac07c800f043a1cd40038a230fca11543dd8d1306b61f2a22ac4a918ee082666685f881f314c4714806b000e32f429888b70fde03e44a9845f041103e607c845512b114c60038cbd0a621c14298849300d6205429886fb091e15b40a68b0c8a63001c65e86fb00d61bdc47085310f951bde37d806b043a206434986b70b86183433986f68df7174c00346f7895606dc0da84c10196052c37b46d19c0a1b4237bc4430e0501ae03586a11c4907360e68a0c80d71bdc0358e248def0fe40038cbd12c63892370c74d19521dea350c46108ba30ea337c3f707f21cea069c2f30cdd00a627580288097012c069469d864e2b02222c44515c90d6e65e835a8d1f108c2d5450b86761b82272c00f0b5500ae272802a81a7142c069455984c21562328c2e518090d8e1ca83628c570b145f54601867615942e245cf88c227822e1c80b07fa2062298c56d0a61163600785538fca2fac325867305622052299c277136d132603580f8800f001c6408d7e8433003c3ba4007800e200c230871a800f001c1f884950431096e5678acb036e032c6ab856b0b9d086610c821d1001086610e87c7100a03e664a825b0196) (ReplayFast.packedGroup 6 0x18dc45340f985fa0b64524401b8b5a17bc2ec8331067e315c6e788f512fe006c07c886c8cd714a46f08bc914a117be2ec866b066217bc00d8c9111e9093e1278405157919ae2d685d905fa01642f7c6d71bae2184368895c80b3021402b8c6115fe08d45568059021d16b62f787290e4e1bbc33585ad1072237c65485f91596307c2e488e90ad6117c1f988d88b5b0cfc1548bb10b5a1c4445347298dde231439488390e57006447247298dde1f4446282ef064a19ac393833f0662318409382ad051e0c7412088e50b3e30ba393c6ef1ba222ea388c3b10a52326c52846ef993e0092340c609128d084e1098ca9137d03e61948557195203e434085f88daf25fc4a3856110d9006e00d81d712fe155c2948a530e422942335c417100e190664f88d08c4325442b0899a8b6f23c4422856112090816102866b0b31121e24e80af0cbd0f6619083d8882f0d1c2ec43bd864205da16dc85513c624f202bc33d094630c402b42c58bb203340aa8663032509fe23483bc847b338412485a3113d064e0128bef10da064c37b8838829304840a48cfe83272fbc44782df181e1acc58585e10242224c2b281930b3a16942d185b713de37ca0c9cbef111e159430084870326220422b85bb0a56381c4224193810e11a41c18b4681e3021c07841558536367c01280cd17de1c7410b849d0536367c11e8df1047a064c03c8154847b0c7c45d88e51ad2188c2b44193843e064a10bc31f10c235a4321834a834f229c5bd88e8832723a460988e4819b069c0128217019a247c1e686d7082e378a066c025034e085c6f780cc82b3062421a8192819b0c840668159079a0b7c41c8d5117ce224a0acc86d118a128c19e81a915fe2cdc0ac8aac819b0c8413f8337079a0b7c60786b30d7218c42f0864d0356211404282fb047a0a34066423d859a0b2c0a581f7032208f422186ee84ff0c844368711058a188210bc29b1b3e085c147847910aa09fc4598d51166e2e5c4a0427f863e379416d827f0c81085e14d8d9f19b20a6c6cf872505fe11e4422851d0d322f2400682168e4b1c44147871d1072354459b8b9711251c7618f8da48e23128c19e81a915fe332c556447989460cf40d48aff155a01b461441a7804a11e400ec91505be1c44251833d03520f344b08127128e12642cf8c89003a188c4b28acb034e3592388ccd910c111e601287110df61c7419182df17ce0d2c3218acb181e11e4459471d804a1c446f786fb8df61c7419082df17ce334c44986431596303c6f888388e3b0f346cf832117ce334c4c38643034e2b2c60788c48e230b4c37fc28f063e09cc672457189460cf40d4812705a60a3c18f82730c4615c2066c47f1bda037406646fb90aa0f3448f46f782aa039c05c8079020d042e122810a88f337c44a041a581c6041a05dc0bb06720694098851b08f2041c21c856381c6007a131c24515ee098c5b5810682ab32fc1bf831902aa056413688f30ac51bd62b686cf866a30d235fc8f3020d1a266f885aa84e309c416543c586460f1220bc4b105b60b7c20b44dd89ba0642319c2e302a2048431986c08b330c9c68444f3847e166411a41df864e2f4c2cf81de82172cdc1a180e502aa056427988f3021519be036801e8c4306ac47a46178ad22c145e9460b97da30442b445998a26166458d45a981c6376a2b4c12f0ad116661b2853c8af704cc09d801e8ae324f42b4c59f1911133e00c89a08873091c2b144259aae150a210c319062e0bec6bb441f88d21c0a0e5c929015e21e20e4c1c90396131a20ec38316da311a20ac37f01ce275c5d7851717510c2e16f8c350d72193435a86210d6618c41a5830b0612182c20f82cc87b330b46508cd283eb12ec0fa43d381c631c2153cafd048a0cfc6dc8aff191e318408d82a70dfe059a19ac6b50c421acc3188be885b712c416f8be30b96032c35986b9050e18c432681f70e220b2a0d5c2db0691009e19a8ce3026a195c0d54025804e174401243c58fba0b9c5d24027804e174c012427b85a6054e1478a5e804f054c4038025102e009c39c80230ffa0bac13d8d7d0c8618b41478d9084f7009440b80270e72008c3fe826b900e1b2c3e84153902e0094013873900461ff4403831f1ada1fd2013c153100e1f9c190802704de09ac20a8643159619ba135c8070fce0c843e88bc51b49028e34485ca804f09ec3f38027100e1fd419d856517de1f0424e8323178a105464685350c8602940938acb04e609a460f828f063220843fe80e704d6028a13dc807004e2f1466c87c10d1e120441040278fa2009c3f381538aca201c13d87c10646294c1a783d30c8a17ec0a9427b8946109405d88ed024e099c2ce81d5056e1ff418f82eb1afa2bb415140278c56201a012c025004e1ce440b83fb1049068619f8c08804f009c65e8025004e205c3e881a10f821b443f3827b067e09146cb8db90b3216d213dc8251ba21fd213cc4db0af610720d0c0250fa20094412802715fe02c4052881717de1f9c2ab84a303421fd419f80e914a60ec41e28569099e16a20d0c4b10aae090c627856d0c2e2b5435a8b0d064a0fcc065862102961ff4408827908da07dc0388ca6804f1764012c5d5004e009440487e9103206846f787c2834300943f4881903421fdc4048beb0c862b2c60f88230c8a199424f8c6115fe2d0c6638127014a))))) (q (q (q (ReplayFast.packedGroup 6 0x264a0a7c0cd002a2fbc162888912fe26fc1e289048267234409988de819b00540128bef08fe0294066413382aa2312066cd9f019a2e6410b886c80a71764012805305f2005456383170842310c0508b65193a16ac090cbb5024201b4479412181662ed437c8ba70b5223ca050c33b0b7e351415d82bd04c204cc04ac439003e01ae03681a480a7005419d85d9004a01ac122833f18ae03a421682a500a6043a035c06b002a2fbc0528095112e262c14782d903be272204ac01500d602945f78dd110c2251c266828f084d01ae00a833b0bb2009405085d9004a01ac00a8b6505fa099c19d8269098a044419d807900da02540bd86350b8a12141aa406b8aaa17640128cbd00d623ac4b3898b09620b5423f890a80d700942ec801517de13140908861099a251c4ab828f0a4e01ac4b04121898a32f42b6847f06de048436788a6824315b42c44107814a033643c89a11b3e041c4b740a198ae03a4131406b8b32016660885bc803b2fbc00ac0150ba600740358929193e22cc179805905b501ae00e8937002a174c0668928809f12b40a7401d802a174c050801d00d606840b6899b178a179402788790652054c685812082a700740278879093a072c2fc85ff0bfa2b2c32e85e10b96172423e856b01ce355c66f8baf07d2264c1e4838b08c61a442dd8555074a0f5a050c06b034205b45e28321069a190c316801500b20284345815281430c841a68643159617240d586450bf6084c137856b002a039c6ab8c7507d222040508463086207320d5c32105e60d343218645159617ec60f89c31952224a02cc059003906860358689004901ae03588d113361bbc00e83cd0da221e20a4c1490c66032c6f688fc80d70074035816d079a0334444866311bd01ae0128bc500d60c841a68c9f0c8a20e470288de80d72f14012806b03560682102ca5718c106ae00a8321003a0d3432186450c8e2b2c32c85e1183e0ef446f88e90b92172c472856b08fa129422d85db184e117c63a8bad079623642aa82b9014a2c4a0d0cc9f117501ae5e2826f068a00545ba86470bc2190c565826f0642007419b8c1f02ee23944748cc304e6116c2b5828d0bb631d418e859100d6156c2398cf116de07320a9c95d090e218200ec01d0ba6005200ec01d034205b449480cd126d007600a85d30039041e14781de803b0b8400e886d084a25ba00ecd9f05c20c940d5801d134221e42cf812f051e0a841028623134a1aec4a88243098d00760d081ab05c2054c083816d019a26fc00e860b1aa2270a083c1a11b3e218439280e505fe2114083851c82a7367c0a941ab864a367c17081ab1342234443c859f025e0a3c1ae82a083570b840d0844f064a1b2c47286170ad20294312847f0c8a06ac453444f9b3e1c7441c44259bde25fa20bc49b0db5104636687dc85c300542e981a1032a0b8437d896e85c30684208801d05c20682208c47903410b861928aff18c202c40b6826f0486074c369842502aa234200ec951003a25720d0c0150ba606820d8c609107106860d081b112de1ff4167c86d04ee260a0d8c1b1100e068443c828f05ae26840ef81cb133509ae24e8bba8363068418081b105d2068a0d8c7c1003220720d1c1431abe28720d0c1a10fce247c0d881a30d7607444a041b18342247c49485711229068e48f89290d9622ca0d0c1a1034625bc3fe83bd1189068e5e281a104d61904192834d0c8a1894304871511c9068624085aa824321e40e5849d033d005600a8417135206840d1812118860be448582e312ce07e45d38a42824300544a181a103460f3444b8329082e26a4621896704860be4198808515922bec18b88eb1926303c4e486b10d661adc2ee8b0b0bc2183409089cb0b6a0b8416782c715de06c2170cbb50ac10b3e4e489bd04762c8c27384570b75068e00a84171352209416781a312ce327c47584110d7612944e5844f0b1a101c4e441a38bde242c41282e1029a068c36042cf8342005420b89a915922ec41a0896705ca23ac607814d0d661adc318860d059e06c413a8dcc834300544c585b71216105c4d485ad12860c942d58cdb11d612c416a81a112cd16de20b8015135216b44a1898b064a0cc462b8afb12ce2e7c47545ad802a262c4128943064a105c4d485b712ce090c2d685ef997a23aa2dbc1d113961aec30488ea8b5b0a3c31c8d16820f2e0c34c81068ac3385c06e86e6899b0b644a3442783be2582212c8df03a712c461f40f98652314a02cc04f0b55006e66d85aa802b005465e85d8802b006c20b89290b5a0054621891505f222cc2588c4f0d6e18340db80cb1bda23bc1718058802b006c48f841712520cc42d688b3002a315c5ac88ef05a214a42588c030b3e24f202cc8ef0a52245452e84cd03a5005600d8915123e16b44598937096215b46278b0d0d62052c2fd801505aa23ba00ac91f082e24a417e808500b2062442a8127093a005200dc0f9003616b420b88d1188622ec1e688390ac2237a07cc01b0b5a03e462185d881f3006c2d683cd01f20be421385b70b560b8c2948be314ba2e340658424884f16b400d80f905f20cdc1e6808515920c5c64984268b6b0cdc15d82350b4616d2213cbe30b562e3406584b91aae041c11d8427018d03e620b83cd0c4221e200dc5ad082e006c46888c5066203e445d8c570cd6229a07cc8c501f2) (q (ReplayFast.packedGroup 6 0x2b7c3704091800e006c24a83f70d1a239a003c06b0ba6001a028c68d1109001e035800700a20be404888e3190e0be422181cb02a6021c09d80bc81d7114c05bc45d136d025622e892c81232ed409c8c45016202dc32b86f900da0622028c007012204641e688e3001e12ac04a8051043234e4121844315aa28e414940958956340420186070eca17ec247409180d6046400d809080f301e433740918ba612a447086930d6e19cc57c88dc80d716ac04880eb000e198404a81b1176a0cdc099806b09c904ce1fc81330326053c22e845317fa37bc4964193892a325430280cb0296107c255849509821a1c3268beb03260c8c1f8884c832712545c04133895604cc2f48dfb03862faa099c4ab0325025604880eb023219840d88007176a04cc04a813311c614c40d68b810397114c22e89aa835b053c00341338956003c2988b450c560862075c0910cc206c4715800701d606b427281331966053e043800a82673254065856501b20ccc5da8133029e2ca413441ad990e114c43a86d1124903ae71581ac8123006c3308215000e06c40758bb50122072c04ac56501b204cc04a4091800e06c40758337176a0244035c565026603640358268812312a40d88705012103ae382800f01d5085600d88cb0e1238920d3c453116103ae25480911c06114c0d34091967a03ac0484213892e124c41a41cf85f602140f08ce1039e13ca0fec453112107d624b81e9892622420efc3f70b85072e22988b1106a37bc46e41b1879a001a0d3c8b118f220d208cc1190dda251209dc13b01ba13720a9c469095d0466230801b034e04640a985d30896114c4af81b108a6117422182f9176a2554257813b07061b9c06e8b2e8363226422984030f0504660d88118834f118400d81a70362072c54441cd84b617e20e5c453079a198c42e41c384b6190a0d8c4531171069e2308153879a0dac643411999f622e200dc4610d12054c08c846100361df41fc894a82a7054c0d88461034e046400d87868377166c14c41b18362006c23041b1834e04641fc896a83570b8c60641a7823211840d38cbd01ce37c41bf8ded029612a42e586b30c622c2c0d58cbb043a23e20d5c21d11f5069e2308119003613940d385ab0ee2090c5da815b18fa31fc50083170622032c6498c190ec230dc35a41a7834e125c14841a795220f340d2c74307f221ca0d1c45310e9068617285b88293129c0a48c188233054c08c417b80f604420a9c68908c105263598b0b184a0dfa08cc119029211840a981370d8a1dba0a9c741095203ac229878a8233052408c8461191e1b642d5411989ca04644248beb0c9619cc15888688293054c2308149079a38840bd8c86832738840758b3d06421cfa0bdc5ab0886056c1b885e882a7139423083cd11c6054c346815587f222120a9c323157e14941a789330c96114c5b04149868e198208fcc1f0ce232ea08cc4970a4a2afc48d40eb892e32aa072c061042901c659283be80c30e8c1d583ad13d9014e53d83a514d1007603e8071003d005600a833b003a018402982450d8e03941a185c11a0613dc1418d47017223cc28c81fd00ba157c07586c90d79014e0308cbd00a5013e027867103b1041e08c837e81b302e46774053802a018400e85d90aca014c2d185a5020d014e029801500c22fbc0a9816d146e00742ec8149060a159419d860117ba120c24881e902aa0af418b831b052a09a406c80a50166070c1bc817b023e2a2a0aac01d002a014c0b681530bb22fbc51b8149060a15945ee81e90c02124419d8141019200441018155063209a4052817b00a605b451b8a4282f707e469d865f11f9055600a8601090606fc0304153802a00740f080610bb215941878d831982091c05c81f50b5505264a8886113c62582030c01d002a0cec0308149048a2a1419f828882930054030801d00a605b40a485d3193e22ec45386f511d505265f7833b03c20bdc26d82bf0172052414a814082930bdc6bb831915910186029816d002a2f145f78061193e014a030c8d11072278c472401d803a32f40298dd300a6005400e8bef03620b5c030833f051e1cac16481f71b2d018600e805300c232f46e94061802a00745f78053197a0b5c0d880610d0222ea030c3271ad218242fc8deb11bd0076030801d12de133c43c406180c200741678052820f039c2ae89ef0b22033628883e880c3014c174801d02da0c040b681430346287468c886c80a7014c2e9801500a6159403080cc81bf11a437940cd802a014c01280cd02a6041c4a889a101be02e44a886f7024223440a489a481bf005402989a10aca0cec133826901be07a44688149134a2ed4035c06b1149053e5d483e90c0215d42bb88fe826715945da88f301c60e3463a8ba90aea15dc3484107802a0094066810702660c8c37b814e81bf099c13481e90632091c13681bf0376122406f857b06a9053e00a805302a60b7c0d3814f017204820a9c565061e021417d823d08dd053e00a80531176159419d826704d2360c0f481a7114e2ed4452834b00da190c6008d3e82670054029829b0325041e00a8bef058a198c44440cd802a014c2b280cd00c3018427f40cd802a009406686f70265033600a8bef029e041c00a802517de053c43c896f134204bc2cf80cd11fa0bb4193899b00a6159413381d5054618a43348b31098a) (ReplayFast.packedGroup 6 0x241c02c89b081bf29e43788902815b2bfc6308aad00da0bf411a823f04021cba03bc07713020fc44bd407787ee0ff44b9400381be01dc056808106621bc407d8003064a12ac16c828f183207ac359885d0bc2315c2dd8529108102b603b800f01be0fdc05640df83ea321a056c0fb0006219a03bc081066216ac050800f041231840568127013e01dc1f883f711b501de38288e111ba235403b8059116e315c45040ad918e0fdc460409590d2047c4354081812a020449184950266321a040c081012a02b409c845307f21e52056c0950e3502060568081012a352404f8cb2815b03fc04a8e2b010202840078c61024e037c04f80ad0956130433f862502260fc44c7411387e225a4192859f06c22b9a06fc08118c22bfc55680ff012a38ac050800f01be130433f866506ca318409383f112d226442a0898e81ff020404a80a1001e232c4b5899709560c942cf8af90cfe3184312812715d101662cf82ed0a560164624407180e2164206fc4a70956233a056c3f111910256056809501be12ac362849501fe1c5c26083f91bf503fe04a86c5001e0fe43b740ad81be1b1407f40958102037c25586c501fe1254056831f0226027c04a881a82270c7c25581b1103502b636280df0956122c05640ff801e173c48d89330926011206fc6c5014222bc24a81a7001e068c45440bd8a0e095204fcc6115fe2ab403684f501bd01162558044810302f404f80810196044c255800f01fe0852089c09f029103fe2fc8acf036d02f6050809f105e12ac04080cb036e2b3c33e8af910e9027e04080bd013d03f649f83f7126502f625580cb036e2b3c3218beb1afa2b3c33e84ab015b003c57c891c813f027c05080fd017a028405640bd8142027c07e80bd1af903f600788a91bde230205ec6450bf61e6a056c1511161027e04080cb02d612ac0db8acf0c86003c5f58d7d10910206090809f01021dc41fc892281030284090809f015a031400780bd01fa029c4f987bd07f203fc4b5808b010223dc0f6865281fb12ac24b813b0bf619fc260844307fe11dc2d540bd8e021d4a056c09f0242069204fc0a1017a027c07e8c7907f222ba04fc0bd092e048405684ab001e044c3b787170982110c3ba809f0b55044e09080ad017a003c36585150f1102b605e8121015902f605e86c507f2213a05ec1210e8e028439e83f10e8a16ac2348476815b0284007875102a21d62022c2eb0a99000e2558497098201dc33e8acf1a3a19fc2fd8497065202f402280ad02262b3c0e480028243003c0908149032621d44928adf0425064e22981210dca321a0a4c0a1001e07f2090c1490242198c47181b5035a003c0c98848836b238c0da81c1110a064c225888d07e211dc43f41c1895606d438b8af8836b12ac00788690382052c0da8acf03850706007886910ce07041f8844510ca107c43541c38cfa2be20e0c32116710486050816b0242070405081c3116223741698cd8838705440e0c0a1001e114c461416b814205ac050800f038220b20a4c0a1001e110c47181490386073425584c10cfe17ec10a41c38292110c47180a1038620ba10ac213124a1f7448b4213995202f44cb812f12d505264718443042612ac26086870c9a35f40a4421388860826050812083fb20bc0e6c8bd02a223320e0c21303470c7c254881a8293110c05081210956068c24b8148834712ac0078869055e2a620c9c4ab03250526260867f0bf605220aac63f0bbd052631f8e32828f0b6414786d4814305240aa80bf18fe2bfc19e84a319ae02746308131191e003c25f84bd06b6280405081470bb2162c06a41558dba05220a8c7dd0bf619fc2298aa5083505260a881550b56336c587801b064e05242548aa3124a082463d41498b56336c0a881490eee1b143ca415582a205240aa874882a3068c254835902a1068e0e085ab19b6068c67d41c1961e006c2548c5f1af9064e18f881a82932c3c0a48cbd1be2006c0c9893b12be09ec4cf419383de064a0a4cb0f003605243ee85fb0c8a07046be801a829332f46f8814910ee1b144294193961e25340c98d8c838332f40078149039a2c3c6f88999124e07044a741cd803635444b64193979624920a9c63d183d0546587801a823f054408f400f8536003c003409f88ee027a007c461079a2c3c0a9800f0426069c643400f82a6003c0c981ac8363112c35341938cc6054c0078461188604ca007c6e902a62144249800e82a71b14587815308c2064c0a98b0f0241054e0a981b10d8a174c37282148363198c0a981fd0ba6125c6438cb30e1a267c2558997039a32a20a9c6c50362085c0a98874842f124c0d88461188608560d18c86836307f423081b108c20fdc621899683fb114c374418f88d2063a0e1c4ab055e13020d8cc431345000e68e8003194906b62298850812b114c04a419398861c220a9cc4308c1053e22988a2827713f43c9413988a6265a099c453124904861098c8681b300cc4fe40bd8652125c0cd40a18946171c4764091853e1102035c2450666325a003c5ab00d6174c003400f8d1a2142003c09100d6001c22a82f9065602f40078ac7062e0c6421080a101b2048413440bd88aa0f3417c8495017a0fdc099813919521a3449f4139895612542fc85fb159e19fc0da84c102960fc42218191010e114c4db413383fa321a05ec3f907ee))) (q (ReplayFast.packedGroup 6 0x26e0438a48811716ac2348c61013616ac04f808b0022292204fcaff191e318409886e7013a11a42518191087a0f0a04dc1811acd025600189790d96236203ac0031342234403a899280c3039403083af074e2aca048c00312de167c4d0408d93be040450240878006367a040c003125233cc4b7407588ae137a039c0031bb900ee4ef83a715250046001824a8013001c1af85ab06720024122833f18ae2c645ad80b50df200ec003800915fa06146304009800e1754001800900e6001c1af83390ba6318457f866d180e2e9c2d78c3911da01d40f98405063a0d4c008400980e60024003835f0b5616bc1bd85d318c22bfc3368131016a059c555838880e7002400385ab05fa01cc0c684d88013001c2e980030b5611a4004854318c22bfc0c28c0700ea23b45c78ba70023083c48488f4801316ac218842f000e0d7c66d85f105fa0c5c0088009016a02345b24011800e301c17e85ab08d200442e98aff11da159c2d8855880eb000c1b7854314f9001e03a89cd0a3600440038677000e01d42d58467139a057405b40078b5601d44e6815d067212840d48b1708ce04dc2a2840d000e301c202860280eb01d42d58245067203bc2ec870f0aca13fc2bc811503c613ec07a85a70b2e002203ac091010e31840988aff02ce049c27a85ab026e000c03a8081118a237c47281f111b101d61c6807504fd02460018951010e04dc4fa408780061e343d5879718c204c457f81670b56055c09b84b9071a1d6c3878c83096202442218c668103000c6cf8b890d96037a02cc05918c1008e001802280e3000c3d5406b8006268202fc0031305017616c8d6880b32bfc19e84a3013501462568120800f2f1c4f3400388c2000c00384e4803f090c5eb401b863e0b9c1a4400b863e0d22004c6f918ba007a003c003000e01dc0918009026616aa003c00b0006014400d80070216017462185ed067e091424b870d00be36e404080a100b2365c1fb844302d21c644d6405f91b637944bd405d80a2006c00180070216002c02f806b0cc6077a003c01b00a2002c038805d000e028424b809f18321ac45f185fb0196055202eccbd00b901c6028800b092e03ac643405f80162b0c4ca40598952125c02c405180a2017a035cac31191017e2e9805d8036017c0058497000e0174035896906462e0422980ac80d701740a88663131d017600388bf02a2235a00dc45d0dd2002e00180bb00ba000c00d8087022202e4059812302661bdc03580db00160252035c00300360174043811101721654078853b00d60e8458881fb050201c2035c00300361bdc02e80870b2a032c08880b90166048c099806b01e2046429d88771c3e15ac0d941198ba620ba078c01b00ba021c00186f700a2044405c80b3024604cc25480f109a6217c16a884281e320ac16a882680d701ac5f180db801620b2035c4a9063e0bac6518837024220d202ec0030dee0174418887d092a01ac41e8ded01962ff464a406b80ba006c028800710ca12a416a885880bb000c37b83f11c4e20cc02e883f1bda032c4e8405d8952006c028885b05aa001c43340518af203a46f685e2808b01dc2b1401b8006006c5f780450d1e306444a86b30d6e336c318860d1076329403580cb051e0b6416581f7085a218c5c68dba808b011402e805107ee03c202ec00301b60116001801b15fa0cfc022805d05a2365c0fb8c19051e2fc2078c003003612ac5f7832d10b6313c14782d9028e0b5435982b3029620fc2f0888705fa021458880f106320ddc43e8e270476139c2dd40db97de04641fb80da8267103c2a740db90ce073c61a856d066a20fa02ec00318862fbc1fb886680a3000c00d804597de32f4099401b803602ec001401b803621ec1fb88728037014402e883b003607a418f804511210176028801b1be207bc44a405180361b2c1fb801b00a2216c02e869280a3000c08581328037006c028806b90de222c0038495000601ac10d8895176a036c596821b112a0fc423b888280a30fdc47180508037000c00d883b02670fdc4194123898a0d944794121888e319a08fc31b0d9103fe256858c81fb1a84628406b817201aa06fc119128d001e14d80068103048c0dd4077816610e2031c33b057d017e37b800280bb0c7c35c864d04f9006e085801a800702042e980030dda03f2001c0030ba60202001c0030dda100c1fc89c0800702042e986ed00061eb41fb87a2801f0f2c66f40038102174c00184430102003c03b80df010e0cbc6308c8f15fe13d409880b10cae017417e817906a60ab418e824f01b60e1c1e080630a2614fa02ecc6102622bfc32b84f500ae021c0c8805d00be0f0411a853f0e42320c47640df8006037c07540b789720e342b740ad88ba25d2050c3f711a9027e4b983f712f501de04f80a100ee000c05680ff016d044e19f8de481ff021c1928497199e17e417840b7816e037e1fb81ca815b020404f85ab00ee000c5fe8891015a0b4417e8841051e2ff422186d50c6e052c42e80e90e0502b605680f0814316ac03b80030102028404f845d11ae021c1928443015a03c40c582d105fa049c0a7828f1832075c6c540ad8296051a04fc453000501de001800f08a626141fb897c80b3186c66240038102174c04085ab001e000c02b8c61024e027c03b80ad0a8601641fb86f107e226da02cc0df1382) (q (ReplayFast.packedGroup 6 0x8a663e831718fe07e40ad807f030616ca10bc08705fe2922065ccdb1aa237c40fc846701aa31f4188831718fe032c0fe8229176a2a1c16083cd13d2079c10b422983f2119c6f88cdb00c208a2127c1f918fa0c4418b8c7f0196119c6f88d5119b62ed41e689e91926008c10b81fc81ab31f41888c7f03f211a42338df10b5e301c2188d15150e143c06a8373030e0e5c01180ba84772164185888283f307e425d804083f3336c6f881f900c2080411d8cdb1be207e403080871aa204ec37f8100849700640f4423b864607e466d8df1010e0d3432285fb0476069c3ee807084770c8c1a686450bf614940db849b03e1088e09b89ff00e107e60fc815b18fe2a1c0c541f998fe01945da8df11aa203b44f48aab00fe07e210bc087042a04dc090832309a20d2a0fcccdb0536021c0118219042e07f410a8d550a56192430a81f9044508a609b81a7003201c2100c1a3029e006403541d986a2190c02e80a3027606c423a8abe836f0c8c6ae819b035a04bc0f84177836e348c085400b95ea002a0afc07701ce32fc1bf831902be05844808d9b0d7d05c651a83951465054e34789ba81d71a3c44a40ad815a26742ea80ea815b054c4e280ad19aa000a0a9c0ad0006054c07c89c105e603ac09a888b094231840938abb0c8e17d422c8c471361054e075815311c204d44458bff12720c840568177000504d605681350005054e0a98443015a000c0ec888b06460b741bf814b02e227020ecc0ad00060b740758bff12720c845f384811389054e056800301d63104445813584ee2702056c0eb015a16aa096cc65000504ae059812d112103fe07f844911220b7407c8bff127e0c845f340ff8892038207cc20101fe03e43ae85ab0402127c25b81530e7604ac3a68c8f15fe04d4480809d813a10ea09ac201093e16ac07c875d02a61cec095874d18c22bfc64782df068e12dc0de8c470fae27a427a87a10c22227409a83db060202842824153815a080207cc2010baa03e43cc81530e9a0bac20b87ac82a7327c39d80f9053601d2095c2770f59042622d84b118cd03e610080f901ff17543cc40f981f2198c3a640f9840202cc6328c9f0e75013e00a804f061608ea027c015197a0dfc0a5823b0ada093c400804f131e1204438812b02c2057c0738c35131a21c435886b30c3217d407c8921093e23cc5a1810908860b940328172809f2644125804f03b2110c3598b0b0bc2074407f842908160b94328822902a6138c5a9869b0b41093e00a8cbd047615b41bf815b1322076435886190dba1bdc438892101f22632125c415168508ee65e81978d122f440cb824b0fe225344af82dd183e1ae43268cad19a621745ff8910832f065c347823b04970dfc11ec49f086a2d0a11dc68917a212dc3f9823b10be12845ff891306420b7466986430c8a039c1bf862d0c3219d40a5895b014a155c12b830d059908ee5e8868904ee1fca0cbc37f093e2d0c5e886890fd6116c0cb8435129d065e20380fe82a308ec4148b0f108e065c4258151047620a42e8830b10ad08ee428823b02a2327c05687b284772cd442941978baa054205ec5ff0bfa187431380bc832704a40cb8192843b069c11081bb065e318457f8127014a08ec10a85d304020874090823d02f200241818afc843b315c10e423d864a0b64147852903ae096414e85550c4a23b434f8d708477069c11d817904860c9411081d3037508ee0d382210376002410ec6090231064e14781291b09056600a808785be021c01181fc812f0ccc18e8503012e02e405a40d5976a31fc63e815913d20c5c67a40b78cf6145c06a40b5862636b2048c127012102ce0c980250baa25c2012c347004a1ffc059886f016e01d2059c0b3118e00943ff868f131202d46f8878e804b00943478988804b0bcc4c2845b068e05b41808985032627ac232897b004a21bc1b68a5906ce2602012c16d032a356a001c00300490866001880c842f000c5a6421580061e12109c0031229083e00188ba8413000c3fa420180061eba0fec0030f2d07ee00187a483eb000c4da41f1800626fa0f6c00311c907a6001896083c7000c4dc41df8006272a0e7c00311b1073600188388397000c46f41c9800623120e1c00311a1070600188ea8377000c3ad41b78006266a0dac003132506ce00189a88363000c48f41ad800625fa0d3c0030f19069600187fc8347000c4b741938006262a0c8c00310490636001881082f3000c3bc416b800624da0b4c0031251059e001894282bb000c47a4157800623ba0aac00311f905460018854829f000c43c4149800622020a3c003111104ee001886c8273000c447413780061d2a099c003108904c600189048247000c485412180061da208cc0030e71042e001895c8203000c43040f18006259a077c00312a103ae00189c681cb000c44b40e18006272206dc003135d02ee001879e816f1b7405988c6816b14944c040b38166327c3ff40b38d1e2624001898b015b127c5f240a18b5e16c204cc099020a353a04fc4a115ba01d204dc51f012b0f6c21540918942338a00ac0030029022e00189870436231203ac5ab18d601862d580610cb601d433c800915fe0cf425180bf01c101d6030865b0bb2163c2978abd11da164c270406198c2026c0c0818501160db400485ab017e31fc03a8061012901d6168809100e9) (ReplayFast.packedGroup 6 0xbfc54d8a9307aa05da01cc0110aca0cec060803909fe099410182471a9e0bfc1084039807216bc0f9401b85fe2812006c02301f6006c2e98075002201cc05480c5007e032c3298699179200344e740cb82d205ac6b581508037008c0ab81310ba6006a054c1ad003606c2039c073029e0c9c0d1407f807a03ec04780d305f60bf403a807f0af203d4054850b1b26038203fc03d01a60bf407d82fb00ea02a4069803d011e159406a803d01f60cec06580d305fa0d1417d80750182364c5b8870705f601fc5b440e18aca0cec2bc84ff048a08943ec828681ab099c1168d0481a700f404785d301a500fe07d803e81a703ec0438a48819700ec2d5403d811e174c00a80af0232005401e8015012707f409b8663012502be64f8015012602bc64f80d502da008c065802301a5035605581c281a702ac0e440bd897613240de40a9818a27dc01fc0a9007e05aa057c5d3011d024e05581ba811f023c0c88093193e0702049c093011e06440e8801f03bd02ae00f85aa8127024c059408f802a03e404780230165023e2ec808f03be0a3c05582d105fa048c2568bb9017a0b540a5880f01ee03c2047c08f19b6070405582fd02460be405983530962303c16a86b101e2189405780ab05fa048c17c80b3002a318400480e1024e31640b3408f802a03e405582d10366008c0598075063e0d3404780e4815702ac34781de817b086c0e040ab802a03e405580f1003e070401180b30bb20cfc15480af9bca0392055c0ab002a03e4067803b038102ae00f8be30381024e0118092814f0bbc0594093802a03e2047c6450bf61f740704081993e236a035c06b14220e54509406b874a0e7450740678466150a030c23f182e08d202ec171074a0e745184057814a03a4086404d893e0052025c0330221006e02580fb00ea006c0d1805d0275006e02b801b0c3219145f5401b81f601d4025805700ba04cc0eb80ab00361914312804d0b3e04e202ec49d0a59015e12880fb00ea012c0558081029e127402b812f00d5015e19280bd033d012e07d8086807f00fc0fd80af026d00fe05580a7028d00de12880d51932029c43e402b931a21f413b89aa805314245d0402187d200160478021000a01841a0834306220c5c01d801f000612ec21180e70372107401b8b6d0352082c2d78373007e0b94015820d0052287450a8a21143e2864180804b0536079c3078a1709d60772014c00305ca16bc1b987fb03ce00a41608a6b0b7e1744534858301a500ae04983050fa900a6010820d03ce0b042df8d150a02143c0148a7314de28ec2c2802a80530df432a8029147a0d8c51f403f81ce00fc2e88056807f174407c83f300b900de00f80610622023c01b864f007e00c420e80e706820d0c01d80030b5e17442d8839705ca040c03380d307f62632047c061062e03cc04780ec81e7007c25d83ef07961132047c061068200ec4f4808f0d5e08aa047c061003e16bc079841d166600ec073808f0682000c5ae85d10b620e5c1728d050205019e033823b13c626aa081c7450f3a278c3c840ed81da2a744f440fd816604a409540d581523262069c883132a278c4db408d956e0e945584067969208ea02ec05d0f25018600f84bb047a06fa02ec30b0f01015e1fa84010159007e00f822100c200ec180805d003e08842ec80d314fe0e0c1c984f50076000c0ac806101fa03cc02b8cf7077e14ec1038a93152a02344ef8a8b1746019c0e38685150205540ae827b03b5015e07e805d003e08842ec84f501a6035453f80fb00c200ec21983b90206301c251860100ae362207ec01f0442176406980611aae301c22840d58706007c19e805d01f600ec6bd83bb086614ec6de810302c21c0a069c03b01fa11cc00f822102b201841808a96803f034c00f814681a7007c03081ad003207c2054c0a90156054200fc01f01a6035407b85d900ba00ec00184bb068233e409e826b020104f616b828f027a0c9c62582730bf104f60728c3516ce2de206ac01f09760a142ec40d3803e017403083fb0165007e01d800300ba018400f813b0ba617340d1401f81a6035409e8b0f00ba0c9c65a85f90ba603bc00f8168827b017401d800301aa0c9c65a85f901520cec2b2819317ae0754120826481ab034c2e9814e81a700ec0018061068e032e1748af280bb018401d8015034e046402e813700e2116c2cf80cb0d4a0682065c5e70d39017600a822103fa00ec08c8061034e0ba402e814b051e0b34317862501a601c202ec015044207f403081a7063e00ec08c8b95042a017432186de80c30054011806106822c3c10a8ac90ba6048437a80f880c305640308127004607f4111803b02b201840118119024e1abc09e89e900e21b8c0fe845b02f20d4419086430c8a2f0c05185f71986199423a847b0ad610646ab83a901750186011807103fa00ec08c815913c6318409b403b99b637c40fc846708d2032c01d81b501b614940a4803d879a01d201dccdb1be207e4233846902b6093c10b822900762c8c12a803d031208bc5db403b99b635446f881f908ce11a463e83110632176406a80cb049e085c11482550076358c0308087018a010c59385c5092208041a880730c8a17ec0db81d9020100ee0438185007e00ea12accdb1be207e4233846918fe31f4127821704520c5c043815b13d2316c0c283750075)))) (q (q (ReplayFast.packedGroup 6 0x2ffc0158057009f02cc07e804e80af16fc00a85d506760b040318297060a157c037838f04720fa2015c015007a23cc001803904c2159c01b85d500ee2ffc2e8802b18ea0e340028679003601cc03780fd060a018a01ec039002a174413085d517fe0cec2df8a450079013e075849d064e067c2fe8667009e0ba429a404f8aa6269a01ec00301fa1baa01dc4d5177d00e600a804d0ba200dc2b38261007a000c01c8127015a097c05285d500ee2ffc19d8b430076110c2df80eb093a06642fe85f5008e019404c817505ea11c41688e17003a1f3408d82ba808f043c0748045068a2c8201ec46b168606140c18061021e150c0228ceb003500ee083821e8073049c01b8015096a2ffc0268be5028603240a0829513a60f1c00a85d1015a09840528bff067600e400a85d5009a311c00285bf06ce0aec44889a305a2323201cc015009a2f9400185d1015a15540528bff0072057c517814d107500de01b856706f500e624e8357033100de19d801516c6180a015c01d0e3d006600a8018804b0054003402393b20e7c5314021811a0e541ce8ab4803f0b8c1728e0e80370efc1cb80048033008c003c03d000e135a008c45b163d001e01e80110946001c1108add037604640a682e5181e1ac43598ce3161218642fa86310bc201c409380a5059a116c18481a1035616ec0b9859d02421484032876317620f8c2aa8215185a05e2003c01b03fa069c0088075023202ac0dd810900e100162d58007003e06d42e88995003223244c780210f22001402f8cb700762c3c40089491602152a00cc007003e086c00c8990804316ac07d801f000e06d401088c90ba201fa010c007003e00660d781b50072119c00f80070d5206d2003c5d5000d002e2c0800a800f0064002c021003e00144ca85d1000d0086002800700420884250803f0102204a010c5d7000f002c002c00501b600541fd80ba800b128419e81a9024e193c052801f0baa263437e80050b02001c4a4856d07f61e4403f8bff119224842588c4f161a2b342c48243131e1ac435a804701a2148c620866508860a2c2a48092800f128419e81a9024e007c2ea898d005a23244c78499000e31944b480a916062642003c5d5004100162ea801f131a155c4908bff0f22001c01289491ac2232400285aa804b001c010c01f005a00e200fc021003e02bc02788da803f009400f83470056027c2d58005191e2bfc25b849f017e030c04e86aa8057007c02f8021004a17443d0852502690086012804f05be008402f83231af2028c3218475159600ac7178c350b921d5401b8d750efd008600f849f0b02015c01685ab171a008421b843f0d55015e012804f0eaa0fec46a404f804a007c1a38c9f0cc6022c00140258142198c0508323004a013c02b8d0f1169015e012804f11aa028416f80571919028601280a117d6190c565801f00be02f40968bff0942160460f8b4318c22bfc09380a50006119c4d9897718c6308a050c01f00be02f40968bff09421f8c5a1801f068e119c05040bd803e017c5ff8025009e02f464f88ac817b318405e844305e62bfc0528127004a013c19085f700ca18ac46a855707b22e4445a40bd9882007a012c025015f174400f402581f6007c24f80af10260bcc05e89bb0182017c5ff8aff126202c419089b7069a190c565848111b6042462680250ad605ba060c0af0a66204a05eca4101fd02be00f849f17ca054a00fc015043202bc0f7801e815f005410c83470176008c0578075031a1b7c3218acf18da073a057c05f002a08646be86450bf61f740fa401f803e078a054c46718822b7c36140a1924224640f7892e8127196424c863b07ae045c20483688117027c02f402b864606541a786450bf6017c6ae8643068e16ac66788d5007600ac001407f932a013c3c8407380e628a41ca8a2680e70e741d28a24806f00dc495405f8292017c41885d510e201cc365886480e701cc02f8831029212c42e885d510e20b7c2e580a301421acc35c8309064218c432682cb109a35540fb87a9107901ce02f8831193e1ee202fc1490baa21c42e88b0f0475001e5ff8c65000d001625a849f0dc602f4385871307da0f74002403f97ca16aa01cc801193e232200dc21d0021004e0098019802a0032009c015079a0022006c0ab0022008c00681cd02761b2c14782d9181e2f8c0a786b3019e18c408082cb067e30240fb83251b2e0542006c011001a008c0e4801903d900365f180110046033c0068011001616042ec83310046004c64f81a50962022c2e586b10d6e17ec3068d1d0296006c0d88cd100bd006e19f8023048a2c6456284010431004e2c081130bb1004604980ab037604dc008800b0662327c25886f5182a15b45f181190b56048435886b3161a0bf42fd86310036069c038849b00260ca413c81788027126c0a58c150d66178435885fb0dea048417e819b033a049c052818f002602ec0bc852703d60b1c209401b864e0a3c16c827103a5004e17b84da802304dc05581bb042a0cfc64f8de50232310c0d3400b815e000c04785d30015003612580de801700f407d808f00fe008c0068009001600440d183230275004618f8327029d002e047803d00fe003401180fb0012004c008815d026204cc0aa800b1969004e03f808f007a008c00880fb001a00242b2803904ce142c00d82c30026) (q (ReplayFast.packedGroup 6 0x175400c85d3094603ec00e85ab00260cbc1d88cd700b2003c19f8b7c803b000c2ea85d3011e327c07d822100a1006e00d800501f100561298014800f001c0278792800f00743ab80070cc61d1a003c02d0f12001c6328003003a327c3ab402d8f46013c003802d0e8e027c0018793003a04243ab402d809e1e4c20887a2803b001c00e85d50f25007600384b7003a000c2d5846700810076003801d0e8e00b402e8780803b0d1c00e806080bb0c2c02e406193c61e8a02ec5d101f1001602e8005015900561ef801480af0e64238404980022b64301402189da14dc29c84cb0092023c056800501f2018401b83cf00ae012c5388063046627c4261810f07a60082031c08f000a03e401b83cf009629c40318057006e27c404184c30136043a031c06f165629da030c4f11495005600a8922809f175400340498a720174012853909da13c424f8b4314a6292c2c18057009629544ea8a4d07320eda022c04513b2014c4ee40458092015c53340278942009a01fc5510d460442015c045005500d601a8a67009629ba01ac053009e298a008c03500220cfc00c8058806b004401a808f0426294c2ab810a806b006406f8213064a083c2e980871b4a03ba008c00b0bb2006400488ed0b3a00d406f820f04120bbc258801103d100d6476833d01ae091400c833f006a00fc2cb81e50afa07fc2704051800e0fec0e5404380b6008201fc33b0b7e0452014c5470052142413a85728057299c01b8a74802b00ac001801500861dd41a3816b007e018200ac933068e010c3ba816b0056000c01f8151093614c43218645159617ec60f819b126a049c2338ccf115e056c60e8015031500ae499816b05e609dc22d815109ea00ac028891b1576191c2fa809102e900ae021877500ca00ac615816b183e1c7c49a4051863e347a021c16b00a2000c02185d101590146028890f00c602b42e8816a80a32c3c45782df02da303c35c864d00a1018e61a804302d61ae43268d7d123604b4030c531069d010e67383470086327c457405180a214c41a6405182d6000c096891b00c224d4028893280c331ac0b5404580a601145324015802a061c354405f87ce2d0a00ac015001a0604630400587ea001202ec4010009015e1d3800480a70e94002404f873a0012026c39b0009012e1ca800480930ebc002404587560012014c0490051010e0cb8014807f03ec04f403b8ba20052018c4a10c2600c456d40378746001201ac245065a0cfc18e402b80d20012010c511003f02541c8401d85e61e4a000c001017205ec000801d002a02e461085d5003d007600080b9003a00c4088401d800202e400e80350221007600a833b000202e42e885d51842008413380b5008601f400e83070b7e0362010c0b900950076002854314b20e9452e401b87e60012000c001021a011400a8001006e17542e8804d1686044400d85bf003a046c0c180210056294401d800501120c12015c3b900cd00860888a491686060c00f8bf30ff1007600a801b0b7e000407480e30e4600dc2ea807717fe0cec01e8345003a0c14180825d1c122bc200ec003003a1fe44fc8a59143a0f442f9401d862a140a00dc015000204440268b43006e1744133801d003608c42a1401d82220ee400dc3df015a294c2c38a50800300dc00a85d1009a0cec05280010c06008400e80e701d20114082803f08d6311c027801b09de00ac2868b9d171615fc2d381e109f100ae00180150676180c25a85d517fe17441f2848d00a600ac15581650249014e529858314a9013e026801508d6000c6238b430baa2ffc2e8838507660f6c1f08ce90d2200ac023c9fb14a500fe00a804d003a2d0c0828037007a008c01cc09508e1008e0118004803b008400a833b0002180c03b804d1686043c00e846b17ca00e403c808502fa047c05b8124803b043c00a804d1686008419d80010c0600dc5ff85d1003a011c08a8245049200fc1da8b4b07d100fe00180050a8600fa023c01d0006043c0108015000200dc5ff85d101120014023803f807e2942023c0150ba20134277805e807f1484029858701fa0e9450f403b874a292a00ec01500420cec00086030b46169400e86970c3d007600a833b0c060aac087804d1686175403b8471003a02241da867b024a05fc00f8a488057013c05640218b560054026833b0002180c5ff8be5027e00ac010804d002a2f9419d860317fe043c6238227028633042d185a513ca187a015c04d002a2f940008037096a2ffc0228105023a274c1f683c90286006c28786908043005403b8bff0ba2013400a8be5021e311c0a1824d15060ad42d282b7007608da000c037002a175403b8bff0ba2013407d833b04a2159c130825f007a000c01585bf007e02645a18047188e050c0648141049a001402f829b052a025c541815f057608341c0834504de0a1c1cc80210d0601ac02e84e9038a183c2f5814d0001011e00a804d16860cec5ff80770baa11c400e80890236050c18282ba807f0054015825f0baa0cec10f804680471ab4011402b84c200f403b833b0b7e00ac1608a45151e011402b402b805600f401f405f8cf2033429e403f802a17545ff804d0b56000c18087f9188e001450e83f30be500f600a804d007d00ae00a804d007e00aa01cc06d16ad00ae01e88f3008a000c01c80150ba202b413080a50baa) (ReplayFast.packedGroup 4 0x8c015c00d004200f401580318022010a017c03f006900860068011004200fc01e8035012a00aa016c03f0089009601e8025005900860108470805b11c40064021804216aa015c10f021a0154017402980aa0e6428b40018002031a006c03f0056003401d85110015009e286800a800702c40078cb1020a060c001803b003e00c4024820d00de009c0258057008e02b4053802d0702013c5468a9f154200a4505404f879e014c553404b996200d2024ccb10d2a015401a40318016150c641806f0409005e00b80b1006100b652e805314b1007e00d8b27003e00140248034803f007c0038004803f00b40088005003e2e1c087401f80b6007a016c00f005901262c78007001500360068048802b099c00a404994ca012c536400980920022013c0270011013602f8008806300c40044041883a002201bcc47001100b65a18008804b12cc004402188ce002200ec4650011006e2e880088033175c00440138baa0022008c4c30011003e24f8008801b013401b8a62800f00041d84005800a006c003400b8a86008429e4009804a002c07d85d9001a03ec00780130baa006400482a6801f175411080fb001e0044009c0fb001e128c1978d108023318400c80090289003e07d85d50ba608840078011011e09bc476856d14aa00645bb8dc4801f))) (q (ReplayFast.packedGroup 2 0x32003c019005e002c0038013004e008401f83e9004608c408280148007003401e8017004201bc008846d15fe000c00f8008803300fc01a8023008a008c01082310032163c01f8014804700fc01140218042150c0158043006601160828aae806700842a180430032163c01e803f02c600cc00a4043807e) (q (ReplayFast.packedGroup 1 0x3a45c6400180120084005803d001a00440038039021a01ec000800900063182005c009001a0044003802501ba0f2c01483ea801300b4003810f0062) (ReplayFast.packedGroup 0 0x3600042d5800f006e0012000c03b0b56000400e8041009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21543 : (runProg 6 (evenMask 217) (s21543,get4 s21543 0) p21543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u123 := (R (R (R (R (R Z7432 u16 16) u24 24) u59 59) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s21543 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5002,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R Z6947 u24 24) u88 88),Z972,Z972⟩,(R u40 Z2049 40),Z3456⟩,⟨⟨Z182,Z5152,Z182,Z182⟩,⟨Z1193,(R (R Z7501 u24 24) u88 88),Z1193,Z1193⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3760⟩,⟨⟨(R u40 Z366 40),Z5377,(R u40 Z366 40),(R u40 Z366 40)⟩,(R (R Z1462 u91 91) u124 124),Z2575,(R Z4519 u102 102)⟩,⟨⟨Z605,(R Z5621 u102 102),Z605,Z605⟩,Z1789,Z2840,(R Z4817 u102 102)⟩⟩,⟨⟨⟨Z35,Z5042,Z35,Z35⟩,⟨(R Z1010 u24 24),(R (R Z7193 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2162,Z3540⟩,⟨⟨(R u65 Z233 65),(R Z5199 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R (R Z7648 u24 24) u88 88),Z1330,Z1330⟩,(R u109 Z2359 109),Z3860⟩,⟨⟨(R u65 Z447 65),Z5454,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1502 29),Z2628,Z4675⟩,⟨⟨Z714,(R Z5733 u106 106),Z714,Z714⟩,Z1828,(R Z2971 u62 62),Z4864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5081 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1042,Z1042⟩,Z2237,Z3613⟩,⟨⟨(R Z295 u102 102),(R Z5238 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1358,(R (R Z2458 u16 16) u64 64),(R Z4015 u102 102)⟩,⟨⟨(R Z507 u106 106),Z5494,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u93 Z1582 93),(R Z2678 u124 124),Z4755⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5798 u102 102) u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1868,(R u128 (R u126 Z3196 126) 128),Z4916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5110,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z7441 u16 16) u80 80),Z1140,Z1140⟩,(R u60 Z2261 60),Z3690⟩,⟨⟨Z332,(R Z5281 u102 102),Z332,Z332⟩,(R u27 Z1421 27),(R u113 Z2521 113),Z4215⟩,⟨⟨Z556,(R Z5567 u106 106),Z556,Z556⟩,(R u113 (R u65 Z1701 65) 113),(R u126 Z2771 126),Z4788⟩,⟨⟨Z920,(R (R Z6822 u24 24) u88 88),Z920,Z920⟩,(R u103 Z2022 103),Z3333,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u45 Z2089 45),Z3463⟩,⟨⟨Z186,(R Z5160 u102 102),Z186,Z186⟩,⟨(R Z1198 u88 88),Z7533,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2318 109),Z3765⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5398 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u29 Z1469 29),(R u49 Z2588 49),Z4539⟩,⟨⟨(R Z612 u80 80),Z5639,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1800,(R (R Z2862 u24 24) u64 64),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5058,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z7259,Z1019,Z1019⟩,(R Z2214 u59 59),Z3569⟩,⟨⟨Z262,Z5209,Z262,Z262⟩,⟨Z1337,(R (R Z7674 u24 24) u88 88),Z1337,Z1337⟩,(R u63 (R u45 Z2385 45) 63),Z3868⟩,⟨⟨Z471,Z5459,Z471,Z471⟩,(R u29 Z1508 29),(R u60 Z2646 60),Z4735⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5743,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1834,(R (R (R u123 (R Z3047 u91 91) 123) u124 124) u127 127),(R Z4883 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5089,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2246,Z3617⟩,⟨⟨(R Z299 u102 102),Z5258,(R Z299 u102 102),(R Z299 u102 102)⟩,(R (R u27 Z1381 27) u31 31),(R u49 Z2505 49),Z4061⟩,⟨⟨(R Z511 u106 106),Z5532,(R Z511 u106 106),(R Z511 u106 106)⟩,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z2705 u61 61),(R Z4761 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u103 Z1911 103) 109),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4927⟩⟩,⟨⟨⟨Z159,(R Z5120 u106 106),Z159,Z159⟩,⟨(R Z1145 u88 88),(R (R Z7448 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2277,Z3713⟩,⟨⟨(R u103 Z336 103),Z5298,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1425,(R u49 Z2531 49),Z4276⟩,⟨⟨(R Z563 u91 91),Z5598,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1729,(R Z2783 u102 102),Z4794⟩,⟨⟨Z926,Z6833,Z926,Z926⟩,(R (R u103 Z2026 103) u104 104),Z3357,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5016,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z7131,Z992,Z992⟩,(R Z2133 u106 106),Z3489⟩,⟨⟨Z191,(R Z5174 u106 106),Z191,Z191⟩,⟨(R u29 (R u27 Z1266 27) 29),(R (R Z7572 u24 24) u88 88),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,Z2329,Z3799⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5424 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u93 Z1484 93),(R u113 Z2604 113),(R (R Z4594 u102 102) u106 106)⟩,⟨⟨(R Z616 u80 80),Z5711,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1815,(R (R Z2889 u88 88) u104 104),Z4849⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5063,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z7353,Z1031,Z1031⟩,(R u123 Z2223 123),Z3575⟩,⟨⟨Z275,(R Z5215 u106 106),Z275,Z275⟩,⟨Z1347,Z7738,Z1347,Z1347⟩,(R u63 (R u45 Z2398 45) 63),Z3882⟩,⟨⟨Z486,Z5469,Z486,Z486⟩,(R u126 (R u93 Z1530 93) 126),Z2661,Z4740⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z5757 u102 102),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,Z1846,(R u60 Z3067 60),Z4904⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5095 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1095,Z1095⟩,Z2253,Z3633⟩,⟨⟨Z314,Z5263,Z314,Z314⟩,Z1413,(R u113 Z2510 113),Z4151⟩,⟨⟨(R u27 Z531 27),Z5537,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u113 Z2720 113),Z4771⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u40 Z1937 40),(R u128 (R u126 Z3304 126) 128),Z4932⟩⟩,⟨⟨⟨Z174,Z5138,Z174,Z174⟩,⟨Z1160,(R (R Z7456 u16 16) u80 80),Z1160,Z1160⟩,(R (R Z2292 u106 106) u124 124),Z3722⟩,⟨⟨Z343,Z5335,Z343,Z343⟩,(R u60 Z1431 60),(R u113 Z2551 113),Z4351⟩,⟨⟨(R Z588 u16 16),Z5604,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1754,(R u63 Z2805 63),Z4802⟩,⟨⟨Z932,Z6864,Z932,Z932⟩,(R u40 Z2041 40),Z3424,(R Z4972 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5025 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z7189 u16 16) u80 80),Z999,Z999⟩,Z2158,Z3528⟩,⟨⟨(R u65 Z221 65),Z5193,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u91 91),(R (R Z7637 u24 24) u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2334 45),Z3830⟩,⟨⟨(R u65 Z434 65),Z5433,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1490 93),(R u113 Z2614 113),(R Z4607 u102 102)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5719 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z1822,(R u123 (R u113 Z2934 113) 123),Z4855⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2230,Z3593⟩,⟨⟨Z285,(R Z5228 u106 106),Z285,Z285⟩,Z1354,(R u109 (R u103 Z2419 103) 109),Z3886⟩,⟨⟨Z497,(R Z5477 u102 102),Z497,Z497⟩,(R u93 Z1534 93),Z2670,Z4746⟩,⟨⟨Z767,Z5774,Z767,Z767⟩,Z1864,(R (R u60 (R Z3075 u59 59) 60) u64 64),Z4911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5105,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),(R (R Z7434 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2257,Z3672⟩,⟨⟨Z328,Z5272,Z328,Z328⟩,(R u60 (R u27 Z1417 27) 60),(R u113 Z2514 113),Z4171⟩,⟨⟨Z543,(R (R Z5552 u102 102) u106 106),Z543,Z543⟩,(R u49 (R u1 Z1675 1) 49),Z2753,(R Z4777 u106 106)⟩,⟨⟨Z905,(R (R Z6783 u16 16) u80 80),Z905,Z905⟩,(R u103 Z2015 103),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z4942⟩⟩,⟨⟨⟨Z178,Z5143,Z178,Z178⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R Z7471 u16 16) u80 80),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u45 Z2299 45),Z3739⟩,⟨⟨Z347,(R Z5366 u106 106),Z347,Z347⟩,Z1451,(R u113 Z2556 113),Z4451⟩,⟨⟨Z594,Z5612,Z594,Z594⟩,(R Z1762 u106 106),(R u103 Z2823 103),Z4808⟩,⟨⟨(R u27 Z941 27),(R (R Z6935 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u40 Z2045 40),Z3451,Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5003 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u91 91),(R (R Z6959 u24 24) u88 88),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u40 Z2050 40),Z3458⟩,⟨⟨Z183,Z5153,Z183,Z183⟩,⟨(R Z1195 u88 88),(R (R Z7506 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2313 109),Z3762⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5383 u102 102) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R Z1463 u91 91) u124 124),(R u49 Z2576 49),Z4534⟩,⟨⟨Z606,(R Z5633 u106 106),Z606,Z606⟩,(R u103 Z1796 103),(R u40 Z2843 40),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5043,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),(R (R Z7195 u16 16) u80 80),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2189,Z3563⟩,⟨⟨(R Z244 u77 77),(R Z5201 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1333,(R (R Z7667 u24 24) u88 88),Z1333,Z1333⟩,(R u126 (R u109 Z2365 109) 126),Z3861⟩,⟨⟨(R u65 Z452 65),(R Z5455 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1503 29),(R u60 Z2633 60),Z4695⟩,⟨⟨Z715,(R Z5734 u106 106),Z715,Z715⟩,(R u40 Z1829 40),(R u126 Z2979 126),(R (R Z4869 u102 102) u106 106)⟩⟩,⟨⟨⟨Z87,Z5082,Z87,Z87⟩,⟨(R u29 Z1044 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2242,Z3614⟩,⟨⟨(R Z296 u102 102),(R Z5240 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1359,(R u128 Z2473 128),Z4028⟩,⟨⟨(R Z508 u106 106),Z5499,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u93 Z1593 93),(R Z2679 u124 124),Z4757⟩,⟨⟨(R Z776 u77 77),(R Z5802 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1869 u104 104),(R u128 (R u126 Z3198 126) 128),Z4917⟩⟩,⟨⟨⟨Z139,Z5111,Z139,Z139⟩,⟨(R Z1142 u88 88),(R (R Z7444 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u60 Z2262 60),Z3707⟩,⟨⟨(R u103 Z333 103),(R Z5292 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u60 (R u27 Z1422 27) 60),(R u49 Z2524 49),(R Z4227 u106 106)⟩,⟨⟨(R Z559 u91 91),(R Z5568 u106 106),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u113 (R u65 Z1704 65) 113),Z2773,Z4789⟩,⟨⟨Z921,(R (R Z6823 u24 24) u88 88),Z921,Z921⟩,(R u103 Z2023 103),Z3335,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5012 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z988 u91 91),(R (R Z7108 u24 24) u88 88),(R Z988 u91 91),(R Z988 u91 91)⟩,(R u45 Z2095 45),Z3464⟩,⟨⟨Z187,(R Z5161 u102 102),Z187,Z187⟩,⟨(R Z1199 u88 88),(R (R Z7567 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2319 109),Z3767⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5408,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u29 Z1470 29),(R u49 Z2591 49),(R Z4555 u102 102)⟩,⟨⟨(R Z613 u80 80),Z5643,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 Z1808 103),(R u128 Z2868 128),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5059,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1023,Z1023⟩,Z2217,Z3570⟩,⟨⟨Z263,Z5211,Z263,Z263⟩,⟨Z1342,Z7688,Z1342,Z1342⟩,(R u45 Z2386 45),Z3875⟩,⟨⟨Z472,(R Z5464 u102 102),Z472,Z472⟩,(R u93 Z1527 93),(R u60 Z2648 60),Z4736⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5754 u102 102) u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u40 Z1835 40),(R (R (R u123 (R Z3048 u91 91) 123) u124 124) u127 127),(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5091,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u60 Z2248 60),Z3618⟩,⟨⟨Z300,(R Z5259 u102 102),Z300,Z300⟩,(R (R (R u27 Z1382 27) u31 31) u59 59),(R u113 Z2506 113),(R Z4087 u102 102)⟩,⟨⟨Z512,(R Z5533 u102 102),Z512,Z512⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u113 Z2708 113),Z4763⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5853,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R Z4928 u102 102)⟩⟩,⟨⟨⟨Z163,Z5121,Z163,Z163⟩,⟨Z1146,(R (R Z7449 u16 16) u80 80),Z1146,Z1146⟩,Z2286,Z3715⟩,⟨⟨Z340,Z5303,Z340,Z340⟩,(R u60 Z1426 60),(R u49 Z2532 49),(R Z4280 u102 102)⟩,⟨⟨(R Z564 u91 91),(R Z5599 u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1730,Z2787,Z4795⟩,⟨⟨Z927,Z6841,Z927,Z927⟩,(R (R u103 Z2027 103) u104 104),Z3382,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5017,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z7139,Z993,Z993⟩,Z2152,Z3506⟩,⟨⟨Z192,Z5178,Z192,Z192⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z7633 u24 24) u88 88),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R u45 Z2330 45),Z3806⟩,⟨⟨(R u1 Z408 1),Z5425,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1485 93),(R u113 Z2605 113),(R (R Z4595 u102 102) u106 106)⟩,⟨⟨(R Z617 u80 80),Z5712,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1818,(R u123 (R u113 Z2921 113) 123),(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5064 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z7356,Z1035,Z1035⟩,Z2224,Z3578⟩,⟨⟨Z276,Z5217,Z276,Z276⟩,⟨Z1348,Z7748,Z1348,Z1348⟩,(R u109 Z2409 109),Z3883⟩,⟨⟨Z488,(R (R Z5474 u102 102) u106 106),Z488,Z488⟩,(R u93 Z1531 93),Z2664,Z4741⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5768 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1852,(R u60 Z3068 60),Z4906⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1114,Z1114⟩,(R u60 Z2254 60),Z3642⟩,⟨⟨(R Z323 u39 39),Z5264,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u27 Z1414 27),(R u113 Z2511 113),(R Z4155 u102 102)⟩,⟨⟨Z534,(R Z5542 u102 102),Z534,Z534⟩,(R u128 Z1639 128),(R Z2731 u125 125),Z4773⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u40 Z1940 40),(R u128 (R u126 Z3305 126) 128),Z4933⟩⟩,⟨⟨⟨Z175,(R Z5139 u102 102),Z175,Z175⟩,⟨Z1161,(R (R Z7457 u16 16) u80 80),Z1161,Z1161⟩,(R (R Z2294 u106 106) u124 124),Z3733⟩,⟨⟨(R u103 Z344 103),Z5341,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u60 Z1432 60),(R u113 Z2552 113),Z4355⟩,⟨⟨Z589,(R Z5608 u102 102),Z589,Z589⟩,(R (R Z1759 u102 102) u106 106),(R Z2810 u39 39),Z4803⟩,⟨⟨Z933,(R (R Z6886 u16 16) u80 80),Z933,Z933⟩,(R u40 Z2042 40),Z3432,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5036 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1003,Z1003⟩,Z2159,Z3530⟩,⟨⟨(R u65 Z226 65),Z5194,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z7638 u24 24) u88 88),Z1307,Z1307⟩,(R u45 Z2336 45),Z3843⟩,⟨⟨(R u65 Z440 65),(R Z5434 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1493 93),(R u123 (R u113 Z2615 113) 123),(R Z4651 u106 106)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5720 u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u40 Z1823 40),(R u113 Z2939 113),(R Z4859 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5069,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,(R (R Z7402 u16 16) u80 80),Z1039,Z1039⟩,(R u123 Z2231 123),Z3594⟩,⟨⟨Z287,Z5230,Z287,Z287⟩,Z1355,(R u109 Z2421 109),Z3980⟩,⟨⟨Z499,(R Z5488 u106 106),Z499,Z499⟩,(R u126 (R u93 Z1535 93) 126),Z2673,Z4747⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5775,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1865 u104 104),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5106 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z7437 u16 16) u80 80),Z1127,Z1127⟩,(R u60 Z2258 60),Z3674⟩,⟨⟨Z329,Z5273,Z329,Z329⟩,(R u27 Z1418 27),(R u113 Z2515 113),Z4172⟩,⟨⟨Z545,(R Z5553 u102 102),Z545,Z545⟩,(R u49 (R u1 Z1678 1) 49),(R u126 Z2762 126),Z4779⟩,⟨⟨Z906,(R (R Z6784 u16 16) u80 80),Z906,Z906⟩,(R u103 Z2016 103),Z3318,(R Z4943 u102 102)⟩⟩,⟨⟨⟨Z179,Z5144,Z179,Z179⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z7474 u16 16) u80 80),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u45 Z2302 45),Z3756⟩,⟨⟨Z353,Z5367,Z353,Z353⟩,Z1453,(R u113 Z2557 113),Z4455⟩,⟨⟨Z599,Z5613,Z599,Z599⟩,(R (R Z1763 u102 102) u106 106),(R u103 Z2829 103),Z4809⟩,⟨⟨Z959,(R (R Z6936 u16 16) u80 80),Z959,Z959⟩,(R u40 Z2046 40),Z3452,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5005 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u91 91),(R (R Z6971 u24 24) u88 88),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u40 (R Z2053 u39 39) 40),Z3460⟩,⟨⟨Z184,(R (R Z5158 u102 102) u106 106),Z184,Z184⟩,⟨(R Z1196 u88 88),Z7522,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2314 109),Z3763⟩,⟨⟨Z380,(R Z5385 u102 102),Z380,Z380⟩,(R (R Z1464 u91 91) u124 124),(R u49 Z2578 49),Z4535⟩,⟨⟨Z607,(R Z5634 u106 106),Z607,Z607⟩,(R u103 Z1797 103),(R u40 Z2846 40),Z4821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5047,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,Z7248,Z1017,Z1017⟩,(R Z2210 u59 59),Z3564⟩,⟨⟨Z247,Z5202,Z247,Z247⟩,⟨Z1335,(R (R Z7669 u24 24) u88 88),Z1335,Z1335⟩,Z2382,Z3864⟩,⟨⟨(R Z455 u77 77),(R Z5457 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1505 29),(R u60 Z2643 60),Z4733⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5738,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u40 Z1830 40),(R u126 Z2990 126),(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5083,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2243,Z3615⟩,⟨⟨(R Z297 u102 102),Z5242,(R Z297 u102 102),(R Z297 u102 102)⟩,(R u27 Z1362 27),(R (R Z2483 u80 80) u104 104),Z4031⟩,⟨⟨(R Z509 u106 106),(R Z5514 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1604 u91 91) u127 127),(R Z2680 u124 124),Z4758⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1870 u104 104),(R u126 (R Z3209 u125 125) 126),Z4922⟩⟩,⟨⟨⟨Z141,Z5117,Z141,Z141⟩,⟨(R Z1143 u88 88),(R (R Z7446 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2273,Z3708⟩,⟨⟨Z334,(R Z5293 u106 106),Z334,Z334⟩,(R u60 (R u27 Z1423 27) 60),(R u49 Z2525 49),Z4235⟩,⟨⟨(R Z561 u91 91),Z5572,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u113 (R u65 Z1705 65) 113),(R u126 Z2775 126),(R Z4790 u102 102)⟩,⟨⟨Z922,Z6829,Z922,Z922⟩,(R (R u103 Z2024 103) u104 104),Z3337,(R Z4957 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5014 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z7111 u24 24) u88 88),Z989,Z989⟩,(R u109 Z2121 109),Z3465⟩,⟨⟨Z188,(R Z5172 u106 106),Z188,Z188⟩,⟨Z1254,(R (R Z7568 u24 24) u88 88),Z1254,Z1254⟩,(R u109 Z2322 109),Z3773⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5421,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u29 Z1477 29),(R u113 Z2602 113),(R Z4562 u106 106)⟩,⟨⟨(R Z614 u80 80),(R Z5708 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u103 Z1809 103),(R u128 Z2871 128),Z4833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5060,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R (R Z7296 u16 16) u80 80),Z1029,Z1029⟩,Z2220,Z3572⟩,⟨⟨Z264,Z5212,Z264,Z264⟩,⟨Z1343,Z7691,Z1343,Z1343⟩,(R u63 (R u45 Z2394 45) 63),Z3880⟩,⟨⟨Z475,(R Z5466 u106 106),Z475,Z475⟩,(R u93 Z1528 93),Z2651,Z4737⟩,⟨⟨(R Z722 u77 77),(R Z5755 u102 102),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u40 Z1836 40),(R (R (R u123 (R Z3050 u91 91) 123) u124 124) u127 127),(R Z4885 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5092,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u60 Z2250 60),Z3619⟩,⟨⟨Z306,(R Z5261 u106 106),Z306,Z306⟩,(R (R (R u27 Z1383 27) u31 31) u59 59),(R u113 Z2507 113),(R Z4095 u106 106)⟩,⟨⟨(R u27 Z518 27),(R Z5535 u106 106),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u113 Z2714 113),Z4764⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u40 Z1925 40),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4930 u106 106)⟩⟩,⟨⟨⟨Z172,Z5122,Z172,Z172⟩,⟨(R Z1147 u88 88),(R (R Z7454 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R Z2289 u106 106) u124 124),Z3716⟩,⟨⟨(R u103 Z341 103),(R Z5318 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u60 Z1428 60),(R u113 Z2549 113),(R Z4286 u106 106)⟩,⟨⟨Z565,Z5602,Z565,Z565⟩,Z1735,(R u63 Z2796 63),Z4799⟩,⟨⟨Z930,Z6842,Z930,Z930⟩,(R (R u103 Z2028 103) u104 104),Z3385,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5022 u102 102) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R (R Z7173 u16 16) u80 80),Z997,Z997⟩,Z2156,Z3512⟩,⟨⟨Z193,Z5179,Z193,Z193⟩,⟨(R u93 Z1286 93),(R (R Z7634 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2331 45),Z3825⟩,⟨⟨(R u1 Z420 1),Z5426,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u93 Z1486 93),(R u123 (R u113 Z2612 113) 123),(R Z4599 u102 102)⟩,⟨⟨Z671,Z5713,Z671,Z671⟩,(R u40 Z1819 40),(R u113 Z2927 113),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5066 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z7364,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u123 Z2225 123),Z3589⟩,⟨⟨Z281,Z5225,Z281,Z281⟩,⟨Z1349,Z7756,Z1349,Z1349⟩,(R u109 (R u103 Z2410 103) 109),Z3884⟩,⟨⟨Z491,(R Z5475 u102 102),Z491,Z491⟩,(R u93 Z1532 93),Z2666,(R Z4742 u102 102)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5769 u106 106),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,Z1853,(R u60 Z3072 60),Z4907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5097,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2255,Z3644⟩,⟨⟨(R Z324 u39 39),(R Z5268 u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,(R u27 Z1415 27),(R u113 Z2512 113),(R Z4163 u106 106)⟩,⟨⟨Z539,(R Z5544 u106 106),Z539,Z539⟩,(R (R Z1653 u80 80) u88 88),Z2734,Z4774⟩,⟨⟨Z883,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z883,Z883⟩,Z1943,(R u128 (R u126 Z3306 126) 128),Z4939⟩⟩,⟨⟨⟨Z176,(R Z5141 u106 106),Z176,Z176⟩,⟨Z1167,(R (R Z7468 u16 16) u80 80),Z1167,Z1167⟩,(R u45 Z2297 45),Z3735⟩,⟨⟨(R u103 Z345 103),Z5347,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u60 Z1433 60),(R u113 Z2554 113),Z4383⟩,⟨⟨(R Z591 u16 16),(R Z5610 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1760 u102 102) u106 106),(R u103 Z2816 103),(R Z4804 u102 102)⟩,⟨⟨Z934,(R (R Z6920 u24 24) u88 88),Z934,Z934⟩,(R u40 Z2043 40),Z3434,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5037 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R (R Z7191 u16 16) u80 80),Z1004,Z1004⟩,Z2160,Z3531⟩,⟨⟨(R u65 Z227 65),Z5197,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R (R Z7643 u24 24) u88 88),Z1328,Z1328⟩,(R u45 Z2338 45),Z3854⟩,⟨⟨(R u65 Z441 65),(R Z5436 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u123 (R u113 Z2616 113) 123),(R Z4655 u106 106)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5721 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u40 Z1824 40),Z2946,(R Z4861 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5078,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R (R Z7405 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2233,Z3595⟩,⟨⟨Z290,Z5236,Z290,Z290⟩,Z1356,(R u109 (R u103 Z2423 103) 109),Z4008⟩,⟨⟨Z502,(R Z5489 u106 106),Z502,Z502⟩,(R u126 (R u93 Z1536 93) 126),(R Z2675 u124 124),Z4751⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5779,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1866 u104 104),(R (R u60 Z3078 60) u64 64),(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5108 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z7438 u16 16) u80 80),Z1128,Z1128⟩,(R u60 Z2259 60),Z3675⟩,⟨⟨(R u103 Z330 103),(R (R Z5278 u102 102) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u27 Z1419 27),(R u113 Z2518 113),Z4175⟩,⟨⟨Z547,(R Z5554 u102 102),Z547,Z547⟩,(R u49 (R u1 Z1679 1) 49),Z2764,Z4780⟩,⟨⟨Z907,(R (R Z6787 u16 16) u80 80),Z907,Z907⟩,(R u103 Z2019 103),Z3321,Z4947⟩⟩,⟨⟨⟨Z180,(R Z5148 u102 102),Z180,Z180⟩,⟨Z1190,(R (R Z7476 u16 16) u80 80),Z1190,Z1190⟩,(R u45 Z2303 45),Z3758⟩,⟨⟨(R u40 Z357 40),Z5368,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1456,(R u113 Z2558 113),Z4513⟩,⟨⟨Z600,(R (R Z5618 u102 102) u106 106),Z600,Z600⟩,(R Z1786 u39 39),(R u103 Z2832 103),Z4815⟩,⟨⟨Z968,(R (R Z6939 u16 16) u80 80),Z968,Z968⟩,(R u40 Z2047 40),Z3454,Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R (R Z6976 u24 24) u88 88),Z985,Z985⟩,(R u45 Z2084 45),Z3462⟩,⟨⟨Z185,(R Z5159 u102 102),Z185,Z185⟩,⟨(R Z1197 u88 88),Z7525,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2315 109),Z3764⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5386 u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R Z1465 u124 124),(R u49 Z2579 49),Z4536⟩,⟨⟨Z611,Z5638,Z611,Z611⟩,(R u103 Z1798 103),(R u40 Z2852 40),Z4827⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5057,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z7251,Z1018,Z1018⟩,(R Z2212 u59 59),Z3566⟩,⟨⟨Z261,Z5203,Z261,Z261⟩,⟨Z1336,(R (R Z7673 u24 24) u88 88),Z1336,Z1336⟩,(R u45 Z2383 45),Z3866⟩,⟨⟨Z459,Z5458,Z459,Z459⟩,(R u29 Z1506 29),(R u60 Z2645 60),Z4734⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5739,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u40 Z1831 40),(R (R Z2996 u106 106) u124 124),(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5088,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 Z2245 60),Z3616⟩,⟨⟨(R Z298 u102 102),Z5243,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u27 Z1363 27),(R u49 Z2490 49),Z4058⟩,⟨⟨(R Z510 u106 106),Z5516,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1606,(R u49 Z2682 49),(R Z4759 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1871,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4926⟩⟩,⟨⟨⟨Z158,(R Z5118 u102 102),Z158,Z158⟩,⟨(R Z1144 u88 88),(R (R Z7447 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2275,Z3710⟩,⟨⟨(R u103 Z335 103),(R Z5294 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1424,(R u49 Z2529 49),Z4239⟩,⟨⟨(R Z562 u91 91),Z5577,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1723,(R u126 Z2778 126),(R Z4792 u106 106)⟩,⟨⟨Z923,Z6830,Z923,Z923⟩,(R (R u103 Z2025 103) u104 104),Z3339,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5015,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z7128,Z991,Z991⟩,(R u109 Z2122 109),Z3488⟩,⟨⟨Z189,(R Z5173 u106 106),Z189,Z189⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z7571 u24 24) u88 88),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3794⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5422 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R u123 (R u113 Z2603 113) 123),Z4575⟩,⟨⟨Z615,(R Z5710 u106 106),Z615,Z615⟩,(R u103 Z1810 103),(R u128 Z2877 128),Z4834⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z7297 u16 16) u80 80),Z1030,Z1030⟩,(R u123 Z2221 123),Z3574⟩,⟨⟨Z267,(R Z5213 u102 102),Z267,Z267⟩,⟨Z1344,Z7699,Z1344,Z1344⟩,(R u45 Z2395 45),Z3881⟩,⟨⟨Z478,Z5467,Z478,Z478⟩,(R u93 Z1529 93),Z2660,Z4738⟩,⟨⟨Z724,(R Z5756 u102 102),Z724,Z724⟩,(R u40 Z1837 40),(R u60 Z3066 60),Z4894⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5093 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1091,Z1091⟩,(R u60 Z2252 60),Z3620⟩,⟨⟨Z308,Z5262,Z308,Z308⟩,(R (R (R u27 Z1385 27) u31 31) u59 59),(R u113 Z2508 113),Z4103⟩,⟨⟨(R u27 Z522 27),Z5536,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u113 Z2719 113),Z4768⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6719 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u40 Z1936 40),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4931⟩⟩,⟨⟨⟨Z173,Z5123,Z173,Z173⟩,⟨Z1148,(R (R Z7455 u16 16) u80 80),Z1148,Z1148⟩,(R (R Z2291 u106 106) u124 124),Z3719⟩,⟨⟨(R u103 Z342 103),Z5322,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u60 Z1429 60),(R u113 Z2550 113),(R Z4335 u102 102)⟩,⟨⟨Z567,Z5603,Z567,Z567⟩,Z1736,(R u63 Z2802 63),Z4800⟩,⟨⟨Z931,Z6863,Z931,Z931⟩,(R u103 Z2029 103),Z3395,(R Z4970 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5024 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R Z7188 u16 16) u80 80),Z998,Z998⟩,Z2157,Z3527⟩,⟨⟨(R u1 Z195 1),Z5183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z7636 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2333 45),Z3829⟩,⟨⟨(R u1 Z421 1),Z5432,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u93 Z1489 93),(R u113 Z2613 113),(R Z4603 u102 102)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5718 u102 102) u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1821,(R u113 Z2928 113),Z4854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5067,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R (R Z7398 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u123 Z2229 123),Z3591⟩,⟨⟨Z284,(R Z5226 u102 102),Z284,Z284⟩,⟨Z1353,Z7784,Z1353,Z1353⟩,(R u109 Z2412 109),Z3885⟩,⟨⟨Z496,(R Z5476 u102 102),Z496,Z496⟩,(R u126 (R u93 Z1533 93) 126),Z2667,(R Z4744 u106 106)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z5770 u106 106),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,Z1854,(R (R u60 (R Z3074 u59 59) 60) u64 64),Z4910⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5098,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u60 Z2256 60),Z3651⟩,⟨⟨(R Z325 u39 39),(R Z5270 u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,(R u27 Z1416 27),(R u113 Z2513 113),Z4170⟩,⟨⟨Z542,Z5546,Z542,Z542⟩,(R u49 (R u1 Z1669 1) 49),Z2750,(R Z4775 u102 102)⟩,⟨⟨Z894,(R (R Z6782 u16 16) u80 80),Z894,Z894⟩,Z1949,(R u128 Z3310 128),Z4941⟩⟩,⟨⟨⟨Z177,Z5142,Z177,Z177⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z7469 u16 16) u80 80),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u45 Z2298 45),Z3737⟩,⟨⟨(R u103 Z346 103),(R Z5364 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1450,(R u113 Z2555 113),Z4403⟩,⟨⟨Z593,Z5611,Z593,Z593⟩,(R Z1761 u102 102),(R u103 Z2819 103),(R Z4806 u106 106)⟩,⟨⟨Z936,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z936,Z936⟩,(R u40 Z2044 40),Z3437,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5038 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R Z7192 u16 16) u80 80),Z1009,Z1009⟩,Z2161,Z3536⟩,⟨⟨(R u65 Z232 65),Z5198,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R (R Z7647 u24 24) u88 88),Z1329,Z1329⟩,(R u126 (R u109 Z2358 109) 126),Z3859⟩,⟨⟨(R u65 Z446 65),Z5438,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1501 29),(R u113 Z2617 113),(R Z4659 u106 106)⟩,⟨⟨(R Z696 u13 13),(R Z5732 u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u40 Z1825 40),(R u60 Z2962 60),Z4863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5079 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),(R (R Z7406 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u123 Z2235 123),Z3596⟩,⟨⟨Z294,Z5237,Z294,Z294⟩,Z1357,Z2435,Z4011⟩,⟨⟨Z506,(R Z5490 u106 106),Z506,Z506⟩,(R u93 Z1581 93),(R Z2676 u124 124),Z4753⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5797 u102 102) u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1867 u104 104),(R u128 (R u126 Z3195 126) 128),Z4915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5109,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,(R (R Z7440 u16 16) u80 80),Z1131,Z1131⟩,Z2260,Z3689⟩,⟨⟨Z331,(R Z5280 u102 102),Z331,Z331⟩,(R u60 (R u27 Z1420 27) 60),(R u113 Z2519 113),Z4190⟩,⟨⟨Z551,(R Z5566 u106 106),Z551,Z551⟩,(R u113 (R u65 Z1695 65) 113),(R u126 Z2769 126),Z4785⟩,⟨⟨Z908,(R (R Z6818 u24 24) u88 88),Z908,Z908⟩,(R u103 Z2021 103),Z3325,Z4948⟩⟩,⟨⟨⟨Z181,(R Z5150 u106 106),Z181,Z181⟩,⟨Z1192,(R (R Z7489 u24 24) u88 88),Z1192,Z1192⟩,(R u45 Z2306 45),Z3759⟩,⟨⟨(R u40 Z360 40),(R Z5373 u102 102),(R u40 Z360 40),(R u40 Z360 40)⟩,(R (R Z1461 u91 91) u124 124),Z2574,Z4515⟩,⟨⟨Z601,(R Z5620 u102 102),Z601,Z601⟩,(R Z1788 u39 39),(R Z2835 u127 127),Z4816⟩,⟨⟨Z969,(R (R Z6941 u16 16) u80 80),Z969,Z969⟩,(R u40 Z2048 40),Z3455,Z4987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21543 ok21543)
