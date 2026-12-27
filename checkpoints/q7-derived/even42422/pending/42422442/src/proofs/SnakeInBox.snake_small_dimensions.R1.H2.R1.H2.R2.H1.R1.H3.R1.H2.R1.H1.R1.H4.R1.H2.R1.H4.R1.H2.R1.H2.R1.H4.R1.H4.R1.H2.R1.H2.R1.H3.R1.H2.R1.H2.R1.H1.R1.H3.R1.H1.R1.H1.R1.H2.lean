import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32129 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1080958476085461008) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 100067235512366) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 9002758780282980319240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9740205152082650513412) (lf 136350381572112) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 6641584558137745408030) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 8855392017465150701620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528306044981) (lf 81373390077966) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10109185075051545919507) (lf 1008905279020490804) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12416639155) (lf 7822194198753371848744) (lf 12416639155) (lf 12416639155)) (node (lf 14967038111) (lf 16107044928) (lf 14967038111) (lf 14967038111)) (node (lf 208915598770268) (lf 9002758795676143108132) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 139652204838996) (lf 1892551) (lf 1892551)) (node (lf 3195173) (lf 114362363281476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 12080021520) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 116559910174766) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 114358336749576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624270987) (lf 954852741804097566) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 1540282755446358086) (lf 1116992771199598646) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 136905641205973) (lf 129751902421006) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 548928) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 8855247895680004816936) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1135043453861691456) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1144030864524427348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 9371756731943835041836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 8855401042256591503444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359023) (lf 1622086) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 131948912050192) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 8855256909476329340980) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 81373255860236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567463469188) (lf 1134999476013858856) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864341) (lf 918821190502973470) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 117659958689846) (lf 1827027) (lf 1827027)) (node (lf 17114800359) (lf 108861583835156) (lf 17114800359) (lf 17114800359))) (node (node (lf 12282224791) (lf 13422362691) (lf 12282224791) (lf 12282224791)) (node (lf 16711622825) (lf 1008898681950699560) (lf 16711622825) (lf 16711622825)) (node (lf 7315726437) (lf 9371900862525073948744) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 129753513033766) (lf 3260681) (lf 3260681))) (node (node (lf 25841275035655) (lf 1144052854756982908) (lf 25841275035655) (lf 25841275035655)) (node (lf 1646665) (lf 9150485875051465343020) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 9372026976508780085344) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473729) (lf 1900648) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 92369915805712) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1135019264605519888) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 9371846808334429126708) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 9002839847275296391180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206178758790) (lf 810743601377476654) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 136350046027806) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980386013) (lf 918844280247222336) (lf 16980386013) (lf 16980386013)) (node (lf 1117025763931635894) (lf 7674737329858134196246) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 101165137297544) (lf 1117004870861127756) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 9371864816135868874792) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813)) (node (lf 3211543) (lf 114361557975096) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360903) (lf 819747494782369808) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 8265096202707324796972) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930661) (lf 8559928836122088685576) (lf 68727060930661) (lf 68727060930661)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 810743593928343568) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 42336231399437) (lf 11677466670) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 8560117987306438590472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261111943) (lf 139648916504592) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 7527028273677414498334) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 9371909858729212428340) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582258228) (lf 90169483231246) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161207443) (lf 1144013272338382900) (lf 14161207443) (lf 14161207443)) (node (lf 12282388647) (lf 9297933724652820332584) (lf 12282388647) (lf 12282388647)) (node (lf 1585320401457348688) (lf 1008922871206674496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104597409980) (lf 9002839860469435924516) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 95669054717996) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243881) (lf 138552827412566) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162407) (lf 134153572876356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 1144013269854748688) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 136351119769646) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 127552476479496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957195) (lf 1116999920575774750) (lf 1140957195) (lf 1140957195)) (node (lf 12282405043) (lf 7527082316872943042590) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 7896107283534492270646) (lf 14430134423) (lf 14430134423)) (node (lf 139104664461493) (lf 129751902421006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 117658683621440) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 7379517376979811090472) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876131) (lf 7822338331533634011208) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 101166210285606) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 1144031966183538774) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 900814488306450476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 9298167936022699835476) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 127557308317776) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351139264859291660) (lf 918844280247222288) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62128917192781) (lf 954862082686713908) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 82472767504396) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112161729912964) (lf 819749701120606252) (lf 112161729912964) (lf 112161729912964)) (node (lf 11363716797751741530132) (lf 1116979577060065310) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 138550679928886) (lf 1810525) (lf 1810525)) (node (lf 16711999671) (lf 129752305074196) (lf 16711999671) (lf 16711999671))) (node (node (lf 14429905047) (lf 963880284506996808) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 7527172394363048755240) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 9371909869724328706120) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 9003056034351061729318) (lf 3293453) (lf 3293453))) (node (node (lf 56627600613383) (lf 810734797835190288) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729796874311) (lf 8265060173910305767468) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 9298276037806919712880) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 1998964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 109955994902544) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 15033171984) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429430984) (lf 8855355988668131672116) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 1008913530592428078) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 9298113863140357341214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232471756) (lf 1080973869248479296) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66528306077753) (lf 8560226081394077073430) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 19059671052) (lf 14228414548) (lf 19059671052) (lf 19059671052)) (node (lf 17114325151) (lf 136350717116456) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 9371909871923351961676) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 134152767569976) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 11274616848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 8855446056262632734764) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 82472499068936) (lf 68726792233005) (lf 68726792233005)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 954858784151683088) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 1144009971319963694) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900812293645844612) (lf 810737553727979550) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174669993) (lf 774706001621647390) (lf 16174669993) (lf 16174669993)) (node (lf 134704470204565) (lf 9371954894725486215220) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 101164599672846) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3556941843) (lf 13087719478) (lf 3556941843) (lf 3556941843)) (node (lf 12819292311) (lf 9371729708147047514152) (lf 12819292311) (lf 12819292311)) (node (lf 15101305041) (lf 1144030862041055296) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 108862657576996) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 810742495222071340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 138553498501216) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 134153572876356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 12214255632) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 8265105211006091182126) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 5460875833932270125068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167521805) (lf 774711505823563816) (lf 5167521805) (lf 5167521805)) (node (lf 16308953267) (lf 9297969747952281223198) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 9371846809433940754486) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 6789140490831622602772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447049751) (lf 123151745310784) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 8264961092519480180776) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892515) (lf 123158724870216) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 1135030259721961507) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 1008900880973955116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 9372026969911710318676) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277113) (lf 1704016) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 15906218155) (lf 1080973869248479248) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 1135006070465888308) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194349) (lf 8707601870102859120652) (lf 16175194349) (lf 16175194349))) (node (node (lf 25839664226311) (lf 954857689941966892) (lf 25839664226311) (lf 25839664226311)) (node (lf 99517816152213) (lf 109961766567966) (lf 99517816152213) (lf 99517816152213)) (node (lf 794717) (lf 9150539923744552026166) (lf 794717) (lf 794717)) (node (lf 16309215415) (lf 134150351650836) (lf 16309215415) (lf 16309215415))) (node (node (lf 118209782210711) (lf 13691805772) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 9298059825442386935848) (lf 1564843) (lf 1564843)) (node (lf 15906709733) (lf 9372081006510169096264) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 107764488110136) (lf 3408145) (lf 3408145))) (node (node (lf 88858040197222780681601030) (lf 918821190502694928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 9371864818334892130348) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 6124949611188743929864) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 1597456) (lf 13356032135) (lf 13356032135)) (node (lf 1360147563759878158) (lf 17046683664) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16309199059) (lf 116560312827956) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 900827139937992756) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 1008918473160097856) (lf 6510338079) (lf 6510338079)) (node (lf 16712114409) (lf 130851950936086) (lf 16712114409) (lf 16712114409))) (node (node (lf 157236471259158) (lf 14362001475) (lf 157236471259158) (lf 157236471259158)) (node (lf 21475369016) (lf 8855392010868080934952) (lf 21475369016) (lf 21475369016)) (node (lf 6912794663) (lf 9371954907919625748556) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845))) (node (node (lf 1384489) (lf 1144006672784883728) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9150666019036560490540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 7305649318299359805448) (lf 132507057873069) (lf 132507057873069)) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 819754091852234768) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 112161863598126) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 900827138461597726) (lf 9597722763) (lf 9597722763)) (node (lf 16107552940) (lf 8264916051025648255006) (lf 16107552940) (lf 16107552940)) (node (lf 1098995421161226388) (lf 918834384642506806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 114358739402766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 7527082322370501181480) (lf 35737953558581) (lf 35737953558581)) (node (lf 827427) (lf 1135030259721961536) (lf 827427) (lf 827427)) (node (lf 210015244632158) (lf 129753378816036) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 55528894341157) (lf 1008922877850550356) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 139654083887216) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 127556637229126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 1144014369366392848) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 7379517383576880857140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341934) (lf 6051198665889813790732) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5167751181) (lf 92369916002344) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 8855256897381701435422) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154291384394) (lf 9150503894947532996662) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9298276040562678857908) (lf 6789149498030877360148) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546515) (lf 138549404860480) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 900812289283194920) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 139651399532616) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1117024659922944112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 1144008871808335916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835670185) (lf 9298167937122211463254) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 134154378182736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 10939293760) (lf 2617434119) (lf 2617434119)) (node (lf 12684992653) (lf 13690830864) (lf 12684992653) (lf 12684992653)) (node (lf 101553901350691461164236816) (lf 7896107282434980642868) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 7231952416195958210572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961448974183116652550) (lf 1080958479508570156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 116558836432926) (lf 101716973625493) (lf 101716973625493)) (node (lf 761933) (lf 9298167919530025418806) (lf 761933) (lf 761933)) (node (lf 15503909047) (lf 101165136543766) (lf 15503909047) (lf 15503909047))) (node (node (lf 1515671) (lf 1008918473160097859) (lf 1515671) (lf 1515671)) (node (lf 16980091061) (lf 8265060171711282511912) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 131955086458956) (lf 16443613413) (lf 16443613413)) (node (lf 3358995) (lf 108863999754296) (lf 3358995) (lf 3358995))) (node (node (lf 100617059377319) (lf 1134993975837704208) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 131952938975276) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 76974940848136) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3293511))) (node (node (node (lf 40133315338245) (lf 117658683621392) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040452267) (lf 1144030862041055248) (lf 16040452267) (lf 16040452267)) (node (lf 8929188018558074372242) (lf 136351522422836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415253) (lf 127552744914956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1225023080250834952) (lf 954862087988478004) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1396146674501828646) (lf 6715389554328785485864) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 15101321431) (lf 1144026463994478656) (lf 15101321431) (lf 15101321431)) (node (lf 136905574121656) (lf 6789149506826970382372) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14966579343) (lf 15033172035) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 8855401018067335692328) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 123159530176596) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 9002902928456405270596) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174537) (lf 94562295316496) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 6789149491433807593480) (lf 139104396091621) (lf 139104396091621)) (lf 3391835))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1116987273641295888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 8264961095818015064110) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 91268592222216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9740205152083120300038) (lf 136352529055760) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452239) (lf 6715371534432717832222) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879316) (lf 9371900851529957670964) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528305913909) (lf 81373390077966) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 12013707411) (lf 12013707411)) (node (lf 12819308727) (lf 8264916056523206393896) (lf 12819308727) (lf 12819308727)) (node (lf 17114587295) (lf 16643981376) (lf 17114587295) (lf 17114587295)) (node (lf 1711436585663037532) (lf 91270471270436) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9372026945722454507560) (lf 1663171) (lf 1663171)) (node (lf 1892519) (lf 123159664394326) (lf 1892519) (lf 1892519)) (node (lf 3260709) (lf 127556503011396) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 954862082686615568) (lf 15637749897) (lf 15637749897)) (node (lf 130305886871693) (lf 117659421818926) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 127552476479496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624500363) (lf 963859941058854942) (lf 13624500363) (lf 13624500363)) (node (lf 3691405331) (lf 95668115193886) (lf 3691405331) (lf 3691405331)) (node (lf 1540282755446358038) (lf 1135007169977516086) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 136905641205941) (lf 134149948997646) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295670933) (lf 1597504) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136297) (lf 9150395800859894513704) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 1144050653250650176) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 129753378816036) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 1117010366271782998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 7527091331768779194412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915945) (lf 9371909876321398472788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277107) (lf 129755660517446) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 136347495432208) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 900818886352961588) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 8559955859918876213260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112159649513604) (lf 1135014319756378152) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987297813) (lf 10603724830) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019)) (node (lf 17114800343) (lf 114359142055956) (lf 17114800343) (lf 17114800343))) (node (node (lf 14429708439) (lf 13423370312) (lf 14429708439) (lf 14429708439)) (node (lf 1116994424628740264) (lf 1080956277062369320) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7047258181) (lf 8265105225299742343240) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 130853024677926) (lf 3293449) (lf 3293449))) (node (node (lf 56628003282983) (lf 1144052856904466556) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579047833768) (lf 9298276029010826690656) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506497) (lf 130857722298476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 98966985670672) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1144026463994478608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 112162266251316) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 101164465455116) (lf 7852679251) (lf 7852679251))) (node (node (lf 86871016292486) (lf 95668450885678) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 13422362688) (lf 14832804045) (lf 14832804045)) (node (lf 1144050660230742198) (lf 108861718052886) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 19059081228) (lf 1135019267223158860) (lf 19059081228) (lf 19059081228)) (node (lf 17114325175) (lf 116559507521576) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 9150539935839179931724) (lf 15369543845) (lf 15369543845)) (node (lf 3277079) (lf 127555697705016) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 92363272028176) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 8855392013067104190508) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 9002650693891923230728) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 95661806960656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59928551710733) (lf 954858784151830574) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 9002839845076273135624) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11342520453) (lf 139651063988240) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 92369580261406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 8855446060660679245876) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434528969722038816768052) (lf 91268994875406) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161436819) (lf 100066497396790) (lf 14161436819) (lf 14161436819)) (node (lf 12282388631) (lf 9371720700947792756776) (lf 12282388631) (lf 12282388631)) (node (lf 193520556818512) (lf 1080980466318344256) (lf 193520556818512) (lf 193520556818512)) (node (lf 139104597278908) (lf 101166076067876) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 8264925065921484406828) (lf 46734143692805) (lf 46734143692805)) (node (lf 66527500738601) (lf 139652339056726) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211559) (lf 1605700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 3154468875) (lf 100059853537296) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 138550143057966) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 129751499767816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3020005387) (lf 1134996726899245086) (lf 3020005387) (lf 3020005387)) (node (lf 12148170899) (lf 98966650126366) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 8265042165009354391606) (lf 14967038151) (lf 14967038151)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650327059) (lf 117660831105088) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023593) (lf 7527091329569755938856) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 8855355999663247949896) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 8560118003799113007142) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 1117015860944044067) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 918828887084367916) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 9371954912317672259668) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 129756331606096) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 1351139264859242508) (lf 13422362640) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53331750395921) (lf 1008905279020466228) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792527921232) (lf 6789140486433576091660) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1171471) (lf 94568939257900) (lf 1171471) (lf 1171471)) (node (lf 11363716796102272647188) (lf 1134993975837982750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749)) (node (lf 16711868599) (lf 130851816718356) (lf 16711868599) (lf 16711868599))) (node (node (lf 118208171532435) (lf 13690830883) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 109962437656616) (lf 1548467) (lf 1548467)) (node (lf 7852564549) (lf 9371954905720602493000) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 127554489745446) (lf 3244303) (lf 3244303))) (node (node (lf 30239724199943) (lf 819741997224149008) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 8855355984270085161004) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 9372081032898448162936) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 134155988795496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 112163272884240) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 16107044880) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9150503893848021368884) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 9298122870339612098590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 1135017065582231616) (lf 1826911) (lf 1826911)) (node (lf 1693419988130267192) (lf 114359276273686) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 156136825323532) (lf 14227767363) (lf 156136825323532) (lf 156136825323532)) (node (lf 1144019320927797406) (lf 138549740404776) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047274535) (lf 8855446073854818779212) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 1507384) (lf 3440925) (lf 3440925))) (node (node (lf 8486285992611741450374) (lf 954855485616750608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 9150593961442522431532) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 9002686722688942260232) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1080959575597105168) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 109962840309806) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 107761266884616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 819744752982736926) (lf 1138699) (lf 1138699)) (node (lf 16174653609) (lf 7379472335485979164702) (lf 16174653609) (lf 16174653609)) (node (lf 1098999269653364932) (lf 9298239976024551850036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 101164599672846) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3556941829) (lf 954863187500105782) (lf 3556941829) (lf 3556941829)) (node (lf 12282290327) (lf 6715425583125804515368) (lf 12282290327) (lf 12282290327)) (node (lf 123709958095056) (lf 1008923970718318656) (lf 123709958095056) (lf 123709958095056)) (node (lf 25636626542) (lf 108862657576996) (lf 25636626542) (lf 25636626542))) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7379508371979579588652) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 139653010145376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 114362497499206) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 954863182198259728) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9150593962542034059310) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374758) (lf 6789041407241773760524) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 42334217707533) (lf 810740302842593320) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 9371756724247253647390) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 112162400469046) (lf 778333) (lf 778333)) (node (lf 9298276040563618382004) (lf 90169885884436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256632915856606773254) (lf 123158389325888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 8855256902879259574312) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 131954818023496) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 1135030262339436640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1080958476085624876) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 9372062998708729348180) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 127557308317776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 12684992677) (lf 1117002666804314128) (lf 12684992677) (lf 12684992677)) (node (lf 62127843385361) (lf 1144013269854847028) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 9002749775282748817420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 25840603766799) (lf 963864889196724268) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 7822320294045380313118) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 9298113876334496874550) (lf 8389369941) (lf 8389369941)) (node (lf 17114652887) (lf 90170020102166) (lf 17114652887) (lf 17114652887))) (node (node (lf 7896026205551422750854) (lf 954875284275494988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 9371846801737359360040) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 116561923440716) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 8707746009480191049784) (lf 3457297) (lf 3457297))) (node (node (lf 88859811084653856798556166) (lf 10603446288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 116559775957036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 6789032397843495747592) (lf 16040943819) (lf 16040943819)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 116553869975568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1360147563759845390) (lf 1080980466318344208) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14295916691) (lf 117659824472116) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 918833290969448500) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 9298275992726942973982) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 1080976068271767616) (lf 8523604055) (lf 8523604055)) (node (lf 16712114361) (lf 134150485868566) (lf 16712114361) (lf 16712114361))) (node (node (lf 157236471259150) (lf 14362894422) (lf 157236471259150) (lf 157236471259150)) (node (lf 2621505) (lf 9150539916047970631720) (lf 2621505) (lf 2621505)) (node (lf 16040927463) (lf 9298276018015710412876) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 783720896249823248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044945627757707400) (lf 9372026947921477763116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 90169080578056) (lf 139104127639757) (lf 139104127639757)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 98960341893136) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323595) (lf 8265060175009817395246) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574823) (lf 114358336749576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (node (lf 16107552936) (lf 8855211861385427648542) (lf 16107552936) (lf 16107552936)) (node (lf 9003002017000365523092) (lf 12214337590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 9002947934765865107470) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 1144014371850010678) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 98967321215016) (lf 31339772813353) (lf 31339772813353)) (node (lf 942183) (lf 1144037459110920256) (lf 942183) (lf 942183)) (node (lf 17114718431) (lf 1343524) (lf 17114718431) (lf 17114718431))) (node (node (lf 88253503491431971867082756) (lf 1080980471888609364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 8264952087519248678956) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 138555109113976) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 129755660517446) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 112155286831120) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 7527091336166825705524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 6124985642184786214924) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81000834017446539126980612) (lf 954855490918711336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 9150404802561591132190) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 9298077847537477845046) (lf 1827037) (lf 1827037)) (node (lf 17114800371) (lf 91269397528596) (lf 17114800371) (lf 17114800371))) (node (node (lf 12282159251) (lf 139648916504640) (lf 12282159251) (lf 12282159251)) (node (lf 12416622761) (lf 918826688061112360) (lf 12416622761) (lf 12416622761)) (node (lf 1990819) (lf 8265096218100487585864) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1135039058432458864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 7527172396562072010796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 9372062999808240975958) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 129757942218856) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 116559171977283) (lf 4764917767) (lf 4764917767)) (node (lf 15906349229) (lf 954875276826345488) (lf 15906349229) (lf 15906349229)) (node (lf 123709085556937) (lf 8265042163909842763828) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 7674674273965792755724) (lf 16175177961) (lf 16175177961))) (node (node (lf 9961448981879698046982) (lf 1116987276527599660) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 1024093) (lf 9371954895824997842998) (lf 1024093) (lf 1024093)) (node (lf 1144050661036179670) (lf 7305793441184017317910) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 1220745) (lf 1008918479804039244) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 8855355982071061905448) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 136353133035596) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 114361557975096) (lf 3195157) (lf 3195157))) (node (node (lf 96218610196615) (lf 1144001175226662928) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 136350985551916) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 123156241842192) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226791) (lf 1135043453861691408) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 138550545711156) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 129751768203276) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 963869287243235380) (lf 1543675923) (lf 1543675923)) (node (lf 1396146674501828630) (lf 774711499179786280) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 17114603743) (lf 14227767360) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 91270471270436) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552427150) (lf 15033983072) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 614467) (lf 9150593959243499175976) (lf 614467) (lf 614467)) (node (lf 1958119) (lf 131955623329876) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 900814488306286608) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328511995280900106) (lf 7379508373079091216430) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823949) (lf 7674593206973476683784) (lf 132507057823949) (lf 132507057823949)) (lf 3473755))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1135001672419213328) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 900815587818078254) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7305739390291907379208) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342520455) (lf 138549404860432) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 756691603112132638) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 8265105214304626065460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300533) (lf 6125057700878335901710) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161191059) (lf 1116991674574110772) (lf 14161191059) (lf 14161191059)) (node (lf 12416639143) (lf 8855211866882985787432) (lf 12416639143) (lf 12416639143)) (node (lf 1843297) (lf 16912449600) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 101166076067876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 16643981379) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9298275998224501112872) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 131955757547606) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 129755526299716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1116991671687872528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121510062301381) (lf 123156980039726) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 909820592747806859) (lf 963877533244899358) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7717969971) (lf 9297942726354516951070) (lf 7717969971) (lf 7717969971)) (node (lf 14430134471) (lf 1144014369366474806) (lf 14430134471) (lf 14430134471)) (node (lf 136905641074869) (lf 1163278) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283269) (lf 116559171977280) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 9297969753449839362088) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990885) (lf 1144052852273938496) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 134151425392676) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 1135024764781297750) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 100067101294636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608430249) (lf 8855446078252865290324) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391797) (lf 130855172161606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 138546787123216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 918833285130879028) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8707529812508821061644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112161729912970) (lf 1144006675268616232) (lf 112161729912970) (lf 112161729912970)) (node (lf 11363446580124630417428) (lf 954849988058808350) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728715) (lf 131953610063926) (lf 1728715) (lf 1728715)) (node (lf 17114800311) (lf 114359142055956) (lf 17114800311) (lf 17114800311))) (node (node (lf 12282159239) (lf 963880277192015907) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 1134999473396121640) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 8855401035659521736776) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 1359910) (lf 3326217) (lf 3326217))) (node (node (lf 30239321546759) (lf 756691601501437968) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052578913616040) (lf 9372063005305799114848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522881) (lf 1933420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 100066497314832) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 14227767312) (lf 1433647) (lf 1433647)) (node (lf 131955422757064) (lf 7822338320538517733428) (lf 131955422757064) (lf 131955422757064)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 139648580960286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353237) (lf 954873077803057216) (lf 16980353237) (lf 16980353237)) (node (lf 1144047361695858870) (lf 8560181045397803286550) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 156136825323532) (lf 1135019269370642508) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819226783) (lf 117659019165736) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 9298113888429124780108) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293463) (lf 129754720993336) (lf 3293463) (lf 3293463))) (node (node (lf 127005338427527) (lf 900812289282998288) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 9150539918246993887276) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 78074452492296) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 900815587817930768) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 1008901980485582894) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167116) (lf 101164197019656) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490004101) (lf 756694358199435294) (lf 13490004101) (lf 13490004101)) (node (lf 11745468585) (lf 9150341752166807830558) (lf 11745468585) (lf 11745468585)) (node (lf 134705007206597) (lf 9150593965840568942644) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 8560036925811680657422) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 945853788350218387) (lf 12215148598) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642742935) (lf 95668786282536) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556802128) (lf 1117009263874179136) (lf 193520556802128) (lf 193520556802128)) (node (lf 139104060407996) (lf 107763145932836) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9371729710346070769708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 131956428636256) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 127556503011396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 900819985864507408) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 139649654702126) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735727) (lf 130851011411976) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957189) (lf 1135014319085289502) (lf 1140957189) (lf 1140957189)) (node (lf 16308936883) (lf 7822230222052832739358) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 8855337975369133785142) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 134149948997646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836371475) (lf 123151745286179) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308765289750364200) (lf 100066832859176) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990887) (lf 116561655005256) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9002839861568947552294) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 1117015860944044099) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 11543248940) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835899593) (lf 9150666041026793046100) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 130855843250256) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 11611234469) (lf 954873077803057168) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418129) (lf 1080962874132135988) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 7231862344203410636812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17043571204107) (lf 11544059948) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973740197) (lf 1144001175226941470) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321741) (lf 8265096208204882935862) (lf 6510321741) (lf 6510321741)) (node (lf 17114751191) (lf 134150351650836) (lf 17114751191) (lf 17114751191))) (node (node (lf 118209782145171) (lf 13691543628) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 7896107275837910876200) (lf 1548459) (lf 1548459)) (node (lf 7852564517) (lf 9298239987019668127816) (lf 7852564517) (lf 7852564517)) (node (lf 3293455) (lf 130853024677926) (lf 3293455) (lf 3293455))) (node (node (lf 56628540203047) (lf 86865713807376) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 1335312) (lf 11208417415) (lf 11208417415)) (node (lf 1360112928808026126) (lf 16643981328) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 5839167571) (lf 9298077846437966217268) (lf 5839167571) (lf 5839167571)) (node (lf 1990867) (lf 114358605185036) (lf 1990867) (lf 1990867))) (node (node (lf 44531361898509) (lf 819754099167117364) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 9298167906335885885470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 13690830912) (lf 6510338135) (lf 6510338135)) (node (lf 206716307144760) (lf 127553416003606) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 21475369016) (lf 139649252048936) (lf 21475369016) (lf 21475369016)) (node (lf 7449927751) (lf 9150593979034708475980) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 9003056044246666379320) (lf 3473693) (lf 3473693))) (node (node (lf 8486322021408760414342) (lf 1116985074618007568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 9298167914032467279916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091627) (lf 6125057697579801018376) (lf 139104396091627) (lf 139104396091627)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1135002771930857488) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 7822320302841473335342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 108860778528776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 878301993499017246) (lf 1006739467) (lf 1006739467)) (node (lf 11678351528) (lf 7527046288075924013086) (lf 11678351528) (lf 11678351528)) (node (lf 990909030104334484) (lf 9372026952319524274228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 107761669537806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 1008913531129298998) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 810740296198815784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1080987063388209216) (lf 843877) (lf 843877)) (node (lf 25636626526) (lf 114360215797796) (lf 25636626526) (lf 25636626526))) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 136355548954736) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 9002947965552190685254) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1116992771199516688) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 9298167915131978907694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 78074720927756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3020005381) (lf 878300894658461736) (lf 3020005381) (lf 3020005381)) (node (lf 1482805) (lf 819741997895434270) (lf 1482805) (lf 1482805)) (node (lf 778323) (lf 7822338321638029361206) (lf 778323) (lf 778323)) (node (lf 9150688575524852891828) (lf 8707601874500905631764) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10256777031044682629126) (lf 131952334995520) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639145) (lf 9297978760649094119464) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 136352864600136) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 1135030259721961539) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 1116987273641459756) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803241) (lf 9372081013107238862932) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 129756331606096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 11611185293) (lf 1135017065582231568) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 7527172400960118521908) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 90169349013516) (lf 16175194345) (lf 16175194345))) (node (node (lf 25840603750411) (lf 1008900885470511148) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 761941) (lf 8855446061760190873654) (lf 761941) (lf 761941)) (node (lf 17114652855) (lf 91269531746326) (lf 17114652855) (lf 17114652855))) (node (node (lf 1237141) (lf 1008918473160097827) (lf 1237141) (lf 1237141)) (node (lf 104466222563498) (lf 112161460944936) (lf 104466222563498) (lf 104466222563498)) (node (lf 15638241477) (lf 117661435084876) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 107764488110136) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 954849988058529808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 117659287601196) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787)) (lf 3211591))) (node (node (node (lf 1122313) (lf 116559171977232) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1117009263874179088) (lf 11745452199) (lf 11745452199)) (node (lf 16309215443) (lf 123157382692916) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 134149814779916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851340) (lf 12080930868) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772698647) (lf 9372062969021915398174) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054815) (lf 1117004865827602496) (lf 6376054815) (lf 6376054815)) (node (lf 16712016057) (lf 1228822) (lf 16712016057) (lf 16712016057))) (node (node (lf 10671546511) (lf 15033172003) (lf 10671546511) (lf 10671546511)) (node (lf 21475369016) (lf 9298113868637915480104) (lf 21475369016) (lf 21475369016)) (node (lf 1908967) (lf 9372062994310682837068) (lf 1908967) (lf 1908967)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 810742494416699408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 9372062976718496792620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 8560027915313891016712) (lf 139104127639725) (lf 139104127639725)) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 900818886352863248) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 9150503890549486485550) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897071) (lf 8560226073697495678984) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 16107536552) (lf 9371720695450234617886) (lf 16107536552) (lf 16107536552)) (node (lf 1098999269653250196) (lf 954863182198341686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 114358739402766) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 524323) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 7822230227550390878248) (lf 66524279136309) (lf 66524279136309)) (node (lf 942147) (lf 1135039055815114816) (lf 942147) (lf 942147)) (node (lf 17114718399) (lf 8707908128071660404772) (lf 17114718399) (lf 17114718399))) (node (node (lf 88255274414894044227608610) (lf 1117009266760155220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 8855247897879028072492) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404873) (lf 139654620758136) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391789) (lf 130855172161606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 524304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 100067638165556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 963877533915988008) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 9371765731446508404766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 9371864823832450269238) (lf 1810643) (lf 1810643)) (node (lf 16712098007) (lf 101165002326036) (lf 16712098007) (lf 16712098007))) (node (node (lf 14429642899) (lf 13422362659) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280873) (lf 11274813480) (lf 136901614280873) (lf 136901614280873)) (node (lf 8929278100447367282850) (lf 8855392028460266979400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 9150666047623862812768) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408193) (lf 130857453863016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 117658683621443) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 1008918473160097808) (lf 15906218125) (lf 15906218125)) (node (lf 132505178579145) (lf 8855337974269622157364) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 101164465455116) (lf 16175177937) (lf 16175177937))) (node (node (lf 96217938911371) (lf 1135001675037114412) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 123155906297886) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 9298239977124063477814) (lf 15101305045) (lf 15101305045)) (node (lf 1144050661036179638) (lf 7674728322658879438870) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 1515669) (lf 1080976071694614604) (lf 1515669) (lf 1515669)) (node (lf 138551150149804) (lf 9150503887250951602216) (lf 138551150149804) (lf 138551150149804)) (node (lf 15906676901) (lf 138552156323916) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8560226100085774745656) (lf 3277077) (lf 3277077))) (node (node (lf 127005338443943) (lf 774711497837576208) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 138550008840236) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 6124958618387998687240) (lf 68727060930667) (lf 68727060930667)) (lf 3457353))) (node (node (node (lf 9740061023700435124228) (lf 123158389325840) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 1144050653250650128) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 139650057355316) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 130851279847436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 1008905279020367907) (lf 3422724115) (lf 3422724115)) (node (lf 1396146674501730326) (lf 7379472340983537303592) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15101321375) (lf 14362001472) (lf 15101321375) (lf 15101321375)) (node (lf 208915598835820) (lf 8560036937906308562980) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1843359) (lf 16107462768) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 136353669906516) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 11543085072) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 98967723868206) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 91268592222216) (lf 132507057823917) (lf 132507057823917)) (lf 3539291))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 1144008871808172048) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928551710789) (lf 918829986595995694) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 7674674271766769500168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490004103) (lf 138551552344080) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971407) (lf 7379454321087469649950) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 8855401024664405458996) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 8560027918612425900046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 1135006073083625524) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150359772062875484200) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818524) (lf 17046683712) (lf 193520556818524) (lf 193520556818524)) (node (lf 139104597410012) (lf 8560118002699601379364) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 352291) (lf 16644595832) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 783720897457799212) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 136353804124246) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 130855037943876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1135006070465789968) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 131953073193006) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 1114120) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 1116982328389730334) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 7379508364282998194206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 109963377180726) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 127552879132686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087049461892) (lf 116561319460928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 819747495453573160) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876163) (lf 112163608428616) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 7674674288259443916838) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 1135024766928781398) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 8264961094718503436332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 9150593983432754987092) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 134153707094086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 1351139264859291684) (lf 139646432968720) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 44535388905489) (lf 12080119860) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662171728) (lf 8781316788803793485836) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741530148) (lf 1080950779504230430) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122060556353738) (lf 136351656640566) (lf 122060556353738) (lf 122060556353738)) (node (lf 16711999703) (lf 127553281785876) (lf 16711999703) (lf 16711999703))) (node (node (lf 14429642887) (lf 963880277192015939) (lf 14429642887) (lf 14429642887)) (node (lf 21072592938) (lf 1144006672785080360) (lf 21072592938) (lf 21072592938)) (node (lf 7852630117) (lf 9298122893429356281928) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 8707908129171172032550) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 774706000279355408) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 7822338316140471222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9372081019704308629600) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1949806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 10939269136) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 14362001424) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430988) (lf 8265060178308352278580) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007283) (lf 9002893890470824935436) (lf 2007283) (lf 2007283))) (node (node (lf 95668115988618) (lf 954858789453594670) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 9150539910550412492830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 1008916274136809536) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929))) (node (node (lf 19059671060) (lf 1144026468625399884) (lf 19059671060) (lf 19059671060)) (node (lf 17114325167) (lf 123156577386536) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 9371900864724097204300) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 130854232637496) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 918826688060915728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455598217) (lf 8265105209906579554348) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 81372987424776) (lf 62129722466349) (lf 62129722466349)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 11677319184) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1135002771931004974) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 107761266884616) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490266249) (lf 774708756708950046) (lf 13490266249) (lf 13490266249)) (node (lf 16174669997) (lf 9371702681051725103134) (lf 16174669997) (lf 16174669997)) (node (lf 121510330671253) (lf 9298167918430513791028) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 7674674275065304383502) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 8264925063722461151272) (lf 12819292327) (lf 12819292327)) (node (lf 15101321425) (lf 1135023662652096576) (lf 15101321425) (lf 15101321425)) (node (lf 1139544861982818492) (lf 107763145932836) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1400995) (lf 17046986878) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 6715425585324827770924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 136354475212896) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 129755526299716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 918834384642424848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 8265096203806836424750) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 134149546344456) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020038157) (lf 1144021518340046878) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 9150395795362336374814) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 9298059833138968330294) (lf 14430036119) (lf 14430036119)) (node (lf 9298276040563618513108) (lf 82473304375316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47830836371463) (lf 123156241842240) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511308769138242388008) (lf 7822239234749645635624) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1892547) (lf 117661166649416) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 101166210285606) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 1117015865977405536) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 954857684640202796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 9298239993616737894484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 134154378182736) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 11611234445) (lf 1008916274136809488) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 1116991671687970868) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 90169349013516) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17043571204103) (lf 11543273516) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025331) (lf 7527172388865490616350) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389402717) (lf 8855392018564662329398) (lf 8389402717) (lf 8389402717)) (node (lf 17114751159) (lf 1212436) (lf 17114751159) (lf 17114751159))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 8855337967672552390696) (lf 1564851) (lf 1564851)) (node (lf 6778560549) (lf 9372026963314640552008) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 7674728341350577111096) (lf 3375377) (lf 3375377))) (node (node (lf 56628003266567) (lf 900806791724777488) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874309) (lf 9298077842039919706156) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 6051162634893771505672) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 548880) (lf 13355901063) (lf 13355901063)) (node (lf 1360147563759878182) (lf 16912449552) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14430150867) (lf 9371864822732938641460) (lf 14430150867) (lf 14430150867)) (node (lf 1990835) (lf 114358605185036) (lf 1990835) (lf 1990835))) (node (node (lf 44531361898505) (lf 98966985769012) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 9298239963929923944478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523620447) (lf 954875276826345536) (lf 8523620447) (lf 8523620447)) (node (lf 206716307046456) (lf 129752439291926) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 157232243326990) (lf 14362632278) (lf 157232243326990) (lf 157232243326990)) (node (lf 21475369016) (lf 8265096200508301541416) (lf 21475369016) (lf 21475369016)) (node (lf 7449927719) (lf 9298167931624653324364) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 1134999473395925008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 9371954890327439704108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873101) (lf 6789140484234552836104) (lf 132507057873101) (lf 132507057873101)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 1144009971319816208) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 8855337970971087274030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 9002902895471056437256) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885787659) (lf 89620801388574) (lf 2885787659) (lf 2885787659)) (node (lf 131953073684648) (lf 94568603549726) (lf 131953073684648) (lf 131953073684648)) (node (lf 1098999269653364884) (lf 9372062981116543303732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 108861181181966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 1116992774085738550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 1117015860944044096) (lf 942181) (lf 942181)) (node (lf 210015244632158) (lf 127554355527716) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 29140078338053) (lf 1008922875703066708) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342661) (lf 98967589650476) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807456308923179341512744) (lf 138554572243056) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 114362497499206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1135007169977434128) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9371954891426951331886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 9002650696090946486284) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5167489029) (lf 819747502097350696) (lf 5167489029) (lf 5167489029)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 778315) (lf 8265060179407863906358) (lf 778315) (lf 778315)) (node (lf 9298262528114529304756) (lf 90169885884436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044238822162438) (lf 136350381572160) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614297257) (lf 9371765736944066543656) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925283) (lf 138551887888456) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 8560181054193896308774) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 1144037459110920227) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789314) (lf 1135001672419377196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789159081) (lf 8855446079352376918102) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506491) (lf 130855843250256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 15906218149) (lf 1144024264971190288) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473473078755400) (lf 109963242962996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194321) (lf 91268860657676) (lf 16175194321) (lf 16175194321))) (node (node (lf 25840603750407) (lf 1008913530458210348) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447589) (lf 9371864810638310735902) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369933) (lf 9150593966940080570422) (lf 8389369933) (lf 8389369933)) (node (lf 17114521783) (lf 101165136543766) (lf 17114521783) (lf 17114521783))) (node (node (lf 1237129) (lf 1008918477656555596) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 7822338313941447966760) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 123158993305676) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 108863999754296) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120685952352403462) (lf 1116979577059786768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 123156845821996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15772246187) (lf 8559919828922833928200) (lf 15772246187) (lf 15772246187)) (lf 3260743))) (node (node (node (lf 22541129293831) (lf 116561319460880) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452175) (lf 1135023662652096528) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 131953475846196) (lf 14430134419) (lf 14430134419)) (node (lf 66528306159669) (lf 1146892) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1225023080250851336) (lf 12080144436) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 9372080983420424912926) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 1135019264605519936) (lf 8523603999) (lf 8523603999)) (node (lf 136905641238713) (lf 134150485868566) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14966579351) (lf 15033720928) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 8265105207707556298792) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 117661971955796) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 108864805060676) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 819749693805658128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249731208) (lf 9372080991117006307372) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029)) (lf 3359067)))) (node (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 918833285130780688) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 9371864819434403758126) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 9002947931467330224136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 6641611579735509680158) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1008906378532094006) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 127552879132686) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925125) (lf 1335360) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 8264952085320225423400) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1144046255204073536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140203706269886) (lf 9003056033251550101540) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88255274378863047984037892) (lf 1135023665269669972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 139654889193596) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 134153707094086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 116553870213136) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8264961099116549947444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 7231790286609372577804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835717) (lf 1008913530189774888) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 900806791725056030) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 116560447045686) (lf 1810635) (lf 1810635)) (node (lf 16712097975) (lf 107762072190996) (lf 16712097975) (lf 16712097975))) (node (node (lf 10671546503) (lf 13423108168) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 954855485616947240) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 9298113886230101524552) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 8855337969871575646252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855486620552901755048) (lf 9298240000213807661152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 134155988795496) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 89620801110032) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 1117004865827602448) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353741) (lf 9298059832039456702516) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 8707691942095406694412) (lf 16175145169) (lf 16175145169))) (node (node (lf 96217938911367) (lf 1144021519279570988) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 131951999451166) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305037) (lf 9298276005921082507318) (lf 15101305037) (lf 15101305037)) (node (lf 1144050661036048566) (lf 8560172038198548529174) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 1515657) (lf 1080976073842098252) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 9298077839840896450600) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 139651667968076) (lf 16443547845) (lf 16443547845)) (node (lf 3162391) (lf 8707800052675719594040) (lf 3162391) (lf 3162391))) (node (node (lf 100616656707719) (lf 810740295393411088) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 6789041405042750504968) (lf 68726792478765) (lf 68726792478765)) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 131952334995472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1144052852273938448) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 8265096207105371308084) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 134149814779916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 1008905283517022260) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 7527046293573482151976) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587351) (lf 15033172032) (lf 17114587351) (lf 17114587351)) (node (lf 208915598835804) (lf 8707610890496253411364) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 1835166) (lf 16107044931) (lf 1835166) (lf 1835166)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 138552693194836) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 9002947964452679057476) (lf 3178789) (lf 3178789))) (node (node (lf 31338833158153) (lf 954857684640038928) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 8264952088618760306734) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 8560036922513145774088) (lf 139104396091597) (lf 139104396091597)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb289dc6670db544e62a885cd0c9a184235cc2f50e790eee1c0857707c60eea24ec18d0d71126624c84bd09390e9e1bf83a6a26f148c31a51358a4a1b6a3afc1370f9220ec3af5133807a049a28cc5190a2a44c617a81d4a25b0dfc020912ca25f171c2f5510f81f604da840c27d210120f688787d88f971f2c41e873f010144b621983a4a25701340405129886210842635127894a131a1d6c56d0759449601e80c2a2471aec29e512187b616fa406c83d101a147a0f6c18d03d9447e2aa85c0818f005406351178aa2445a88ec5cd0c210c1618281eca2370ddc013838ea233173431a5117844216f2883d1070c1944563ca8774a18708e41aa4789a1861f2a39ec1850ae20752041c18505ea07543c4883b0e7a020a889c04502c142b617a86e9058242b487c511184b2093c1aa510f8ffe1e3a886c4c30869442e2bd86e5221314cc31d51078a661aba882c6dd0c5e14f2830c07120c1440e333855f0a79440688081369ff30dfc7fc5101a1e61f5a028d0e900a2206487fc0810e871ffc3a150fd8b0201941de46f78aa61bdc2e050b1830642c287dc6af055a185a87cc18521f11d2e419874aa1f315ac02c81d4a1ef199c37986e0876f0e041db50f5830a03ec17a81d5026e1e363c690f3904a1d8a177c06b07750bae177834b05d543c638a903f9fc605c235cc071207d1ace0c5803f0365185e35c85250d65184e30b85230c2543be1a4871ea1db116c26f843ea1d7135c059909f0bd20924423879f90561e7a687c67f0d06343a874c5690b31439e2b181ba8913122426350e581320302871c6670d614386333855f0d610c0e181830106a9437e1af83149d473a8c74850dba1b63ea2751ce9f0dd23a8a86ec455089a355a40dc7b9103539d673a86e91ce1436e7d786e91eb51b8e81183550cde0aca36fc6df0a5a1b8a86cc0e50466026413150d786fe137426f83a8a1ab0bec42987ab906e1eaa869c099018520b641e882ca1a3026407150cf831e08cc00f50cd802214f21d6c3790759432e3c1882f904a20ba864c2a906a9431e31b873ca18b4314513867d1445431633f868314ed1e063c090c3907a1cfa40ac63710294306007907ea17f120485ec8450fdf20dc3f750bb80021dfc41d8720a1730d1c3dd884f0f6542de0c19039034520d642286ed0e6b1cd441a438d86ee0e323e9c83b0fa5067e0c1819ea16b15cc2dd50b38cd2131a858c2bd0a8a00bc0d050af830a016417a81d3215b0cb43c4883b0f5942ae355870aa153050c853c50102f5032628183690e3d031606280050191429684d8506a147138c1c98436a1431a9c34a853ca13f17a4380509d8a12426e1b99099900a201c3e1509789ca1a74387482789ae178c41344a389461fd43bb509589ce1c32849c70b0e1a199c2ac853ca12301141d147278e7e1c9600087270e49423e2e98402877f01bc1df508d8a121c5c845c84d10010efe1c084af0b020efa844c5550741421e2a2819ea10b18d42e68262891b0b8c0934487890e123426350838a0a05fa840c18d0af2084c0f5507f802a038a83ec2b106a941ee271843aa0f341ac3d747b1904a1ec283bc37f0316011c00f507588de131a839c3db0e6141c62ad842f075141be40b85988eb720f43ad4817a0d6205a836c563008e0e923e7c7ff0f9d41ae41e8780a0d301440258e968f0f0f7c398c57720c909ee398878684eb09ec13a8354a0cf028407143b987020ee2832c381077541861c09060a0b70b4c2b0866b0d6d1dce82d8772a0c7173431941ef8b0607ba830c5850775417e2c181eca0bb06340f7505b909e200282cc11b0242007a82bc5330d6141562718494a0a71604828c381077d413e81d8508a09b0e042c283bea09706342c281eea093137c22d84368ebb20943ae481f9066207a823c6670d5d411626f8436a08713841ac870ca08320f43e5503f8b0a07b281ec79510051e76421879ca077210440147f58e6a1fd281cc7cf0ffe1e1281bc4e708791da63d388370ed51cce399876902cd40d63e5883d102d40ce2e6860ea0631e9c41b8844a05f15d42dd45c58a421b722e1c5c30a421712816c52d0a6618ca815c5210a4618ca814cfdb109120a632387378e6e20a2813c84d107d40961a9828aa047063c0c88354a0431e2441d87c8a03f0ffc263501d86b6182c387501b80be024400280e2a033136c80bc67f0dfd405639b875301e9404e3de879590861da23aad00106dd1ce639c87548e471c8c3ca822ea0231ef43d2c8430f49403e1c18385098d40362368482a017043c3398496a013136c2f28700a00f0aa4802c23106ae0d52801c4db02cd400642087bc9fff069414d4ffd85420bea7fdc4db0dfd3fe62af83a68c731dfc31bc83b0f1103a631b852b0c71039e073800d01d13fde3dd836e9feb215c3e2c36f0e771cec3e2480b8e46202c28f47a1909e1e827f9c46f092d3fc60d48224904f191c38088271083210c4204fef80be038a7f6c3731fd705cc7f4c7bb1fcf213c3b94fe582e63f8e42a877b900e1dea426c84f10993f861b98fdf909a213c3dd4fdd86e602bc3e181691fb71ce43b74fd9815e05a47ebc0f51fab1da442187509fa714d42998523090e11e400383a89fa33f445e680b114053f4605780b914bd3f3e26881669f9b0ff421a450d9f9a3652285c50d0966142a7e6c4491ab5) (ReplayFast.packedGroup 6 0x48a623784b0a44f19cc1745225837e0be2911c10f05d548862c786eaa40b1494902521f8c021c32816c57b20593f967f28714a43b16041db5031a0620b2290dc8511082405a90cc46f0925105e25b8416a42f19f47fd47e5a04e1bfa376c6ed0e6a214a20ac7e50829485608a816aa427409c38a47e58fca1db2908c58122cd483e2b081b4a41b100c263520b908e1f9420b5209892620ce0228832a40f156435892058a661832901c043036548062ab81b4a3ff01bc1dc51fd8ea61de217fc35f05fe0a2a8fdc557100b00e40db43e387c62012890c555224141e68ea82bf20f147e62b881d2a29b1ad435782a9229915fe034857e901f01a440751f78f760dca8f1c56323c547d633582b2a3e7158c02391b4a3e307ac80381eca3df010c2b082e3037147b602083a2895b12b482851eb8ac6011c1d451e98f7a0dc28f3c5d5047904160828478a3cb14cc29186b4a3c7011c1d351e1800a100a8efc419098d10fe21f81a0a3bb15541f287f8a10f011484347f980821fe28e4c555239141ce0389072a3ab0afc8ea51db8e8601f28ecc06f0e61475e2a7838ca39715bc01180eb239547562a681a09077153c41d51d38cbe0f942df51d182460ba28e7c3fd0bb141e683c832c887f10fc08b51cd878246da8e5c26b00fe431c0e951c987b60e928e3c58503d547161268354a3871c843a380baa06b0e3481a8596a38300c415e81a0a37f016417a81d4a1d315840dc481780660f140d0881721d146f62909064a37704f408651b98aae06da8dbc54f033e40e41c751b583da07ac0dc9007036d46ce2b181b8a363197c2df51af80760f9c04851ad8ac606da8d5c255036d0eee03283baa35300e40d951a780ca1cc282ed06b034110fe3ae8782887310e425f843e8aff0a242bf905c901f0a2440751a58d1e14f28d1c5070f36200a8d0c2a905c9467e2c181eaa33b034c611519b847214f28ccc5590df1465e24883a8a32b14ac3065193864a289204dc09b047946462a885bca31f0d8c1aa502da05a1b928c6c4e10e0d462e3ca8fcea31315f4828513180b244c28c3c7a30ecd461626e8494a307137c21a474b8986029208ec11d021903663a580d8a30300ec8bfc555074945f62ba86f50b8145ee1088090a2f308540318090a2ef15d4378913aa2eb28845368327147945ce157810c8e971d2c394515189c6441624a84c5086d440e1088063102142d63f087cca10f12447fc480580ca20127fec6e10db60d84427c50302f5210e1ff80a4826704cc87980009077103c1c647e98f221fa241bc6670df120ce2ad83a4905740ac85a48259e220f2478b48138982125a408c27f101f15fc0f548078eba00021dec585077920162bb83bc8fff134428347fda01e45423fdc57b220901461e68050810707e404141ef831a07ba3fcc37f22e51ece2b987b28a33016428c47f786fe440a35cc05d0d711f9e0c19086833b060c0ce41a38306068a0cdc183033506860c181a087230ddc1c847c786323ff20ebc18503ad07460c281d0875f0de41d741d3830a074a1d8c37907611df63e3877c8ee31f1c3b847578f8e1d5a3dcc80710091cae3dc872a8e5f1ee439747458f721d12396c7ff0e591f663ff87d88ecb1ffc3b2474d8ffe1d323a4c7ff0e911f9641587e48fbb20ac3ee479390561e4a3a9c82b0ea51e9e41b87a68f37210c3cd479790861e5a3f1c8430fc51e8e42787a28203213c08047a9909e1ea2153c825054d0fee41983fa8eb320cc3ac47e190661f9a3ccc83b0f311c8641d87208a3f204c28f47df9022147a3dbc80f0a3d12e63fe84b88f6b1fec25c47a38fee12e23cdc7f909710fee3f083fa8f331f7c1fd43478f6e0d1a3cbc7b5068d0a9e3d182a6845f1e6411747598f2e08ba395c79b045d04063ac810080031cac00047298e520002390c72100011cb639680008e5f1cbc00043ad8afa0eda02bc05707591cf602e873ca1fb0e0487e42ef87020bba873c18b21cd43be27d90eea11f0e0c84750b1840242c2848c37f212141c61bf9070a1130dfc844423d831e08f20f5c18d03d507a60c681e888070e0c20141bb831606ea0dcc18b037106d60c581b4836f062c0db41e7831a079a1d1c37f07450ea61bf83a8877b0e041de42b383220aca23cc38508f106ce0c581b2874b0dfc1d243a186fe0e8282fc06d20bd450e2c09142a10301a4840504b80e2412a836c37f20d94076273901ca2e710a41d251718272007a8b7c6670dc91d6e3ad8116a2db16148b5c063031a084413e81eaa2d30f74832516780ca41928b2c0150181458e2be9064a2c31734306512d8ab644b28afc29b200a0a72803c35f200d1dbe3b78347100e1eda3c8c7b90f2144c60fd9130a2bb0ffc21d42ff85fe0d528adc8150b2d42b60fd90aca0bf0634189905e860b063418251598902200c3f6c8430fd9455e0138080a2ab05b40bf5153a0260db28a8d0b3098e042423c448f84ba0a72244c48f0911453e0c2826b03a50e3e1bb838e83ab06140ea5131830a15ac898514d86b20d528a5c27f228d45262bd9118a28f01b40c6831303dd45160359050860b160c182504d80e2413240dc81b0e89449e2559126a2870e0403784af077943d602c90f4a283138c24b47b384461eca846c4ef21191ece32a85be8ec7213c3d983468e831d8c4128740a27f09e41aa513d86ae)) (q (ReplayFast.packedGroup 6 0xd5c2818369238a056497a817aa75b0d5481182350a794eae03681eea74b4e9461253a9a6222d629d3c0c902fd4e960698adca747055c1fa52f5a1b24bd402f90d8a38b0d5c16691c4a74301041d4539f8cda14f29cec05f109d4e1e9c38cfea7370fdc1f6806520a14e6603181e6a72f1d4c3c980f904164e56053819304c54e1e18b93870bb6491a9bdc5db26f545268a480c8a7270d14137538786764e1a9c8c39308694e1e9c3829ca71f027c11e5387862e0dd43de8795270e4e3619d829aa7174a0406453898af608d431a538786ce08c4146835722be0b349bb8262a70b0b341aa53838c6214f29c0c6cf0a794dfe11a91cea6fb1be42d69122a6f70c5c92353799ff6043c3398498a6ef029c3a8537589ea05ca9b9c37126e31ef49b7c79526214db6999909ea6d70d841aa5369846a17628d5c03f23554d9e098936589ea05c29b1c4c508694d861c984db02ce4d7e0878498a4ff178c93f535d87264d6e0918498a6b34c446b8535786e64d563de93538f2a4d3a9a8cbef269f136c954534d872a15929a5c3930931402680484db20524aa29a4c35304c54d1e1688262a68b043c801534384c608c414d53418326092a99fc6bf0d9214f299ec29f05d14cee13893398f421eea99bc1bf1e5118ae313862b0a794ad627391dea3e7083c8f948178a9e205a8e5c0552395020e0278082a45b139c95a4fe589ee3f928e9c357245920ee2aa91d2805700ac41d51b7806646da153c189054d08be0c3822e8e57061c3954723830e1c8a3acc1870eb10fee1bd83fa8f330dec3cc47e386b21f8a8ebc03323ad47e602e91f8a4c3134c93051218aee4482256c57d095909862ae826082070b5408151978abe465a8d6c047235947ee10e91faa3030fa48c043bd80e20ef2873c04721cd49de93b8244a5b3136496c533589b20dc480992d8a667212c998c73b06e5489e26d87951082059c9138ffaa65f0d6409186ab05d14cb60ec90dea657137c22f8512a6531354954532789ee213438a531189b24c42992c4ef0a0d4c8e15690048513213c14480c8a64313b43ff531f8c5a0322251c4a302e14c7618f8374a63705cc8fe80f6900f02540148806a117422c38a53198976130491ec6a524794c5e84c8508a62b05041b083148fc71a7c384475189b605a220bc4d9016203d43a787511fce1f8c20b8172a627182c84a5311816205a2891c6c122454c3e06486292245213e1b4884ea2f7018c8bd530d807208642484261807e09840dd442f883e10bc26340c7807a031c8994103820647d28cbc045232d47ce031858323e5441e2ac9106a617000c832530987260fda8add15b03a54c1e34e870aa5c3019c0a950398a9e00cc81c419f8066153c0cf50cd8026433281cc38d2072067a8e0c3e525c143fe8e090ff0f0947062a791c0a60b0f64970504fa09e1c02980c03f26014c0e0238490885b097421680c4a603157413081b6a5ff18cc14552818af618d2248c25725011236248848c887f1534161843ea5fb155c32f821b0b7d287e4fa80b9143d4bee01e80c0a5f300d404852f78506039a97ac06b07e94bce27b8172a38f01c48e352f189b61c02923c4db248d4bbe7f38ff6900f201c08b52ed8ae243d296fc55b00760f9c96f52eb949202e44fd52e993ce02e44ee52e78292058282bd0570c1d4b1602192c4a5cb14cc30a52e386fe0e041f952e18ab64b7e21383a4a5bb07fc04050b7a16e0e325ddc9fb01622eea96dc04d00f9476e8ed8784a15713941ac90aaa5b302e40b452d782460cec0b052d58bde17ec29e52d3870a0e0425852d18ab6156424952cf899e491a966c3710f571eac3df52cb8ba6131a0a7c45d072e0fda0a5c14b029e007a964c45d0bfe139c23783932556124c7e690a0a58f11bc24a52c585c64a8a961c37f070610d2960c5f90bda14f295fc6970d5214f295ec4ef257749cc8458506a57314b429086b4a56f0fdc1f7857720a14ad62ff843ca567134495452b189a24aa481e8506a55f134495492ada07a14223abc75710114aae2ce83b307d91dce3b98506a55302bc0b4511d8c9e4472953c3d1079e38a27c6cf811c260f547c652a58b9e100a951c56103754a862ff8434a53f18b494d529d89f64a6e1b3871ea533210490b529786de4a567ef8714a5271e8413652918b0607a2947c4cf202d43ae11490eaa51b11dc086528b806e0242944c06903cd4a1e30f928589ee1c5a941c7a7058d4a062ae81b6a44f043c913527f89ae1c0293ec66d08f120d641a8ffaa4f715740da5279837e09b293bc345058d49d630f8712a4e713bc38a527184520922937c5e909ae1c0a84fc4d7213d40c63439030a4db1a7c38541e183c2437a3efc72d0fbd49ae2fe85f10a7949a62798714a4cf19cc7fd5265889a191a931c84b242d498634386fea4bf064c2ed8262a46f13841ad84fb06c61c3438f85f5246d497627a925ba426485a91dc35b24754966192836ea4af069417252558c3e1c5a929c2a905d1494634e9240a49f130c21d524da0021bfa925c7550dfd492627b8714a48f0dbc8008700a48b125c921c4c5087549061ad923f89c21c2a91ec123092d40c681886fe8eef1eac3bb523b89c2487a91cc55f074948de2bd9092a46b11cc08652338ee21fc241cc73b107148c62c7864aa45f176c380522d834a0b9a915c7370c91) (ReplayFast.packedGroup 6 0x5fc1549315028206f442780cb184a2e2e139933906e522fe45f93a70c32330c9f89357171550c63de8372a7e350745eb87670f2a08a43d087630f7a09bc179836c917f0d5c45f82a9238922fe45f817ea77b1a4c17448bfa74e4ef445f8c24a77b0da41ab9023274e140c3148625019625ec0bd90a927a24f5c09c93bd055a50c4a19853ca77b0d5c1aa82e5035a433a45fc3690c52189430c88bf21520dcc9bbc35720461eec3de87a10f2a09c41138355055a4ef49bb93f0917f47dc1b48357204618a431286190f4209c41138355055a50c414988bf0a7a245635185a70df122fe48a9405117d50ce0d786a305d550c615686290dc1235694983730f761ef426d87a10f2a2104913936f04da059c37f8701069a2f2408786730bb6473c17581ab11a950be91387bca02b40543bc542d8b6a0a5254cd34f153150ae9a78b8aa8534d3c5d3542786e650963de94238f2a5072a10c1392469507e8a18160a83b4d3c5eb541b826213d4a0cc36d282f3fa40b854058f521e840df831f28095056053907aa827172c39588230bd550463de87bb244e0a7c3b1540f868a09a417c540d9762402468a540b85564012a04c4db0512059a9a9c0df26a54fee0d6811f05d54fbe79e8eeb05ea3d82413c0d309ea209c0b953c781a64dd28e2c17f06c64c540a08355109e08cc03480e4851340a47fd4279a38a31d46c9827905124fbc9e3817ea7e71e7c3b653e99b1e0c8466153c7a7e64fec9e34b7ba8124fa45bd540986560c7c66b540796f6485c5b75405a44a500e1a2826ca80330cc90b8ffb185e19cc9ae53ffa622355a9fed311196d306e9888c1aa7f70da41ab902327e6032431286290caa194432b93fb055a199c1aa824d05cd4fee37090a906ae4ef40d792f4a7f31b849de90a8a7ef1e5480153f38b661aec06486f90c4a18a436186a3219a41449f983570cae0a549fac08f07e94fce36180c90c520da435d86a30c4a433482885b30a06408c9dd87f702f6055c1f948d591aa14f411488e8a7e30d5c2fe81af04c54eee06486290c4a4c3c86693baa7df4fbc0bf529386e608a494987baa7df0aa498a81410daa213c03481eb05261b1407280a101324fb49ab83730f7a21049b7921717922f8422e90a2a7db4d5c5f553eb8d5e0ba29e4c0e5109d10ae3d0876685130a24215827918ea0a3c9e3d357174e2fac190837327924f1c3de935d1082499a9f4c32116610a266c991c5051231d29f3d01306e54f76271939085130a240bf53a59fce47da9c4c39308710a26154931502820a2289bd1ad09311c7631693a6885709e46c991c508560a44362884b0e761c6c1b6442b851e18b42d986f90ce610ac38e86610bb61bf238ec45d1aad10ae9378bd684f3471463a8d9304f210ac38e913706e61c7c3de834f0692489a38ed3a505321c741ab9389053606942bd83730f7a1e5415686e1011e4f749a282eaa7bb0b540b0814302fd4e9638e829905520d5c9c4d38906a910ae6c9842b274d4e8e8a381ef00d2213a926d2670df144de06484eb274a3fb456e4fff8a4244da215cd9318ea471413c842a8aff15fc0f7806d02f53ed61549226885710ac2938fb488570a6421585b905351c6e661831f16cd10ae37c86930e3a1c6c21544319ffe0baa215c6c30af60d5c81186730d4a10ac29e900f06e61324926442b86ae173411a85d306aa4f7415582d308f2098c263843108564e6a13ccd9304f24e9a9bec3952735076e1a9834d233502260ed808904494d4e06e801ea69b037c0ed828a9f6b14a4291937c97d316e437c4827a6a61dd213ccd9318ea47149d1882704f24f9c7da829d035616c49a642798e36209c317863127460d9c5f485390a76199c366829d050609e40bf93d127ae05ec04782eb20a204e40d4821b07ea0fcc00f8419085202927dac55d0aa23ed29f3c5610aa63ed614e827f011e089246bc2e705d2010c0db48d591aa235c29e4be992f625dc29e48278c324e8c309846717d243744138fb50bca2f225f4cd6b26da2fa29f2c97b22454e8e9d193a6a7c74ccc38053e1a0be0a2a9bec6a326f94f7e800931ca7bb119c9edd39b270e0ea29ecc2ab003d4f5691587c0a7474e8c118835706ce4f5429385290c1206bc1318283017e02f40bf850302f645c49ebc503027e05ea9eac62f0c624f4e1b3897b27a94e8e317836705064e8c30682570ab20bac0bf93d18a064f429d1c97b04620d5c9d193d7035e154c13193d305d54f5e317863106ce4f529d1c28308ce4e8c0bf53d586ae401481182ad0a794e8e1b3850302f60efc9d153d382fe00f41b3850321a64f460aa817aa38b471467f42f789c60e4c9b1849282df09b417b816ea79f1d9c7f38172a6f7135c2f4870110923f6c96c51c5a6f647129e0c0a1013210da9c0c6d527014e1e9cd8003007641441fa47398e721f0a8e2cd9318ea4e1c8e293c106760a529e6c3fd07fe08f29e5c23705154f063168317253612ec261836d0f7a1e549e0845d26ee10ea9e0c3172781466e811919b06a94f269b98bc8a78f2fac5f093c58eaa485a182c06906094f0e03481eca7830dd43de879526de4d3c5e453bf844e098a8e2d1c50ca24e9a9ded0cd0a7a4eee00c80e4a773056442753b7855a0d529dac0d302e54ece9888d60a763149429086e0a75f4d2417651c5a74e0a3c32a865702fe))) (q (q (ReplayFast.packedGroup 6 0xccc154835902fe0d7c0a0931506aa0a14427442b83360ccc154871b12aa4cbc215940105520d640bf836301920d542ea92808857066c4aa8359262610ac474cd71101f4f9c988442b82fe0d8c1ac83330552050498a80c90a06408c1aa884f037a160c30c85d5044e203c9a881a523a6132417292bf021e23a40b3842b04dd2bb627a8fec92ab066c19982a901b6371c61a83630dae36e49cb837306ae1eec1aa8fe70f42089c576419b8e36066c4aa935986760a729a8d00f2125066e9f480db033625546c890ab26a22fbc9a08daaa6a30d9c1ac817f019218c414190a927a21b84156869705d14d061b69013265147160d482ea9533043c091816702c613540578be092ab066c4aa828d16f525561ab819b238a4c4c54c8954a6474dcc6b551c581b6066c6e38a9986ce05fc9918a9883371c6c0cd8298a10b139c272935093631c3c17585db2681066e38d80db06ae066c6e38cdb1b8a4c4c1908955a6e635c20cdd38d033605fa2bfc0b11fad066e14d81a503e20d5c06d80c90a060da42bf857b136242ac989819b12aa26d46b6922f089a02c43b6875301ea032c85493d1286d26d619093e727f9255666a83211b79066e1b687bb0f7a1e549888c1b27fa4ecc4aa895909aa05a40cd8f2e93630da4064857b0a0615fc66c89b1136a370c61a832106de1eec3de8f2f0f2a066c73181692222132426a82ad1b524a04370846f2595066e0e58f0b06ae08fc15a80a7015202b40cd877f0e420a8c3b182272109369e1b987bd0f2a4ffa5bfc4d51af11c6e06d871b05520ccc8e2871d1b8e0d640bf827526291c6e06d871b16fe0a3c18b935896ff1c6c18b80db26b21c6c18b80db06ae2dfc06d8da702fd50461a88262a38b1c6c15491c528220d64997940102fe0d8c0a080c906aa213c312938ea823471406d871b05524e5a8e2c71b05520d5c8e286010e120a4c9bbc6970d524dda8e2c35701b61c6c15491c51b8d501e0ec9314a8032fbc6d593f989aa3f729cbcdc7186a2fb436b82291b720dcc3dd8fe70f422bb69e38aed02824c5442781bd019609b29bbc17f262a0d841aa8583046a43340f5471b99861c6c06d828f1b220d64937871d1b8a2fbc6b8832126694d661b88d9106b242ac93787bd0f2a4d469d9931126522f22937c5ff21292dfe8a98b7e9b4f0d5c1b480c9204618943148d910c021c2434b86a927f11c6e06d8da70e3633641ac90ab06e633343de84d50f2a4aa49fe926f174d369e6e1835906e642ac3de8da70f2a4ca49178beb24df180c84a471b81b60c8438d83750f7a1e540bf9351262249ba9a8c0c906d2189431486511b220d6484a87092046031495f8e630162256a937cdc717de35c41ac85ff2652139c6d586ab0e1d1c6e19080db02fe0d5c1ba87bd05261e5438d8b7f9b8e180484a93588e370da428180c920461894314857f0ca23cbc38d870912f64afa38dcb7d037e30d22c9c4d502d1036e06d85930e360c5c1b887bd1082499c19f926f1b1e0c5c1b887bb109a49a43de8841242e36346c18d7924fe11bc8a08d568b27036c2c9831706e21ef43ca828f2839164e18b8333067e0cec5bf83710f821e4c5b38cc3184a06fc6988d8f0b2601ec104522fa62235b25bfc31706e21ef43ca93ff067e0cec18b83710f7a1e54420926f0f760ccc9338b7f08ba50049a58751245e03ac076815f1c4148be6c79217280a33325bfd3a92696501a38dc71b01b60cec19f829d06ae0a6c118833316fe0d9c1aa82ad153205fa38dc0db245e0c5c38d526f8f2a4d12917c28f01b6364c0bf80c906d20c5c1b686190c4a18a40ac884f01964ddc6124fb589661c52423c84724dd352e25e84c50879036e06d94268e9b048c15594208e3750941ba426982ae213c0bf40db86ae0dcc3de8fb504d20a34134817f06e61ef41ab922716ce0dcc3de884124ce4fec3e087930f2a08c41ab823f04ca064415584db28221d4438085cb014e02a42ed8263045e064c3a6897b02da09949a9871b1d2603ac06d8055040d2dfe6e086fb056a09e46a5845304620d5c26d900719b60a345bf859100f64c7418f87bd0f824e5c420922e9e9f104c7a753398e0240a43a84be78976493a54cc50306ce4a6c318828321521b82134c269053209a446ac3730f7a10c642092670f2a4ce2134c43104d250bc9a883730f7a1e54a1583730f763f9c6a187bd0f2a2a641b987bb109a0aa41b09315028206f40c685830e2a1c4c27584f30c3205ec0658069252607ac5f386d111a94d461b987bd0f2a4d42a17d42f04d1504e11a8354a2e30d5c0d786a305cd05be7f387a102de1d8a6a1c4f7276909a6a13826902fd2dde09f917084d318f4134837309b60d5c11f87bd28221e54420875126223fec38080970a8e504a134c3730f7a1e549a283730f821e4c3de88410f7621341ab843104d20a4c93393fb05d20bac1a78193287650f4661926916ee06fc6a1543da152050c0b0943980be02426a1cd4316ee0c7ca1c543b99b6352c5bf831f037e50e603d820684d30dcc3de88410f7621341ab86fb056a09e4149926705d20a7c389876304d2330c3d4871b05f110c62189426a85f0aa41ab942f06e550de37082ad05c950d69f39002886310c49f8c373021e22fe9fb87bc886322fc1b987bd1082499c21853a782b60baa99cd345086122fe9d38619117e) (ReplayFast.packedGroup 6 0xbec3bb81708cd719cc335944d0cd619cc06d91f5187e2e9c66c9429032a02bc3b6876b0f3e1e9ca3b9276a3eb036c335867328ee47d46478bed1a320a840ca901186da404416351f581b651dc3399337054247d45d893df1ff54cde06d9478a3eb06548fa934e961f036c58f8b03161e2df459882a104521dbc9a7528381b631d28fad2830ed519ae33980db02fe4cdc3358b1f16822df45988319287519ae06d947706ca08c41aa866b23ea001c00790e91e165204a3f8f2ea903160c0f6547f83ee3dbc37893958aa61ac299bc67301b60a6c99b8b1f16822df4598831906da0a843dd87bd0ec61e543d2822727521d44163860327294cde9488673266d51f61b68cfea66f364406d947728f64cdca1d8c9ea8f750ec6065479989650eea1d836ca8ef51dc61f8325193d51de18d831f18951da6058939885931da416453c9820e005400793c8a8eb1a8429e5473814e4e6626d93990ea13a3e00b800901851a360578bb08d134c9c3dd45178d1a145c3444e079cb6381c0758e8ea70718bc9c154078676501aa38d0d100d6017c1f8546f9d3239b40758e1aa8db0ba402182e6a8d7119c86e8e6e96ff2dfc95454698032002c0605467a64e1d9aa32c4f702e1517ea2f8e6ca8c700d48bd50dda1ba3632092c39f024a4152a30c4e3087a131424d545f9b1a114c698545d8a5a16f29e5c52f0af64f2c00f4e0383f6380a89fd13f01910ece1d983f4a44719cc911545b8aae154c17554598a6614ac370545788de51561c990548c1f1564307545380be4342a28c46f09c60e4c24954078552501aa27c03d007e0baaa26cb0305122df2a25c35924d941d62719074a3cf027c8f3544989ce42542f9941ca88f199c2e286aea88b11dc263495b92ae256c00f544385ca1584174544185ea37429b5c2a926d5092e05985e904954f369e68354a3fb47f4079543f89ce17fc38751c5823e47123efc15127a507360e681cb0fbd50f62d986f8a87740047fd542da85a1982a1bc4e3086950be280815102f51c9e393808085130a249a753998ee24e626ffc0af244137e69c783549bdb37e46f682011bfd4a2631292889bbf03c46ef542b8a06403a251c46d09ea128aa10cfd501f105160a281e0a83b0324281857b26a1500629785350c654ffe1ab86a90c0e1c22878c12921e13f8e2ba8fe30db9105e2268416a7fb0b94933d3450ee2212c9334407880e12029f4c7590e514f960648283277140fe27b903f250920a62ed8828a7a70aa418a539d80c24e724dac0a713694ce626d9338a733212c38153978aea16f29bbc67d1f9101a62c1806903d523a64748e62a647400c931c77124c54c3e2c68648a45f11e426352218ea23f54079519f89ea49a4098903e9fc714942de42d185a20d526b6c7a90ecd2dee7978e0303fe3c0a4dacfdb0ea126c62dc822481b7036c67f495980c6467a406c06303d909261248e0c8e370f042cc46238c3e350c7f192848c430d94802458b89ae104438042fd821e2dea0cdc4e31fe5036e0cd80db06e61ef43ca87bb109a3ed49548bd681ff0d6493740db81b603fc34f901d1b4d081e30087e281ff036c1ac871b062e0cec07f931306ea35b499187bd0f821efc3ca87370e6a488433987090bb6437491893a881ff1c6c06d819b13620a3c199833b062e0d644da83750f761ef43e087bf1fce21343d487950f261cd49fe93a9183648bc93481bf261e350c912871305fa034414f818901fe0a943108623026a1d8410382ed0ce61bac2c5880d26222562103c3170326081c07593989363036c1ac93128e37036c1ac93131362048c08783730e361ef43ca84d527654cbe39987bc96f7029c0b149b596f6043c1ba87bb0f7a21343ca87150966059a4d8c9b1200e036c1ac89b105520b940d2937705d126c64d8828d1362036c1ac8b7b06ea1ef43df87950e6a0a3c989817f06ca40144da82eb0ce64c8c910d22f24424ea24dac359035a124416987089363036c0cd932f06b24c4c4da89b1272d26d666b8cb7262226d48a95397a7760c841b99013245d26c61ac81a505ca0a7c05389b10c164e5c0588cb6a72f4f4c1909396a7a70dd43de879518360dd43dd93d18f5221343b1940f0e2535b69b98d6ca65f4cbc0cd8b7b27770dd43de87950f7621349cccfb502d14e5e0588d6ca65f036c14d8b7b014e18044d88cc3184a0dd40c987c10f264cbc0758b67269306fc103532f8f7650145b3530f8f7a1e543dd940527514a262f791cea2931a94842c12305d52a662bd86e493630d5c9a482e491d303ac7064249a7323cba0cdc19b0492036c474833f0d3e45245f79431015e0d643ca879d210a2a644d848e98336092406d88e922930d6434f833f0fc61c2c25d84e72536452489cd1390df1452634f83590e1612ec94d862f0c621f8c30393d292ab16cc1fa471ba7ce059a124c19b01b61a7c1ac871b186e23a45f78229015e0dcc7ee87bd09921e7438785db049123a634f901d11d11c6e06d819b0fc61c6c8a4817e8e37036c0cd83590fc60cfc2fc871b02fe0da49e886bb20464eea38dc7e30bda17e434f82eb03164f920d5c6a303560baa215c0c90c4a4c3a06dc0db1b210a1674992891e5d066e06d871b03360aa4199842b06be36441ac932f200e0a145f78dc11b5602bc994876d06aa1e7c11382490bb6179c84a8d70850b)) (q (ReplayFast.packedGroup 6 0x11bc271849721c21252601c19701b636e466a8bff186e300c606831906e21eec3de884d0f2a21049348c1b0dfa30c461784e30d1a30d434e901c8d1b400c7fd810f0d1933566dc819701b6335466d8c911a360c641b687bd0f2a4c446b8947d1b8e0d041b687bd0f2a400c4208ffb0ce60b0c37c821b1e15404615083192021335667f8db9032e0a4c06d83730f76213466a9275191533561b987bb0682213466a83191ed551fe37e902924c136e66dc8d92a8fb0d6c30590971b5651ae1b99423a0261bf26dccc25032e0a4c6dc835b01b64c4c9838cff28d6322c63380b1284551ae1b987bd0f2a4ece37e93b2a81b214442b9283a3ea1f126dcc33701b636e46e38c911a360dcc3de8795108247d48018ffb021e0b0c0a0946a9b730cdc06d81411b7230d45ff8c0d06e61ef43ca884123ea51f26dcc0db18ea065c1499283281a34646dc91f6a81b47d4a0652838282065c1498337250636fc68a83730f7a1e54420947da0063fec08782c328d73c2ca34c21902c14c1e272930685930454164545f81ca05eaa17c03501854f5e15d8ffa9b7321346df861f1b71065e0cb8bd6a45b0c9c1b851e98bfe1c1a8d2c319064232326e0c32719ad36de6e092691b6d425604781608b47022c0b04197832e2d9a211c6c92245065e0cb842319fe036c2d18c671f6b4f9c96c45a399860c6499a8d568b130dfc1c194692459108e0bf91e906ca0a442c484e7032e02bc2d18fb50a060324141863127ae42a442786e120a2055c333866d0e0e10bc263842308360fbca2f4fb59b2633fc5bfc3730f761ef442687951f6a4aa22d1d1e90b12139c0cb86c90b46140c064900f0c5e25dc89145a3868202bc67f83730f7a1e540b18b7f021e1a749f984971fe6168c23886e48d93139c8d242b185621c620cbc197018a02bc8f4829128d51a0668d83271b89065e0cb817e85631864145419981920a0c0a0884e832f47a40ec80af0b12036c4bd8c75032e0c5c98a819106961a046c7832719fd065e63a897b06be076413286c9066a139c20282f11cc63cbc0a093151db20d2c1a982b100b2425438581d10c0a0984219878b229a3c2c7aa904108f606640cb83908d93076419b931503220d2c340c6c90d01509e33386dca34b181434d87068d03139c84a870b0be618148d246778cee1a0428f53098b6e4c228f4d1e917ad508e1b987bb0f7a21343ca9255096605a28f4d1e918494fce34e86f8a3d3036c8f48c74a7db1a7438351e999fe08a4a1880af23d14e2600180e4a2cb0d84a175133807a45948995271a4e24fcc96c524d8cce4ae436e51e98f2a1e743cb816305730ae41224b7d9fd24d9a346c6731fe516266c88b672712036c26d858918963f745cd45898b121a345be832727d91626346924d176216248f4524da69e1e543de837516f91a3606d8c75249a1a34a118ba706322ec2a11d34f0f2a5032346d4230f7a1a349b087508d1b0db4346524d866e16d4926940d8f7a0dcc67f524d908249328f3c47308e20aca143c28723cd4e26a13940c856f0d1415b8244a1ab435493450578ab2415a966c557037136e63658db909e61c62941c61f01d23dca411c39d28c1092622e938883cf2d9c6c88cc303ce092406d947706ba4a0c150823f04ca136c67f836d0f761ef43e087630f2a21043c981872622400c3a88ffb0e02044408980a90cf61a142e5872b0eb2208c2f5897900ed24ce96687c6925f24cc4978cf11a12448c1ce86a128c151ee3508691270551e601c8160849309246c85429981a30cca12c36d27bf400480c47b78b964fa2124c1e701b60d74a3b82530f6e092464f93a986da1ef43ca884124bf400c785921b85863fea45fc6a10df109260f3834901b60d743db825306964444a3b8e631e1609240df88be850b19540644249850a03ac12448bf981a51ec1b682c3117d1ede06d9477187e2ffc0df93de8dfb135408a81668b131e54420921a84131bf492f82c680ef1edc3948589038e01dc104503189b604548184b7d97622df468b5355a62240a493f521ba69e40645f54b7d8cfe0a22587c67d05112c0e29086b08cd7136c90d924883cf036c0f38b1f16fa2cc45a083190cd60dc49aa8b028cd7036c0f38b1f16622df43358b41063251e2335c1e701b62c7c59882a116fa19ac5878b4106320db43dd87bd0ec61e5411393a920061d440878115014e2dbc14d860328c2098c1cf839d03711ace36085be83cf364406d947703ce51f4359942506ea404ca145425a84a4c72359cbb10d1a0654359547d81b6312c61f8b9b26aa4c720f3c0db28ee079ca3cc66b28f144fe1b2913f01920a0c337884f02720acaa3cc28f01b631d47ba86870cfe363c9b0900326220b0c99bd3371e154d863ca87bd28f94cde67f8d571af20db43de86f90f2a15d42ab93610b7d1ace73186b31e153ae62ba86e483cf036ca3b81e7191e30d466c8d1905420db43dd87a92449079e661829501b651dc335829b266e06fc06d947703ce3cba0f4c2c31d71079ea3b81e903ce15e4290800303723c2c124944d84063dba9efc0db18960db43de828504921e540758750a66f036c5ff8c0d05420db43dd87bd0ec61e541138c1b20061d44301810f022a029c1318c2f28c246ce02391b2a4ef1dac3d382c499ab335493a8cdaa3eb1e54420900305823fea3bbc13109ea) (q (ReplayFast.packedGroup 6 0xc7c55d4ab5950a2b241918ab49db315bc87a4e1d88962d226e0c2e90cce36fea2193ea9b7b1ee42854db98a7214bc3704db7801e000c0934da98d2251d26d2cff524d130c61b48c309adf13949f64d6b8172179c9384c8f991e05ea68ac4e521421c2a128c68304a1344e92a902724fd3366184827499af15448194cd58ac21ac2666c02721fd323e1858354925b24b497046e3850e1b8a5c5d47716622c7c18c8b4083570cf40d5430b86162e2a646ce7b01d63aa2474c8e91d25322e033907f02a5066600293888267001400180e280ef04cc0f880770332322c14d492d802a003c0704417a01e4e7c2634199833205fa0f3c0d3082d066609981f1125a01dc14d819903cd322e9f2817e83cf04cc0f880db03ce0d6c89f4c358c0e1a6c3844c3387e611a2618d0232891306e27f929a9717041c4d6c66f056525d60ca8b409263135490a48fd837e0c8c9c992248fcf1394249478d8ab21ada2f0c6a523a10c0609890d4841701ec105407781b631d40bf88fd125a036c4d6823106ca01dc152835b06aa1784180878d06864c1c9b093b28f1b119c498430188ce43741808f608eb31e340eb45e1986204ca03bcb8b135a0994099892d047e036c3f3947719864d8467f82a102660dcc3dd87bd0f8236444ba897910821e4c26d90030ea21c0437f87630222044c05485e10bba19ec3ac80768fcf2e2c6198339183604cc23390dd1ec20c943f38d189867335467f4c1b8266306c618c32519fd306e20288fd19fe0dcc3de8d910f2a210426d947f0dfe405c0cd8673266e363a5c5cd151b7e2e2c1b9940d09b651fc3de8da50f2a210427190030dfe043c3398ff31b6d2e2e68a880f1ad526b647e829a935702c4499d421262124c686e8f60925f07dc70e492d91fa0a72480c2a104a123f60f881328f571af43d548458d7a1b1c93547ab8d8e4b521a3c2290f2d0be62969108859313dc878932c854b0d6c989413382662d9a13cc2a106da1eac17c419786b61a3c3854133832e0a34099420983b20cd498a413396ce04cc0bf419ba436400a099c2090692066c281871f0c32065c1ad871101b60a4c0998c4b191e322c13c837318b61ef43e0845310821cdc3248ffb0b0e16343398c8d06821be2099c209032e094c149835b02660b2442283730f761ef43d4879510820a949888c1b1ade400c7fd82c3068e0d0478548459a3234543f3d35519e10b260998209032e096c12c82930336140c1a4871f06b6036c67f87e706e61eec3de87a90f2a210437e82c9068e36a411583fd25010d1e06d8dc109b60d1c3a890031ff6405c97882a105f202a405681110d0a19ec6de89ad135630c2099c19704120d6c09947e78a061c7c36286bb06824a0429183fd04561adc5f4846908720e9c002800301ca213c09482fb19b251fc66642fb863224ca115c4e3087a08ac21d42c9986a406461942a5863247d466c4209841205fa138c55f229909be0c993be84a30b2437e422da22a4f1a104c0db18ea066c1048197045a33fa127c0a1080508b698993e7276613941b4902320021c32113c015001e0392104c17f032e0a4c0cd871101b62e2c1048c8f1896322c13c837318b61ef43ca8db9015202b406d8c4b187e2ffc1b987bd10824bc42ee85e10f821cdc3dd87a108a6240447e80c90c3219242c68c8d1a26089c3b1826f054a0a8c0e6420983362e2c0cb829301b6082461a8d1919b20dcc3dd87bd0f421ea43ca86fd262236a46b784e30a060da406486190f8e04a442780cb04e2089c1aa91e725964a02104cb8b0336065c11f80db049e3704a1482510ea2400c05380a9015a04441a382a105f60dcc3dd87bd0f521d8c3d2884105f2061c113822d04124064342867b135a073217dc2a1125a24c468b867f203220fc42287a90f4e1cd417c82fb058e1bac02c90bb0fcd0d1e66b93df1db109463ca87710f7a212c1b790191a2d093e06d8d13044e094411a824f125e1e547ed87bd1db20a841a3492fa8fe4c44801810f125e0dcc3dd87bd0ec621049eb4ed986e6327a689c6bb06d20d549e482b29717066c0cb82930e22036c0998c8f1896322c13c837318b61f04229873701921b1430c930f191904ce178819b02da065c14980c90d8a1b3c0a08335109e032c0998d9084570e4c23441338c32036ca3f81330cfe4064424884b1fb61cec801822b26220dcc678422b821e08ac7ba8327057a34546848f252696086c673858d1f9508ae7ff86b0826730cc4d689ab1a2e0dcc5c587bb0f7a1e843ca8d1304e21d448018ed9045602b40888059026540062fa941c9b8f438424b449b89c6131c210849a9b8b156421e419b83362d9a6e0cdc11896469461f4dc19b8a46946e04dc59a2e0c7464f419b83360a340cb4dc3a2de1be26dcc751191d369e29885370c65346e00a8007018532162798d82833705fc0cd8b6698ff0a849e84c318bba0732601c4e70a0211bc36c84c707fa42820cdc19703360d6c9898da719fd066e601819a8d034064800922c8337036c0cd8c911b8a346c34094251b8d066e61880db06e61eec3de884d0f2a21049888db9191e319c6468ffb200649a490b8673021e32140cd8c7e9b7330c466ac3730f7a210466a4d13864e47d46e14cd59b1e40646c84c3181b6312c68b8d19203251fc41f88491a1221347ed92692622400c6898cf1021e) (ReplayFast.packedGroup 6 0x15442d681c716a230d43648afd0e662d220e3c6f10dea16b42ab85510486015c2d78b5b0f921f8c7b58b51063e071c36586c50c351f2662f8c350d922e4c62a87338bce3f1230dc7e305d6351c6a8810f229213cc69f871509aa1ccc42841c7995e1f8c61c4057848616bc2aa85510aae16b429f86f50de22dc4671894500ae2c5c5a7831f1871015e4a286f10dea16b42ab85510aaa16bc1218ce30a7e071c19280571eaa3dd47b88f0b06ee19ec2f185dd030649648eb87bb0f922134405861b0e25071e59483191eaa3dc478585e30bca40e202bc945048615d437886f50b5a155c2a885550b5e338c29f83251eaa3dd47b88f0b06ee19ec2f185dd0306475c3e487d31016015c79781c7128e127c5904057a78612749488e931eb209fc02b8f72928f07d42b88e0d07c63d624a2c6f10dea16b42ab85af16e2338c36586c5170225145ad8b52928b1bc437a853f0b5a155c2a885550b5e090c5b88ce30d961b145c08b83169a25144a3832524b23d547ba8f711e161eec33d85e30bba21348eb87130f92186c4054b838b5a2c146714b8198c22c1462c4b719686338a5a7cf551ee23c2c2f185e5006642da5a1d3f105d52cce9f38fce96432c8436586c51a912c8665486c319612c16279929506e5090e2d785550aa2169c2ab85ad0dea1bc45828b8116420bac0878c6904862d3c674831f195a1b2c3628d451766353a121c5551f16090c6348b210de21bd42ab85a70b5e15d459982a927ae457a599cf1b292207cc1c5c80d1e89090e121838b18d21bc42ab85ad0b4e16bc5a18e27078e2dc45998b799f42450c24e8ef505ea3d125b8c6e705e23f2483c8f1a96871bc437a8557274e2c82121c6f10dea16b42ab85a70aa215542d78b0517022c846348b4305d6043c8a48b7109b60c7c66786cb0d8a0aa46d08db122e213cc5f18b791f8a1c5412188510f2a05aa5a1d1491a152c8637886f50b5a155c2d385510aaa16bc5828b81168631345908b8318d21264087831f18821b2c3628c87192a2ece279871527ee21425c1c5a70b5e2d0c59086f50b5a155c2aa8b831ed632047c58f1b291e11fc0f98e271d9e3d1401b917a97071bc47e44b438de21bd42ab855517662d0c24c815b29212d0e5a186f516f20afc7b54b798aae3c6a5a1c5af0b4e2d0c2aa86f50b5a155c2a88b05170231a418c8b330d961b145bc8b8309e6484c7fd4bb38de21bd42d685570b4e15442aa85af160a2e045d98bbf16e131a637a8f6a97671bc437a85ad0aae169c2a885550b5e2c145c08bb31a162efe3438fc897671bd45adc3251ed52c163f18d6f186a1b245828cf3189a2ecc6748b431a160e240ca8f0c960b2c145a78c5d1a7a2efc6958325022a065405c8eb1018e392a582cc6916422dc45828b5b022a02e41c48ebf018e3992634cf6b064a3e2c640838918d133761a4834b22860ef418a4c93a8460db25c0c6f50b4e16bc68e8b811ed60c9418f8c9319ba0aa48b8829ca94b137424954a388d23ec270dcf151c3607fc7ad54a1898a12fc249549f89f248a2a4ec4dd0926526e2608512a51736dc94552f9a7d64be2a4cc4e30925525e78a8fb9057e3d82a4ac06303d5524e1de86cb093952467b58f1b03fe389aa47cf1b03fe3daaa46c4df221a144aa45c4dd1fe54ebe1ab81a5275d445688a8170a11713bc84551d185520ccc8e854898bca4f8aa43c5ff1add108e6b785f30845521619393c8a90715dc1db5481864e3692a3ec5f3239d2fa61a08be8a69b0d949a64c3586b630d2642c4ef1909471619d91c4895b01bc2565477804a3c52827c4cf209d51d61cd811d003d51265a38b27233e2a1289bc1230d4a44dc8a454298b021b928a4c33f229150868a98168a37704648dd53ed8abe0ea29f5c00d0006030255dc43315754e4e10181f51e7508ee11d85d8a7134e2470793931c454f7e26284bf092d4f661ac870ea117422c28453d7869e0d2417353d189de42729e4c50b213342641ba43f187e20dfc1ca853c823b11cc08e53bf88e6054a9d9c4d11fb14eb68f1825508714e8629c852f0db94e7e2778508a7134e247c183c71f314e4e1e28e14a7130f341e98f7694af298c2218a56a37711dc8dd47418e8204d270ec14927a5279e4f38e1d13c94e1683683a12122157c17553618aa6155c173527589964af2529d27514a54cde2aa83a6a62733e40588a46a5cb139c21a522f855648ba970c52525c948be156922ea4eb110c52f521ba6ce24a290ac2a906c60c5208ec2ab023946ee15591baa17700ec1d242d985b242ea070c005000603828d2c44b19c1463e17582e906ae06da8b7c35727593d3e7a78f5ea29b3e4c7d483cd1c3544fe2ad83a09577156c9d04ab5869e0d241764a8d956a2aec54683211505442608f80489e57019401c80908ee713c43b981709e0f00e4a1c4efd85ae4e126fac2a9231d37be27685069bdb37d47048def03ee080c6f64e099bea08140fd8dec9bdf37bc0fe8ef89beb37d470481f303fe37b2704cf2b03ea38226facf071dfa07e46fa50ff82ea05824f3c4510886279a6f9d0ff1be607dc1018dfc9be737cc0fe8efaa1ff3c5c71181f51e7d43c62af86aea1bb0aac08c810ca1ab050c25850bba0da0b6c24c507fa0464f641aa503389e21422033c52d0a421aba02fc06700be0582800c6731f974ccc37f4abb8656))))) (q (q (q (ReplayFast.packedGroup 6 0x76220838106fe0fb44c085b3003a14e437d852717021abc2208b7b06fe240c43e888310d619f45d98f9090fb2e04481800b003211045bd80c30a721bec29386af10fa4ddc4b0487d86fe21f2481c00b003211045bd80c306fe21dc4a9887d81622ecc734401d88820dfc1c083ed130216cc4af86fb0a4e0074009800b0a7200644d78c5513322d6c4ad8bb310fa240c06180b101b619fc3588e6698ab51fc4814c4d811e16f25bdc4df16f52606220895f13022dec26f890328fe2d6c4cc498192a221c49aa8980920721f406d890292bf11041bf838107da313462a88030f2a210461c8c410ea23fec97880a70bb610e44a9867d12c216cc435845512bd3136220837f07020fbc2758c4d18b313b44b94c5589b6141a626c15725a531063ca88410b161d4261cc79510824de48014bbf8a0243525d9c40f081a4ce25c9d02925e12e0e3ca8841200611fc7fd4b8186fe0e1426e8b8124ce12525c0c37f070a52925bdc38306fe4b0c21b85db16f3029c99c4b718a1e403a5adc38306fe0e142718493286e10dc33985db28e52d4e23f839096a315ec3289118969f0fac5a6c65f0b852c86290852b0c2101f6075807c928b013401292dc8e031aac8e845e58bca133c380492d80763fe241dc4952472125a418c6e9164520be37490788f670fa42aa87b2905b16043fb47ff8c8244ba3e9c15702191f2e2e3863f0bd51ec6267908a82cb1dc40b247af8f96446a246c047091901fe01180f100fd1eb61e991568f07478c22d91ea8e87018c01c820f01211cce2af948a8d1711242f1904e8b3315ac2cc46638de2438a2a6c56b22b5147626792bc8a37132c99245198c3e423228ac4f1213912ae1ac84e124d910963e187b90ffd0f8e190836c865f0d5c80294130c690cb610a8f4481c3038439982f384263d1213dc9451f41067e3c091d481c31b9c3788c690e6603840cf81f1078215d47c58fc91f62088c4a28e271f42009c8a18ef505ea41e40e8d2fd1e35067e22082230fa5038639980e1033e3d1410a90731691067e070819f1692088c399419f8de23f240e883c122863bd439981f118d200dc2ba86e71e36062c8f1906d08f6067c1608ecf076e0dfc35e84ab04f614f20cfc2f5065a1eb40cf86370a31074663483c122863bd417a873303e200dc37382bf0a9a07441d3847b065a067e3d787ad105a18dc0cf427b87fa12220e8c02120f103861e080e103a203841e085752615074608080370de215d41d383a5084a106424483e2820312ac90e40e18e66088c3788c690e6647740f88fc91c4e39dc01180e1169a1e2a070ce2723ba39dc37386f1006e31a439981f10b6a084c7a2804f01c2040417886c50e7a07540e8856f04ca03a47d240e180463d140278fc907820e9c8f18f1b23aa41e43c282f50e8601f407580e104ca47e47d040e19dea3a940ba80e08203389c8ee8e770dce1bc4634873303e216d41098f45125a10947e4857508f609ec0878023009e06141e092fd1e360afc2a691d520f21dfc3c182f305ea1ec4417832f0d16147433183730f76040439080970ec509ee23d80230de23f2439981f118d21b9c7f98ecf058220ec28a851b0d1620c413d8b209077013c0f891bf03a6099401181f11dea2d3c03e80eb10763a925a7c02303e21cfc5a6d06b1643475410d8f1a925b0f04232483b82ea24b2399c7331642011401d86f50aea20ec1e0941f1693389c7d083cb1f612ca65bd81f903e637da590c733000615d41e08b2120ca251e4a38fa0964300dc2ba83c123611f2615e82bf1da11cce01b8575078216fc3e487330cbe1f4e7138f8b07a23ec2399c6e70aea1bc401b8c690f921f4c1e085bf074e0e942718e271f923e8483991431e8a3bd40fc82f50cb62c84220873307163c6c0129078964300dc1d383a509c615d42df8c690dea1bc4373883b0cb63e5c7dc8733228641cc1c593ef1e7a51dc78a81f920f11f4e4a28e2707961f4a4a2ce27078e3e2a3e4c0370aea1f244a28243128f3e2c1e18fb0928b3e842ba83c122cd22e61fe843a916f22dc45c831911651f261e087c9006e0e9c63486f11f920e2c78d82bf28c63d140f9914916351f4e41d8fb08f930f0401b83a5074e15d42df86f10486138c32d815b24891cce01b85750876487439883fd0d7a43321f1cff3076d0e2e12a91ac84870fac11191b0833f1a2c28d91be806f015c3998fa10dea3dac3788fc90aae169c2d7803700ae15d42aa8f8b033e1dfc31b86e71e3600cc14d826520f247e4178838a833f155c2d385550b5e00dc7c5829d047e067c78d40578aaa3e2c71386f50b5a015c7b580370b5e155c3788027078e1b9c78d8fc920f20bc45bc40378aae1bd4a4886f10aa2155401b8f8b06ee31a412185af0aae14fc2ba8f1b1f923f140c181f300660afc2f185dd0bca3d140d19103101a1dfc3c28fc70d961f3c1f183911f4219e42b6c56d1015071e81081d6806f1bd42d68557038e52447b58f1b03e61f2401b91791e891f262aa86f11f163f2428bc47f1d9d071e37886f5038e1b9c2aa85570a7e145a399c5ad234d186e01981a28a2f3c6c7c58fc91ed600cc15f85172196068a0e3c5af0b4e031e11f829c80af090c2d785510aae16b402b81c719d62ce43f18d6f186a1b246218ce51752338408a81950172179c75a80c71ca1071e02b82430b5e) (ReplayFast.packedGroup 6 0x12c011807c99d703cc674cfd502d1201e265850684bf400c4038750807f00fc12f82df2545108e3708df50db5002e005842299cb002ca3a4ce1801645ba667c00b20fd33360058d149963002c6d44c038016300a5bbc00b16ed1eae00587aa908b002c4224caf80164e0a656c00b28f532a60059352992b002c8cd41db8016076a215c00b0855321e00593809903002c8914c65801649aa315c00b0c55317e005933e8297002c0a54c4d801641625c9c00b25812e0600592c89627002c96a49c380164afa4d4c00b246d1fee00587fa932b002c8674993801642824c6c00b212514f6005853c803f002c00f456d86f215b2491d0650a56100a247c65b091d1d0602680fb0e82248a4c0c06522d115162a2906f216121ae01c886a807b00f4872497b80760e8a491c025225522be2b590f491532e6405c8c648f133544630947f1a8101fe2bc8215101900ae015878900fd0dbe85c836e8a9b09ac02a854c914b136ca1048998aea1b6a44acb13162a0c8459146398a421b6a29cc4d108fb4f9c0b4438586e63fa46a1438388aa42721bfc353069a0b9202bc5c30aea015c2df401380260dfc736840d1cc90dfe20884131ef9004e7d58e73081e3e12005c37f0706248c005897b002622941c0c4ed12d90dfe005897b09e225b4491401388fa13fc36b800b12f6004c29c838312460e041c28639096204a445789811152226444a837f064211049e4498180161dcc4bd4973821e3f3a4b3c32b06e922be00584d112f511f6491800b12f60e0c457896c870705f41c18b9308fa25ec268892321364c9223ec97b09a226a44bd847d111740f4990447d911625ec0b492b308f91f1619287c492a311549e448df89de149e26790a488fb11f429382a511bd25262689099264924ae22a850a924f462c401438387060322488c1ff199923c61b1871e916b13bc92a487188aa14620a8c4ef02a1162610282011bed14d671081f51e79149e4b380b111150e0e1c1800b12f50e0e1c185270c3222d21c1c8710706112c4a845278a4e004c4c943838a4e162429380130706186445a847c8707149c2208383131914be9538f8c8a4f14d42978633131a002c293817f08ce139ca15447d88fa270a457c4ef09e222ba293c00b12f6500429c8b8106ff0e041bf8526917b40540b948b589a24232293c3ef0a5e149c1c0837f189a0fb23f3c3192835145626885148a7326343f384d10d8614e44ca8927113f13b48524539931a134431c86c306fe14e44a484ed0a0e3e2c40187950dfa3f3c48888f08a731b0c4c088b5125622f426886c3113e1f0c3dc8538916b248c2768981131a13441bf85071f16200c40487950e76227c37e8fcf116a244623f869f1f91227e98e86c5122100662338fb08027420c44f85050026006498f80e504d225cc5c0489f92460dcc26887c30f72227a2c4c2a50b1131661ad870c913f316444f850698b331640a181411b71316600980190a060da498f945e913f13c444f498d88fa263262acfe727692e4e1c08385177d2e0e26a8683201926fe1ad86010e11269e1ad921e8707139c1c149878dfa120e919848292e716cc9714965887a197421b494389ce512a461c69f06b20ba23bbc2a1063a1dda456c4e509290cf619e81a505d5221e32b80c890fb200c420926082a3112c284401d8d4a4d6a005c9231702002c5c185b3130e2e04005846102a213ec9958c39170616dc31c801d1186259419591532622221a1c1c38306fe4a820a8cb81001611840a884e10a2613e44c98fe124d225ca0a8c00b17062e042db85b307020e1423e89c3137e230c19583711b4a1eec4d384f909624c9c9d08151115921ae10e81b8801721f41c18b9309c20dfc4a184370032002c435860b0181250e31c8943172630e45c184e10a2613e429a852718aa18441ad91770e1531561c0837f07de2e4c270870d06b6023c14e4c3989c22ece27d8512972718e400e898c97070dfc1c08b8110fa0fb25c0c63912852dee813921696e31adc37c4b5b89f212c24cdc4e1110713e4289463996b6266c11186391f820f1444146398702266c5ad863904223cd231cc381133618e40af8f568c730e045b88f1116b6266c1118f9902ae056c7718ec1226218e48584b7196b608644cd4b5b8016004c1e08091133526be27f84c68fcf1a741bf83850fcd266e1bf838104f521ae26f92c288fb11f4435838107060dfc1c289470a22143c26349998c724752435c86b08fa0e041bf894692db10941b9495f9726400a4adc2a906ae495a4a9c3331c3921de0c381890f2d21ae220897b0a16202439d8373124511f64ad897b003b007423e85111f6111f60058019128621ac06188771cee254444184db08261024978883f10923f6c801847d0f4613ac8074877801600644a1886b0186257c00e895310ee25b405884611cdd25b643b93551335257e4ad8b8112f5256e00e84db12b626644af888306fe200c3ca88411706400c3a88ffb25e2043c05386730bb651844b6499991062664401879510821d4420992f09333007426d895b8a1213ac27884ed07020e144ad495f803a142c441837f10062e0c4af4415816210524c0c38106fe16e404783f292c31e54401850a92bf30e44a9495b913e43544b949039b7a2122441c37f1f1521f62888b7090d7116c5bd401d803a250a29ccc590a0d)) (q (ReplayFast.packedGroup 6 0x22ac26a831706e21ef43ca8167021e44644209421278a403c86548b3a2a6258a455c3170a5214ec358909310f222ac458d43b133d22aea1d8c93120d229e4de890528fe2672447c2b1111e0d8c4c484db0a5214ec35883731f961ef443c879520b1223e0c58b4313110ac60be836305620cfc0c591490d86223c1ab90f5133e23749fc888491371974131488f8322062c1728d43021e2704455899f09aa519c0b34363a22a2624475836302fa42dc9d2889b11ca21b49e3896e86c7223c1b184db291223321b1c88f06c6136c46c8d3d10fd223e1b1898309b6063c0c5943b2842491c33f80a70bb6098c1ab88f486c70c5c44789a31372446c46d912b120a47d418c8775122e05f41b188a702524d92447c31706420cac19388b1111e08fc14c488f9162063445988d3118e23241b9921502fa1eec094888f1fce4d92459d12b11f6218c0be88e115da2242458d12311620a34459912b86ae350a458c18d11a6231c46488b1242a501c094888f09ea505c1b9512389b6446c7ee887ea237136ca4451198322062c89e511591d626240be82b1003600443628153067e44549f88160a22b136c0c5815b20020baa4b1c96326222212866c63b0cc123ae86688eb13120c5c15890f583162d0e62a86731685315626d8fca91d743340c582b1067e433c0be82b1134a270445584f3283204a44758131123123ae0c59149133e135419f818d03224f4c86f834911d60b9408781670ece315444250cf89b6433a86ad153269d433ea1d92231b614336298853b0db5432e4428881242e21d285cc4fb265542de27d929ea14b0c6492550a189e25062849c15d291542361938755202d41fe81d8deea0e7133c37f506f8262128a835c4e723d141668019035821e522a818ceaf1de60b0c7695027815e058a811c4cf1f953dd61b4902290730dc441c86ee9da31a241b84e8f88ba4e426a1c191031626869fe82e692d31c5c320850891f350247ba8f25021e1f2243cc879137a241c341899e90f321e447c867d1209228e1e7903490f319fc343899c90cb2204442867f10c5217e93f894c85630ac44d083171146218c442885f067205744338865054240c443a83710f763f9c9b3890d10f1228e0be889b1342057419c8159123e350c18b88a306d9243626e86f31fe5228e3dd8fe70f7a1e54298801111ea243445186fd0ea24d9c4b480a712de3b4427c90652451350e158898893630c641ba49a1856226844c4485f82fa217a4d0c8f5123e25f60c583730f7a24963ca884123ea497a48dc0a727ce1d42465c2a12061224e22d851285630ac443646458012005c06082a51d1d0ac60be82b1123e002400b86452476030444488ca8c8b005c0be88f50562224c48f800912360a9406089250a620634004853b03224c1c6b7902727e60d242ed81550b0e0c546d086e509f61c7c61c861908820db43e087370c8a25f2492c0090036049c4b488cd022a02bc71e491b82fa0ac4465891e912721b41a0891f1126232e1b688a38f7a1e54988894c9127005c00482a501820a74444c4e12656117c2ff924e856323d427082b111120d24983870b114219cc44b831911261b2c45188c588da261a446c08f136122264448317112e0c641928893111a06440c6831502ae06340c58225124a1bc492048898d8a224c18c8896856323d44d082b109f61b14361871f0c32222483f906e911330e422086c5062e1dd43bc87950e6e41ac6b793f30bb619642c390588563268447a82b106b6408a158c889031a063c462891b09ee41fc46580af20e61d9c7f3884d25e6350c06582b111c541fe18c890ca0e70c5c004906b02c6043c813491b92760c6448d4e0986360c9448548c58012222418b84e1031a064418a812902aa055c8138925053a2314378865b0e0d231618b818d0316382446288b1117613dc88a9328924b004400b80e320e5222618b818d001206444338889063213dc4328315025205540b89027124941ce29b8531031a063c0c582250b6a4bfc14c49a1923e23d41a49307124a4f9c4d0506fa436242a4d0d06b0d8a0d7c37e89a110ea350c47349258eea3f9c3ca87bb06e62492835c92506321bf448949258dfa249282cc645198a0c6449a50398d3a3fca813c4e11ade1a7424c86f9092e4704a4d43638a62063429d8191062a0d8c36d48e19122034c47050219fd60dd280ac3490629403e05788daa01b1b0435d8b931add402e2f6900b0e3e12ec261870d069a1762805c34906a21c34802c4bf0bb1240618c89009fd3292c7eac451089e29aa7b9c45517b1293e06d8a4e9ee3003400180c29e1b0074836914883c30aa40f04ed189ba0e4c82484c509293ad6091948a9d630aa419982e89d27134c3cd4e73a74a4ed2734c23928f9399e228850a9ca3154c82347578eae03da725c6d30d9a14f270ec4d1264936f62208c389b7313c49da4db1a65e0dc26d4c79510821a3239cc73901f1368627084f90a2635bc34e948b243248a402293049aa31e54420900320161bfa241c48302cd353e1ac870a9a9313ec2708d1d0e3d261e26a8115130d00ae1e8802a9a8f15d4337853c9a8b01dc43d481b811a021c00f47ada04632022ccc543009e07f43d6881b0b3134fe295852118bd34f68a992a89a570d6c0cb8c350e1a17d429e4d1d8af61c342e6898c9a2b17342be853c80fb) (ReplayFast.packedGroup 6 0x217c78a81c310fd05e61b285310a5206340c7853b0322062c98a87550282369c18b833302ba1ac414583750256002436d81790f7a1264914846f0f2a210446191412032066c2868f14822f004400b850502fe0d940e485310a5214ec0c88ce127ca045c09540179a8a07240f440118022005c0e28d4503020dcc3dd884d24e6263a0c0c011002e24ec0c0893510ce238c2678870838b07240088017056205f40e240178392005c0f4c2b1123d06060e48938822f2ccc1b987bd09a23f2c16081e8802f05fc00885370a6218d40644011923e23744428293047e0724158817f1eea0d5c12c898900360ac40c6818b09b60044430887b06e63f2c9f18b330302218c3dd81130576044436187631e06172c08b4011856225dc158817f0022005c072888104d2213c36281590a3e23a246ec98f123e07244c481c905620dcc3e187b90f7a21043ca87bb109a0724442886d09b6203c8018ffb021e19cc88c800911ba4d2c49f897708a24e7a46ed27312ad236e26e84610a25221648f886d110a1344322488583920ac44bb4881899e23d4846898290cb0a843cb47e58fca49a2431c881110a218c4328327249507260e4886c91b346b4021849891a74c449598bce91a3139c387430d80c600e42b091b4860f0c341838354919b03ec029872081b3014c04a80d891930abc946419f928a07fc0cf48c78c6e44c22a2c2010a89230e1ec82ee887f03ec21f42fd8986130485182fd28a9204e289815d102522fe01b88be9183038437c48bb89ca22de2a985510e0d1ebe01387ae8fbf0c9c3ef48b3867e230a458c6a5287a3c32455cf752839229e2718e8e914304545c1489780622d4a3e5c5410f95147e28f88b69107137444148918322351a447c64d19ad21e6272903890eb137490c470186b21c02435c223169d186e2a7861a8cc7154c33141db86a2076a42ec55710d5216e2fb937e839b06140e648598b064f2a13cc31904f120d612b93ac8bc30cfc2f047dfa132141a3e2c2af0276437a3dbc0b126710c0615083008ee71364a10475d9fea4a1a28ac4f10a2a0dcc0768fea8e5f13449e8472b822a2cca35bc4ef25591a360ae84948c8b3f74466457f89aa04541938db08a3f3824477831f11d907260e4891e858711e49064267889a09062bf931083930724152880f1299072632288cd015e39da0e2c8e310ce24d444b86231275070e225845512b9070626793e28303133c59982c31f9504ae00d88ee822f045c04b812b099e05a43ca8803099e37bc494412b899e1bec0c582672841045e37d81810316071412081170e5608bc39681c900b2070409581c304cf0c5c5a183250035070e37d818106e24b3ca1d87bd0ce6151c3db87950a3e006c7e78675021e446446d412b8df6060409588c903860c5c19f943b0f6e006a0e1c6fb22561f7c00d87c5109504ae37d818b02560ce45a141c19216133c3468773112d045e0e282410302099c0e081c300021cbc3ae81171252090435b47df83023fec89587b711d91ade27684cf0d6e225c0b98fe7100237ba3dbc6850cf6147a375c35705c91ade485868d831a06040c88755262a24dc18b833311de19dc41a4117899e060459993e31f96151c28f867b0cf2045a120c37d04821eec1b98858838b06040e2837d04821eec98e88588483133c1bd885d09da1e8a0f4c8410f2a066c0c58f048257006c0c583730f7a0ce4492401b80120ac447f890709a204ac18b8fcb06e64f8c59986730f7a1f0c087879510821ee43a8801b03d104ae1b687bd0f861ee409588f309c636a40f4d32111f504ae9b988628037134434684bb09c6006c4798891082240ca00dc5310286058424c898124510026158812b10f2002447f8907120a13448398849109614743dc873b121237bc1f188fb0dae23b2004c12b0036002409388790a5214ec35b88a703d20c9c45841e9822a3b32095c5290a761adc375812b133e241c37e87950f7a200c99089a506e20c643658918825723d400d8009024e062ca3f87b70256244c19c81e911f21f241608eb6825751fc45084d1031a062c18c836d0542428492394210f761ef4095879510823f3c0cd811304823c0a3dbc18b28fe216c268818d030221d43aa891306320db4150924728423f740f487bb0f7a02b405483410ec61e5442088bb0b963f3c0cd8111038a3c0a3aac18d03220ce498a41e9a8fe1d5445d81e906da51fc42d818d030206443dd87bd0f2a21047e7875120e64bc408981110d0a19ec15d8241262a21d448992b3015223443b185cb051a07344734755864a07a43aa91531f9d1d56192947f10b606340c081910316044c08887551e120aec1ba87bb0f7a1e54420875125e2090498a887512264acc05487630b960712120cfe710b6060445084f1214205cc3b1805904ce025412087b68eab0c94161875520e507a60c6818b1df207a479641c5837e07149f446eb856226cc47f947f132d1abe1b087de86c719cc81a42b186c614c429d82b1111e0c5c455833306761abc75a86730dba0dc4a1d87bf137a230439a86eb0b1e26ec85c88b28d5f0d8c44782b111560c5c294853b0d5e231c4cf84db06e21ef43ca884102ce043c88c88d11fba432a463c529056214ec3578363111e22ac18b84d506e21ef43ca8167021e446446388dd1fba2212463c529056214ec3578363111e))) (q (q (ReplayFast.packedGroup 6 0x268e2258d6913430dcc4c8c4ef2529262e9e88d8a930b08a499d836c92ff200c941880892fb112c6aa4971814e08aa211d3b7084525aea098c8f044e0aca4b4cd87202e31ca4a7c50909de362a29ccd6d2449145628a85388137026c1aa42c786b6230a137c76304de0b1a4a6c00708f1248619f9432921f0d5c0d282a9134123de2ed8b1291e73f8492a48cf89a2427206ac05301aa22763ca884106ee136c801816924fe03ec01491c2836706cc90788d886fb23cc1b9437b872e4ada1bcc581149d0dde4c8898506f213441be837b23460ddc5a7837909a2268c4c58921129a25ac594890f07c60c843de87c3259e492ca10879510821ee42ed8673014e400c285810f0882162c4a7946120f60e74437c3fd11c50dde1bb88f712d2268c5a7889d06f221bc4cf897d08aa032c4a793b3203a233a47bc92106ee23dc4bf894f137e3ed446748f786ee41ac4bf437792d224841bc84ed113a2d3c281837712d625c427286a70d5611bc47b886f098e0c9c47183fd26e6253a594c6d7169d0dde1bc867309a20ddc1be848126621fc24c8cb2913221b0c4d1896992d20de24d1c37909da25c244ec9a3113913fe27f8b5296ef13fc23784e50e0e1c343538b538692238c965871e969f2ca44c8496989a225a24d1c37909a2268a594c37909a20df41bd84ef23452c4e272843f0e0d293e82883bf00d6213a4e1c6bd0fc61b1c29d49c18fc617e42f68754937b17e42f689bb8d8e1af40f449b98b9e1c32128c2a1063a09424dac6252015052e280814b02f526ce11a8233241926a6427893f00d6028442f80e492f342f4242437986f225e24d2c32712a1268e1be837b09e2468a4cfc369215125be267907f202d25a61be837b234525061f48f9886f30de449047f387fa07a21bcc7f306f225021b1c8410f2a400c1b18ffa882b4fac1dc437992de21bc20a837913160a944678963132213ec05784df06ee144c7c584291ced258e344837286f325a44a684db12d60de44b147dd8a7a007c1cf84948f6b1a3c315477d80823fe21ebc85124910de61bb837d06f20dec27a877d0f6a1e8c3cd87dd0ece1dd41eb875101d605ca20ac415129d25a60be898506e61eec44e884d133e243c362899112d21c524cfc89d133e4c9c4c8499f9fce4d9c3618970933b0edc1dc852100060e924cbc3a510e910563f98941082a21ba419c4dd0a26130434e8d6f293a20cc24b49938b020bba4c7c3a30742000c8de4415888e10524c6c67f064e135c9254989874244fc2af870693070d9c461498187364b1a4bec44d082925de341898692330e4c48c867305ee52842ed8b7921451fce3f9896f82fa22724abc32127891fce3f989571872110422d894f10de10561bb837b2622136420a49579322255c4be8957129e25bc43787f309ee0df41bd82a5119e13548c3932892df1fcc4b782a509c2144c27c84c3098225ac1c994552146056c9f592b692df253c4abc86f101e2482449c4df11251fce3f9898a8efb0df41bd84b90efa1dc40b980ed02d11fce4ab87f3130a25c427c886f12ee25fc4b7935512fb116c4a7497789f2136c1be837b2656253c98887670f4613dc361899092df4d544a784df0a2525a627b899092af25344b587f312ae12cc49089639f9619cc33f89711d6a23da4aec3ff0a79255e490837d06f6136c99884b8929b0ddc1be89458cfa134c85f92168fe713d41be837906f625143cd87f30941251626d898a927f1404914493b984e034c56f49398b02260249bd1651ff924d642f817a86df08a41b749299ede38a40fc8f4a924b054448fd03d2621246627194091ff6043c42489b52209245e2f981e892274f5c9e9490b8cb240ba484c427227d05462668150920f293c62d4905a3661a948f148ff846e029247dc043259923e6118828a91eb0d3c81248f38f861ee43dd884d09de133c4b481c08023178c00848ef88aa4aba476c575048600dc43548eb84222032473c5590b9e07a2004c0092019206e004881a91cb002468a48e38012392a470c0091a3923760048d2a918700246a44885801234fa416c0091059002e004800a9103002467243f180120fc220bc009082d21fe0048ccc90f70024658486d8012300a433c00916ed1eae00487aa908b0024422485980122162431c009195d21860048cac90bf0024654442b801210aa3fdc009190d1fde00493508eab0024640464580123192315c0090c5518d60048c5e829700240a5453d8012313229dc009172514de0048b808a630024589452f8012270a294c0091351147e00487fa8a1b00243fb443f8012264a158c009131907a6004853c803f002400f41c9863e433a0e2c1230387229c2629454833700bc21f419189f241420c7c3590d6906361929334831702e493841819f1a14bc7d983d31c4105e65948f2f1e1607d4706412b83e63d2a08bcf6f1e5e07dc78540179e8a3c6c0fa8e268023135c9f1400990da247c00b801100120a3c26d8644803713e499540098012005e0e489888013247c00b8505002207240c8818b02fe002414e820900363dd49f28b4306b9006e298853b00360d0436e401b831625f45a1801a8013072400b850502fe00440c5828d022e05e4004912b0256147c9d440098a0a062c18b815d06ea1ef43ca88410ea23fec97880a70ce6176c88c812b0012066c9ef822b08ce) (ReplayFast.packedGroup 6 0x34da070c70f01c2142c40187950f961ad41528adb1b4d1c3e6d1828f0a0a1f2c38782a508c51c3e6d180e10f961ad41ad86011b0a45946dc8199097a13143878ff925ca31ba6c2c8c718df142c6378801109a49ca463d24d20391ad64cf86b51b711f2e07086170f12313c7e44789a136142a070c0e117aa114462b8d2d28fe0a9469b40e18a0a3ec423182a509a2368c2828fb108c61b0c070908b1b09038614781430c061014361878901c21b2c11f82930cae4a442858fc51dea3f047e38f4510121f2c39d881d118e0dd26ddd0651b6e058235ac35b097a11d438586b50e1936e60a18501132612c23c4c4d127a21e226d1cd410a0a528a6a0cfd508aa34ca4b0c9610df92f3e37e8a7495b72f3c28588030f2a13446dc8ada98df13446a08c6f1b46142c283844b096a25dc6ba4db9a622059c08a8cee9b4f4c4467c4da390061e546a086fd18dd34768628d1c8a7313446d18bcf211633e46298ca518222d1c98882a1063614e26d1c9a118de203c60f8cbd1b122d82637c80f18dd36260df82789b0f286c51f947f148936166888c5328fe34926b6cd6d14f1360e1cd83f29a3b347453a4d778dfa286a6b6ca2928fe29fa6b4c6fd0632454a6b3c3191195352689281609a83359c4078d1098c3318408a8d409a8f29ac2248a589a1f13c44e94cf38c4a07a40d786551be52b9e0698c20849f174c12746318c622b9a628c22523d60fca627cc49189e34843438d0c9893343c628867d189117f622a844b19e517c62f885fd11c5351631285d89a8729ac30f8a0e9a7f48b45364d2f94ee298452a838908863df2695ca7f14fa485c53c4d1d94f61a1c5124d158bb207a2672c9d513ae485c4ec4ce186a64d1a66bc6090bee07a2666ce771d4a3d147138f1b1f8e07d48e54cc1a59a32c68d983f2989b313449447578eae142a657c45508963562656c3a923d615542ad92f49953029420089ba9913114469c4c878b4216b40f44c818896357a49ac3651269181e303909698e74b2c42d4c2388de21ec4dd839d29312f56228844b1a4d054627781510a1211546ac46078c0e17d44dd4bcf88a246925c0c23504c50d1e0a383468d6b181c35a4b7f880614cc29586dc95b749d46244aaf889633b24aec44b1ab5247e19192248c631a1c33e8aae868f04f400f403f838a0d1c5338631247625742ff845f24de0d6401f891f291a0e4c67e8bd518e6361c4148d76923f07141a3863112ba17fc22f948d1112010491d93eb265613ac48f8cfd0772299c6978adb1ce62d246118291012100fe937835909c217fc383845f24761b24a43868f1112523401f913300820e9c2d986610c560a541a0808f044a451c0b046318c623612414c327268118c667e895d038a299c31882a517aa2dfc6c5463199fa25741a381c509f60a9414c8b81253618c46de86190c5e0dcc58988290f812e065338cfd12ba071415283730f7a1e545ea93291aed25764ae8d5496cb0d6c983495d99fa203c533491f82fa0d1e1a38d82914f30d43aa41c38492229c0e193eb12b90d1e1a38cfd14ce25a45ea4347868e071448f897d86b649ba48fca6712fa355448f850a868f32046c142b98f3a08a415c8346969f0324364894e934703ec4d14b438d8223724d1c137131743cc000496989a23f724a7c6bb10c52536336810908f1208e30385f503d11e4e34483e2884b160c372429f86424dca0e2c1c51b11082e0308152838b071414f820b19fa05f41b987bb1b1621349248ada8417299c85b88231b0a33f44a6900917aa08c46c3868109b63f2c9f183730ce619f42ed87bd0f821e543c987512006029c0878c731aee4d741ab93af1a5e098c2128b6503260cac105494da16e2532411d0b7253a18643178755006e33f426d894d09be2d3c5d9844106e63f2c3e086730e6e1be46c2864906821096697859116c90a7e0e28a6702fa039c5e78ea4838b360c67e81c514ce3204147829e838b360c67e8a67190207141b987bb1fce2b6c6dc8c22838b299c0e2829f899e3f745ea41c594ce133c81181c106e619cc2ed87bd0f2a21044078b330ea2043c05381c5053e268c1b987bd0f2a1d440538b33021e07042ed90230ce6133c21284e327be262c220843a884b0dcc21287c30f7238746d14425a8fe10942778c88853f25a42158c731aaa51fc4118d76838b0dcc3de8b33021e203c3e187b9108207042ed9023099e32a44d1829f129e11445a181c51a5d2d0e3e187b91c3a2e0214fc23f101e07042ed83730f7a21043e187b91666043c65490230ce60d5c75887950ea20a4c05487c10f261eec2a3863d099e0cfc9138b43053e064c3b185cb0bd62074391898b19822d94078831f2691268e26789a3190d32a66aa8ca91b0e485c6bb81c51cce34ba654c921085532066408cfc990f4f446b44c8194ce0dcc3e187b912563612632c4cf0a1240ec84f4c5f923e1422626c2051c05300e126825306a92f3e8ce8ada972702c4594494d86e61ef44208d8524fe3552466c94d074d0dde1bb88cc81b30ddc06c425f86ee097a393c3770e4d19de1bb8676839b0ddc0e6472986ee1ca2000c37700011c861bb872090170ddc405472d86ee1cb2392c3770e492e0e1cd8498970336ec33e8da296f311845d94b5389a61a1c38143f987f210ea5a7c4df08b62eca594cfd70ea1293e1f685812735)) (q (ReplayFast.packedGroup 6 0x36e483292111ee251ba3efc143127e16048dd8357133e17c4366819900d643644ca89a9035e35140f4453582a214d43d2c50502fe0384271846f0ee71404639846f0246050c82a9141105a24fa29ac50502a21dcc0bf80e10a0a32bc1b2846728161404237847b047e050c854893f126a037c6dc85810c0206b41cd808d23e20f0478a8f810a6a46da3b9c50502fe05440708607828624fc14d8601a5ae146e0479210896b14140bf815101c20df6091801d067e050c49f893902c10546282815102fd0cbe25a880682a3054414781510c0e1dcc1be860106e61eec3de87c3109a1e543f687b92622146c80e8673065e13440b480a7100e142c25a844109020e1c21c451b9abe146c6a9437d86e613443e187b906fa4c946ce82171b3d1dce303815101c2267c36b80cb06e609243dd87bd10820a4c3b987a5242e30ac66487cba80a2daa3d2cc29198e50145b44773984232fca028b628c0f054407083730d860a4c3dd884d0d9649cc6168ccb16da0cfc18f81bf25223ca21bec7bb109a0cbe9398d8082a313443b9832f02a20a941be87cb0c0e200c42092171b2e1e946cf47cb89a236546ce87a588aa4f42197c537065d1dce26886c32136181a1becd7f1b020df46bd415189a21dcc27781510706200c9b78d588ee7203c6af432f865e426c268860792564c946cc432fa1361dcc36b832f125636541f18cc4865f03843b9860709a21ef43ca81691f9e029c087832f09ce4074305850b088210ec21c84c507fa20b45df432f86d20324369928116a20cbc291829b21f64eba3b9c37301c21b0c30387bd0f2a3f3c08780e910b624844dd4607a13632bc2854537933e0a0c064424981924ffc31288e2842f19f47e540e1842e28f4282817f042e03848ba8a6d144209242378501284a1fdc537426fa81a1c52070c2171442038412484d10c0e1b2c3e58a6f14621f7c18c8a590ee610449674249842e2884a358a64842f038410b826f04922b0c27884d10f4a1e544018509155e11543ef8d010a6e34123d2d31102ce33b408794568493085c070824904de1e9468188df1a0a11bc28087f691bf40643ef88491a1e33b23d2c6071a0a1f7c35bcced124a14563618d0684df092410b8cfb099651fc37e8d050f2a200c1378d030a0e1a0c25a898684df1b0c6838925054a33b2124cc47042f038428a8217049209bc35b86810f4a112c7e7810f28ae32bc6378d5c8d6f11544ae8d950a6e1f7c6cd426f889609bc34086b70f4b1e543de922c8d6f1bf46a982a51afd09bea358d7c8493038428a821708aa112c2688c6318f231dc30183730f7a09bc3ca8c7102d2029c124426f8f7a210490b897d18f5085e282817f0a02145407088df042e09bc23787f704de13443d286b71b3e40643ef88491a1e357a3d2cd9b1b3a24943ef8d5a84df134413786b712c2360235bc4ef262e48b2137c4d11afa367435b86fc842f140428a80e1133e240c1ad826f08de1b5c27284c70142050c5df8581076a0a9436680e50a7a208c11892c707360f74061816104c6085c1a1426f9206237c28a86d712e609bc4b08cbe84df0c9c1ad84d104a20a841f1937328421eec3de8d53014e1e94305901d0ce609ba4b9cd7d1ad2331a481c8df09a2145407089030dae26e41938d3f19920f8c9b987bd1aba1e544b994569a7f406433f87df109242946598d0f9fb64c424dccd9b198e1f7c18c93731ab5240e48186d7137235fc1288cc8937351fc33f90a5197d240e6be947f1b35237e26888df27a231f246fc51518f2142c404873b07c61b5c61e487b9206485a3fbc35b09ca131c5df85810d6b26e43fb451581c21ad4225887b0a2a2aac56a82a515c651fc3ef8ad890f7237c43d8607054a112c3958d5290f7237c22584550882343c3618d3f1b0a21ec48c8d969b0b308c6ae4d3f88aa1104640887b1b31343e687947f0dfa1d9c361884d24e6367a687cd7f0d863604611d40d24e5237e2258c630d860a9463e88df18f521ee301850108de0bdc1c984e318e64aac43d47dfa8a2499ca2b46b58d6a03843ef8c230c0f0d6c3034c2389a2308c27789250a12200c3ca86fd054a354a611c6c31b021bf43ca87bd13621b2c66547df89a24f4426887df0d961b0c6cf8ccb214a0c64339937328a2357a3efc6c31b3e51fc6c046b58a16200442686c324e631f2070c0e1147a1ad407087df144234fc51087bd108229b4525928f088629bc1528a588d6b03843ef8a2109a21ad44d886cb14611ad63de879502d21bf453286b5108229bc5328da90b16138c52c47df8a0a455407084d1184636146d18d0f0fbe275a6d1cd8501c2308c6d1835b0286369c23784e5127e36e42c0899f22ca509c3854da78a16200c40487950e761bf49168a749b4729b45378903203136160708a209847038451084d10f971b2c51889b10f861ee4361850909de29c235ac46f09ca0d6c34e8879212e407490440e18a0a03840bf453981a63022070c5011b460384237853917aa114462b84e318e6338c3878d350d021ad229cc0e108de368c28087cb028636e449f899f22ca42a42c0921106ca509c61185388f97368c070846f0a021b0c3658db921520d943e58539852614e2637c4e5134d308e2719499098e2b6e894841928dd1f2e2718c730e1f1b1c61140e19b4603845ea845118ae34b4a3f86b592fa) (q (ReplayFast.packedGroup 6 0x13b46c54d4389ca4b445bb4d4188d61e8a69fc35f219134be05c89c68edf511400f46ed8dda49ca266c76f255112de26684b69a4729fc84f8a0699c333842014d1f816202e45034ce18bae0d524c0c4e513012abe5578a3c907320e453847df8fbe170a657cd411fd10b766578d4685a30b74168494186ae3382485c3dd1281067e2a8890a804b00940cf430d841e0c32688c083007d228e3788e50912f152c44b45438a86228a417c201105d343e4da83590a5e1c242fc88e299e7029400f4c81990229c2221cced0886338a658d2d917591c2e1ac852f0e1532b696c8bb898cb03ec06c44b798ca427c2f484b7241532862f481c0985b30b451e46a986b21aa438449bd937a35ba64ec39b0091313630f8d00985b341467690eb1759308652c85e913f92efe35e86a303d108ee200823a8b330f4c2cc4b7194da2994518825114412d4601d83a895d33b1c0fd8eba94af32c46f948af83f622ba070c0e1185129062c48e289473033c066872c945b05540ab8049068d26e63418ae8932b1b5c94848ad88de22b24c3c4bb221925ce1a9810d1329258623a842e8b8b14942e2495d88a22d2a494c4750db9240e11980a480c30184032922891bf1b440f448c9a28e12c2440c4bd09764844258414d829a232243dc0d3185520e657280d31859052e00a8007044e052a3fbc6f907da1e941fa47df8d8e1ec601b85be8f4b00ec9f646b7822e04ac305c1fb04023c0a304c929189a38340fe8f2e8be33c5429bc537040207cc79d45379eba07dc79345359eb607cc79c45198c7e3d32095c12b1e41112625d84c308790fc6290919486fb149429685be85b320dc5b8415188d23504a3740e181a62b82041c2d902a2038428285350a0a05fc041828f06fa05443fb808286fb03841be81508107020c51e81510f4a14620a8c15105b3020c51e41518a0a05fc268808302a24af4683415181c211240a8828f0c06020c1ab82d90192267c47186290d9a06bc86c939d00d614dc22086210b520fc229bc8871f6111260418aaf0c16054428287b11f6105460418a3d0a0a05fc28c82a509a2020c30385f102a214dc2248607211517c60418a3d0106181c28c82a5010605442858801109a17c493984488be31414041817f0286054428c82a51dea038436b93a31e8a4e347b582f5193a328443d8ca28a33141404185fd003111266888d2310f634920a8c151051e020c51e815101060384282817f06ca46ec19f86af2152047c87f808d08d218847d8415181c20544041833f122a1124365829313764a4459e885b1ed63d140fd86551f8111260418a3d01061ada0a8c0e102a21b0c074885b0be1054604184d10d8605445058a41148e28ec224851882a3038435e86090d8e0542304c0830d8618246af8d1f26aa3492357c501028624d2310c45119c5182e6838609955e13442778c5f19d9181e22a8d008a7314e4561420787da00ec1fa419d897a4d8a0a8c8230fc5020e282817f01060d9407090a904620d5c0a191bb0a0224d40d68207017e09f44a993b704c6335c30485f70c1614d40a886d313760672041c08302a21344481419d89a2511c0ce45f1867e26ec2c5c6a3006e1be20ced2bd1f9229e453e867d14fd020e28280e102fe05444cf86d72746067404142d9846a4a220cec6d30d9a17c40a18357056a08fc0648f451dea189402c88e30a7e06bc86c8f1b273a33cc713819d004a476a124c9ed13d621ec4f740838a0a0384103817f0dae4e8c4cf814302a21b343698cd704924e3414d83c106ae069404790d900d63d1477a8e271ed63e842b88082849314147f494a2840f14140bf814301c246ec280820708de048c258858104920d9449a90a9000a000c177881b1102058424c82cf0c410926282817f02861404103846f096203841be812306ae162c1248601238e0b6446f83330d5d0b660a1850108de12c42c08db9242245948548161284e0d3c16c82ec8493081c2c5815109a2351c124458b8a0a05fc07087df0c0e05fa103c58b051e162c282815109a2081c220908b14e21ec6443817e8493422c53842078b16081c0a884d101c21ec4149824910723dac95e8a7d065627c241cc4d106ae0c5c0ae815f06662304a1386dd055a0bb48f583f70b0e4af441c8a7c849314140bf80e106ae267c12480c9033232b42748625049e238c89385a907d91ec62c5850502fe054426887b11f624af452b492b945a110c5174903a57a29c2460c5810aea0fd23d8c99f0be206641d190d30ee7004c52c458b8a0a119c0a88d471f61081e0708773040e1414361833f0d9605442c584410526118ca1e867314de41cc3d88841120627c22c5c0e10ee6081c19f81510b1650f4339902314dd162e07086cb0ee60cfc14986c3040e0544268938513d234bc7d889030f2a21040b486ff0b1619cc4608a48920721443de9273263a28e23b9c50501c20cfc0bf8143237614040a8849f0ee60d9449a90a908ce351c0d6811f1e2a0a0c13e8f611dd63b147db8f3d03e63b623b9c50508ce1b0c0a88d4701d23edc25acd4314e10546070850502a212d429ac4e308de1dcc0bf44b58a0a05fc29a828f02a214d425a87f781c211bc0918143127e18048e387df0fee237c15483332629237e2c083570dba509c29982ad05da126431d81ad23920f6412b86608fef1604282846317aa) (ReplayFast.packedGroup 6 0x59a278c069210503f60348aa309e225b4604406980d203f460442738a5a2c0a0e7c1cf04e510c627692b1173901a603480fd188d0ace33882b2854702c40578b94846b4e2c11a896a84bf115463b41df9f163f0478d88171f4106fe510845118ad03465b5921716c501a630080fd0dda01a435480d10dce0d5c3ce40d19a061aa401f833f0daa341421889f480d303f437686a9007e18041ab8fd700d24e8c0ef82931b3a340c0688a2b13c606fc191825f01964c840df88010f421ea4a01891e84bf213c0ac8f2881a3134423d84ed0a0e200c3ca88010f52247464d8d05167a247c3c482a301a2097a0efcfd70d5200fc2688d031b3a13b428388031082341490b8cfa80d30aa419981411bea4c54427809f00d2077c072460181fa1bb4354803f09da180451e46a981061aa44cf80cb09a228f46808bad08aa3f62354c6c3133e050c8dd80830a061aa40cc87b9135241d461647b99a0633ec51e8bad161e34123d6c5a926f91e761b480c9250215ec11a84228f131ea43d0832311fa503c93c46ed81fa1934683467591821b92326c4d1257918069588bac823b05d408e45e588ba24622e6c321187511f619086ec848f08cc42140fd81fa2ff412380fd141d091e07e82470b9a11f46888c290c0236742f2850b10121cec4b3836907c62c346c58c008c0319342f282a50c02142a326d32110022024426873b24e6259c1498b108c032004401884d0f2a49cc9888c1e8bcb1154613447d92d22e2207ec0fd144203f47f48fea81fb179407e82471fd2264414c83590a0a0da4937847d136a1aa4064862906f24ec429784230e124e3c326911d04d22d241fa8a4a8bcb3fa407e87ad0bca1aa42ef45e589a23f747b987888bbf0e0401f451d89de2f7a0e6ca7b1406328452f40fd848e173453780fd03833ae468840fd94de13441b990230f7a1f0c33988410f7229b428e82170cea37bc01f81430bca213c36b80cb06e61ef43ca87bb204607042a38673166605a408780290c0227fc51982290bbe02ac949876301fa0732300c46f228230822f2cd2b1a46048c237914114c517367f4824706e61ef43ca8527099e157410b85cd269e2f4a2e6c3730f861ee43de87950a4e133c6f7803f028624fc30082948abb4d3c5ed4527a5662f72241cdb326522fd2123cfe90a4e179444f8a0f048e0dcc3dd87c3109a1ee445a8a290d862352123c33f09a21a7c1ac8b3306e6043c3dd87bd05d60ba442687950f3a064c15688b502d2091c06487e30d8217342ae81e8848f281c68f822914c6120c123489f8bca149c44f8bfd08aa270426893d11385270634f8359067e27024e1c4d1171927060648c3122721f8a44fc4d1119e3f7443884ed007e1b0c5ef45e58a4e179444f8a131412270426892bd142d227e2f285271442134434f8359067e227c500822906e62ccc3dd810f267a1d8a44fc9c3113e00fa5cfc88b256527d640193208bcb149c2f28fea922b3f745cb45e589a23f741b987c30f72179446ad321007d17964e18bd88a4f245446a85e51a2213b47fe8527144d179648a88d5173e27d451393330bc92e7e48a88d5173e133ca448b96973f0dcc3de879525662e7a46ac63d067e3fd446a8ff51a2229bc7fec4ed119d3fd631e8298919f11544674eb9899e227a5c6cfdd1719178619f86a50bc2474437c82ad1d71245648a8fe98702344248acfe914423fa4535833f122a26461b9899114e13fa67f48feb86e61ef43ca92b3172d3fa63d68fd706e61ef43ca92b317b13f5e19f8915922a10aa3d6c9a109a23f745ef46d586d21eb2367c6d50d9e14c43f947dd89c61f72742c1fd1d0903561b987bb0f7a3f9c0b980d502e13f3e19c81609f67176ca0a47f3887241ec1ce87f2908f1e7c4234f8d837e3d127bac0070006054a7a3c35d06a93c7632880c89dff3bfc10081f31e8d3bfe78e81fb1dfd3d8602283a49b8f4e1c9f64825904a3c52346c15d1b8e1a3279dc6df284e160449f44a188da1282687c6c9114326d43aa47eb86964052157c2af023648d21fcc4d51e76228423680a70fd60fe43d14b13936a03242bd8b12974726d45d18d0e8907176c46842e789aa0aa48d082e7021e19cc2414f5d8d3a12627a5c43908760e7c1ff801e85731e5415c81629b631b246d886bb10c639a40f44db18a561d524c0c01f0a7a2602687c9b5162617e43fd46a98da6343a23ec9b50daa1aa206cc4d908f902de1b887bd10ee13dc26c8371284250646d887bb016e03ec7f380d902e53cee498923311412d0e08c811f003d229e5a184bb253618bc453487f8da621fa6a1c46f1a8521fe1ad8b770bea21fa797c321283506262368976830f061c0c487628fcb19fc3f24f27835a007a5bdcb7b24d13c0e1958da49df30d644614eeb89ba125a76cc32b27893b1629d870c9d6f1bf4747c32522a50dbe18c82a106dd399e4c581349ca313640b44e4b87ee15dc1f74e1d81f6097a5d1c5210ff51aa636787fb0a761aa2517ca2f015e2e8a704c9b5114d380e2f4818a8eef1ddc51847f19ad21f8a0b2c1650fe136f619893d29b4f0cc49294d8b86b60aa4a098d8a9b474b644ff47ad86ae1f8c61a85f50f5936764df89b5019215ec2974d8b85520cc48e986d50a5d34fe11b8d3e868b0d4c1a682e8858b0d1416249f9a5b227e26c2cd6f1ad317e42f686349a8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141401f8a0109a2031422084630a1211f429a874d0d5a04740db837f2922055c40d874b1269019e155804d06ca047c033803f14022c0c03f850509a2031422084630a1211f404685350736442416f82d30cbe09d430440678a02050c85484671b7211bc033861080ff00fc4d08fb0809b013403f837b0351110e10c82ea86f70cfc2828be90df216d440b41a9809a01fc2d1833f0352083e0ad82eb0072083a0d4c1a9009a134403f85a314020cfc28388030f2a083c175810f02cd083e46481b68353013403f833f023e25aca2782eb235a0d940b090ff053a282421c865b0df1054640187951002213448f92b324d22c2a03fc2b5009a01fc1bd81f10d4a0cfc37382ab02a2055c042808f01160ee47fc81a922ee077a0d4c1f10d4a1a8c373836504ca0ad449f820f0ace3dac77a90af1e890546026807f06f61a94349833f055614140a881a9088616d42dc88168887109411241a986ca0b7c82d82e314bd05461bd803f0d4a19cc19f8505023e06a487f829112523dac7138f1b1d9e3a9402589111f16110c1cb804102a229321bdc33f129105ee4b48bd280ff0aac026833f09a2141434f803f140205ec35181b70ce6141c1bd84811ed63c6c10081f31f8201fc7a24481836e52421bdc80310821e54400884d123e4acc8398b0882f7047c00380050a0a013434f8a01007e134419f8507100221340bd80cb21fe01d440d803906f63dac78d820122ee3f021bdc55d0eae247a0bdc36506f6055c01d803502f612ec261896505390dee282804d0d3e280435284d10a0e200c3f687951002213408f8003007e19cc19f816106f647fc7b58e271f421eac48f876115f211b41e384808f57389c4ae820503da15e47e0437b800624741bd476190061e54400884d123e4acc580469f867e0d940a190a908fe047c23381611b724be401d84bd098a352c21b87ab08d10136026869f238a1abe36f847fa3761aba09ac74d10ce007c04292d6809b1b7c3b0869f080a0d940b6849f028642a48dd86af023e25b40af804d026a1572026c14306ca42a48dd86af023e127c202816d07820e5c09a8fc91d9e3bd47138f8b009a152c23f87ae8ec31b7c34f840506ca05b424f8143215246ec357811f12da057c45981359d9e3bd47138fc901f6013409a87612082225c7c591ad160f09f400b491d88ba0a72459c4d1116624724b6c11f02c2119c78382ea9167202439d88030f2a0f8c95989e88d3f1a7c09286de88fb134423e8508824b1d3409286ae8d3f0aaca23461188ce0bbc47e4467811a0582155c35905560aa40a08333028a4dac86f823703c62d0c17442cf863e24aa155c2cf160e2c3c23382dd0555119e34f833f0fc50aae58782ab059e1a7c2d1803f06a713b4268850910061e544b689f885572c3c58382cf0d3e0aac5f48bd485572c3c0628b07059e1a7c2d185050522119c1558b491e190aae28588090e7620044268b0f018a0b3c34f8b07238a168c19f850508ce2d249c28b891642418c155811902b6217ca3742ab8d3e471445981ab06a60aac308934d10be173c6794b89818a1a7c2d1803f00260dcc9348cf89693023c2dc83f528de160406f9050961f250c1674b07859e2c1c2688b0f257a3202588cda314b52c3e34f833f0a0a0a74a1e84631f612c1e167869f06b250fc14e4af9a5662bf22d1c33f0a02050c8dd8935023e51e417542cf8b460a44167494986ca14040a190a9237624d408f808b21fd0b3e167803f161e25244d0cc8109da134495d48b5889622d2241c03f09da134428388011006202423e884d0f2a1cec2414949961e0b3c01f850b08fa42ac29ac8090e76200c3ca8801109a120e934848312ce32b467c447d90121cec40187951002213448f92b307c5110e265932108da4562167c5a3161e110c18b82cf1902252455742cf862e0b3c0628e6d0a16202439d83750c9a4c4a221c5a3161e0b3c1b290a901be03745a191bb0d5e050c0b0881b00720bac339847d19022684221447d9e2a11f413e853493f327e451d43e395f62be41f18b06859f46ec1b290a901be03745a1814306b21414231881b02c20b3c384c65d0e110b3e1ac8365059d247648e8508859f0b3c13b835488fb142c40187951002213423e92b324e627c2587c0ff0b4511f657d8b0b15f211f458345a38b461b7a581c50500330b7400c4a5f86aa08dc433816080e7056c0398b428b4714040a191bb126a047c14e833b0b4528be0588a2e942718ac44286350a62076c8e741e588aa29ba039c1e500e520362c1880c94130a4432b93e09407138ca4c94a1086a11c42984a0189de351a08ec11d10bd27d635189c390c603224e0c3cb1f3124fe34982df127d264625e924291af0d4c1a688d692d70d4c1a6946c92bb3d140fc8e2691af4d8446b493fa0b6325249dc609237205e2494c50507823f54a5145a58b4a16c40f4491fa4d227c2174c365218614bc174455d92ba27a2293c52701a2157248ec4ef16d907760ee8ff091fb24a42584483890629f2421c23710850496237812491ab366422a8a709193149429086e4916b4ac45e2489f8c0205c240bccaf2945201e8e781e88f871f0c57247e38b6a1be23e1c61f15bd1ee682588c88f3b40f44034789877e0582376c0d314dd1b5649d8a6a8d5327f4a448a6e81ab446c06a4671823e0582300c0531c3a) (ReplayFast.packedGroup 6 0x1f740b084c5006a0234234843683ff16048a241cb946233144778ba482f713b40bd81cb03fe23540e4860683ff1344957850910121cec4d88bac839705ec26884ed0396142446a81c91479072e4008809109a1cec93489b1148d05ee268802503be422c12f8a20824b023c2dc822520960fca05ac53d28a902ae0ff8cfb024a07fc104820f0bbe05ec4cf80cb093e01a40b684d113fe21cc53a8a11064e0dcc114942116661eec05a80ab02221e8413686d714660bec0e58e66841f082436185de824b07fc67d81ff0412009409286c314ca2f4c2688d3d18e20c9c6be412583fe0824012803f09da04941078b9f17322f941938951263e2f8a107c025144629d413b9320824b07fc104931f024a25a44678be2824b4c7c26889ff14e63ed40928b4f14b507fe104820f03fe092413d86c31a0509ee37e879510060aaa0ffc20f04121b0c0ff827b0dfa1e54401828317b60aae197897685071bf43ca87bd136220a436b8cc684f7132c012891483ff07fc37e87950f7a26c41ba83270dae28d213bc3272131083e13b803f09da4c8440187950dfa083a13bc2770996082401f84ed2642200c3ca86fd256201a4012931f07062e7213bc02514ce4c8440187951aee0e04533420984ee082467d4277841205ec53282098412341c27782490f3a1bf2124c025188d083e0128a1b25622e42104c72b0996009448a81ff804a28820efc02518f9077637e8a2926522e820e4d2691fbe26c20d8c1db0bb106ae0208be6804b0ad401284f0835342646f74177907e21247f38fdb02e205467f38173030e18020a7c2dd269632ba09acaf724d22baa092d489070629da08ec0c51ced046605880af1529034624e81ed0af20fd203fcfe728c901ce0398a411c1901ce039944d1e1501ce0ff85891e41013615481451a7e2d0a024d3610b810096841802500920cfc98f806700e6037406f8b4305d6013410c829c809b012419f8025009a01ce033931f067e0d94427815505d60d1414e81ab041a253c14540678d2627d2024c02500924e741b2850504d20374033835900fe022c13b8cce80cf0094024806708fe022c03f4067804a01249ce80dd1686057c033940701164ec409a90470885019e0128049273a03745a1815f00ce4ec4402811905d5019e024815f0552050413e90de80930094039931f26b20124033804d00fe213c0aa835927625164068811d238a0774297411d827e04e41b2886710b208dc21140d186b215d444882e880ff4c7c14e4073804a01cc9dc80730676009402480dd01be0c145a1807f0e9a217c068811d024a11bc0628c9d1b71047618b93b106f204742ba917d21ee2e0a08ecdf31b061414268855d023a4e248a6839f08c5034616d88d880ff01cc19d829d004a0a14012807300fe11fc36686d302a2134406f833b060a032c18b804901a241946f9855d023a221c8a640d1862e053c6f984d102ee2abc1ba87bd0f2a21040b480d11fa105de12484d102ee3f641f141778f7a1e54420852682a30d9416b82cd0362325203fc025050a0094039837909a20cec182831700fe221c1fa8151229a37cc2ae41519be6047203fc07f00e504764f28b391a7a2bf2039c0250092019c9d8804d109e0554039811d0192218c34c866d238a0d148a093df10ce0314052411d809a213c0aa813f0092019c9d89047238a0bac43382910192462410d8505102e0fcc1fa91eb0852210a039c025009a213c0aa806700924ec41b2905f00e60d1408cc667138501ce145862d0539013606e80df168643fa024c2a902820ccc0a2884f21fe03745a1402580920ccc012815b009a01cc17591fb0df101ce15a804905520824012804d0666050486f86cb209a1b9c0a2815b03c60c34378807301220f047b58fa11e363f0476785690a8901ce01d8f6b1e363f0410081de809b0aa4104833302b6050486f81e3009a0bac01c880508fe44d2026c2a90666050486f81e30cce45ac49b402580920ccc0a080250d9600fc0b0810f124e4c82012c04905520ccc0a090df03c608240338161209a1b6c89d8123023e14940db8f6b1c4e3bd47e48f1b004a0f041d3827a8093012402682911605019e0a1867108fd0126024833f009a019c039820f00e601340248067140200fc19f83650a0a1be414e85b311ae31a4231811d05a2046455789e717aa0b3a08ec36521fe058482f86550515046626885091c360542039c04d0092019c89b833f0a0a1a8c34980730f4a201408c846321fa251c08e8fb08233134408c85b307d60b747d84119940200fc2128a4f0d6e11040a8850880e70aac0268049226e019c35186930a0a13a41b2829d02ee046408f815505c20b5442f90c303d20d5411b858100e505de35186930c5644dc19f836521fe05840bb87fd03520dfc212828a83530d9416f82d3036e430c8f04067867e0aac1b28505028642a423f811f21fe119c01c84631f622abc4f38bd5125607245374049809a019c0ac815f02ba012436f411d97aa292a024c0c506ca42a423f807f00920474237839b1b71047623f80c50a0a0a741b290a900fe012408e8463211244fc1418660823b0d94854807f093e05b41e08e271dea3b3c78d8b070e8101fe1b282771df9019e03386af023e0bac01c816102861b7a033c04d00ce11fc03f8123090501fe026806708fe01fc026806708fe)) (q (ReplayFast.packedGroup 6 0x26e2258c5e8017002c841406b9a823542034c9191a0900266148009185500f62278ce280330c9c0d4400b803200f41b4850301560094005899f02861b5c23784b10296066403589a9135a03944d7809f09ca3d1a005c01900d2002c01e8025007e13b408d835d01362abc06f8227059a22d4537896f0399037e005809b05ba110401e803f023602ac012850504d2213c0ac83790556037c14283f48137002c01e803f02361344012835d09da0064034809b044e0b34284835310061e5442093112552234c80b8bcc813700f401f81390016134427680c5004a1414134884f02821424404873b110e026a09fc37313f104e600c829882370064005803d0a0602ac272811b05ba26d458980c911561c142fc8629082e093c9ef8155109d046e14c8b130192193c7d840df97aa06fc529896f14dd037687190bb093102d66588cec813751bc1074019807a002c282931f0031002e055803d004a141400586c3016a267a005c03d007e02ac012809b00160374220845101be046c98f806902720e4c0e185fb149e438c2ba8a02827334dc4b78d3481bb0094005835d007a0da405580dd01be046c09c884f044e06648728283110e1b3a09cc025015600f4005835d01ba037c08d803f09da138c1b485030a0a050409c830b275651649d88283279a0d541348417047a05642ba8005037637b411284d1213a2cf208dc42b0d42169c1ce85fb0aca22fc24c83412405037e14c80dd804a002c01e80ab0a0a4c7c1bc835d06d2140c115884f01ba037c29e826d023643848719057019241549d88287059e11cc181820921c9046e43080c8801702ac01e8249053200f428180ab0016213c06f80dd0a7a09b435386951385002e01e83790156002c27185030a0a050409f813928b24ec408d84c5082e15d40ba839307e609a406e881a82eb00f428180ab09c6002c0a093b128b204fc09c811b098a105c2c183690aea0924012850508d205d40ac815502ae216414e839f044a454413092e4813700f41b480ab004a097c1ae81df08820b44169809b109e089c0cc82cd05a9026e01280ab007a0da4281814102b20aaca2c8f1d01350b5614190e50d9d0b4e01280ab007a097c0ef931f05a311046578393149e0324331888f05ed026e2718141027e04e408d8f4b23ce026a167cd4b20a90b361b486c50dc60322155c8bf08550a0ea2c89ad1bf109b62718497093211cc1cf89348457138c09f81390616046c8618355098a08dc29e8867073e1264331860f045610d401a8c3284bf00f40558505001609240ef8441195e0e4c1bc8a4f07de09a4046808f21ca4e5c3028438849317fc589420f947a28844d88a3083bf00fc26884ed0a1220240a7c73b02430dcc51e411b89c6131c1ff87dc816b02d4050846f0a02050c2588db900d6039408d945107fe026482b822a807b193401e411b816a11bc28081430962138c6dc806b01ca0e4c22e93c0816b11bc280814309620d948548db900d6037405a40a188de14040a184b10b0241d41fe843f28a252646dc842f214e0d24468403d807a053c01f80ab190229c4012820f03be0924280814308de12c42729127023645941578db900d602844c0411b8a02050c23784b109ca3cec24b84930242046c8738939126a47243dc815d044a0a52107c51d041d077e01e8c8114e2077c124c0af1abe12dc6cf41df829e00fc0a180ab0a0226f443c8121023624d414c403d8156053c0ef84e3004a00fc280814308de12c41249165055e36e4035839328aa51443ee803d10da438c1ff8dc4849302ac0a7803f0a02050c23784b103be138c5388f3b28a252648938db91912484456d41df807e138c280814308de12c438783fd224d053e0a781df049227f42258bc48493077c0a78249089625a4676424989a2053c52c92d90f2a200c6f741df83be053c276820f09a2422a107c4d1140e317c5e841df89da4abc268814f0a12200c3ca89f925b24f44531414f829e02ac01281df041e09242208451172e097c5ee94870bfe070c5d48bc329022f0212fc9191779092626884ed0a12202439d8801109a083c012824904be09b4141948117590a0e9e88bb484db0dcc5dc425fa4e62e82124c4d109da077c284880310821e54400820f0156138c202814f0c7a521c0b480a904924bc437f8d510a8e11ac3d185c90bd61e6440e424997ee4f445db420f973e077e0a78a71041e09240ef8a6d290228f2124c1df0492308c51e42498156521c53741df815600940df81c30bfe077a107ca7109a24f4451e41df8882289c48c81be83972eac2f18bb6829f053c16e84ed03961344957850910061e540ef820f2622097c5e5420f924a2eaa0efd3111abd072e0a782dd09da134428488030f2a27e40b493d102f7347c531414f804a053c0bd81cb03be10c4680896929022fc20efc4ed11de097c5d641cb82f613b446a81df255e2fd45f989a5177105ee26892bd11aa291c53e948503bd053e276817b039602ac0a082af0a0a0ce4104814f0492083c1368d0109a225a47b993d084db1344477887104be2e1a107c9350982083c68084d112d23dcc84e420f89a2138c22a88ef0a12200c3ca8d5104be2edc34e820f02cd097e22a872e849323549578bde829f02ac2768a6b147a134459986a9213a043c34e814e841f043c8a0420989c600140018121073e) (ReplayFast.packedGroup 6 0x21e2035c4db0f7601ac3de460789c2353a300c4f5113d17f6020917e8bf7341c9348cfc8bbf12a45bf84c68a3b178c28e45a388b60e022c4c0cb02520c541a588e111e9013602692528acf33643e2455d80ee0b4a102ce431c7a08146e640df8eda1dac3cf87a701bd0b7622689aa85070b741414545968a2c54a3f8b3e8a7b0ffca2f41a981ce06a229ac52705d2091419382f68a4f036c169451f808a0ea228ed27f12be4ce441f80291fce061c0b88c6502e5142e26d87e48a130ab419f93bc87d30fa401d83a68a0f11bc27084f916ee350c26385cf11c5002600489068a0b00245c54503801226da280c00914b91166004845889e3002461f44ef801232da276c009195513a60048c9e89cb002466d44d3801234ea268c0091ac1133e0048d08899b002461744cb801236aa260c0091a3112de0048cf08947002467344978012345a249c0091735120e0048c6689030024625447f8012324223ec009174d11ae0048bec88af00245e4445580122ec2228c00917c1113e0048bea8897002458f444380122cc221fc009168110d60048b6e886300245ac442f8012115a211c009181910260048d7087c7002461b439f80122fba1cdc00918b50e6610081fb1e010e0e7a48f1f03e63db204cc099285d0e06270851286f716e42d685b3039e0a6a1bcc0af01622bfa1b4c4e111b9073e4a7929c827300245b340d789b604e204bc4db06e25084a1d92470f761ef433d86850bba178c3d081870f2a400c088811305761d8c04b80bb0e8e1c84391880b01ae18740e7436580122f5a1a9c0091b190cbea3f830d801235e2185c0091aad0bee0048c2485ef002463a42e98012363a09cc11508da498441f88490f463f6c09c893085bf17fc83589870efa2f9a16ec2dd155a19f455842dd8cfe26e2055c3730f7a21040558d9a85b700245d8897518950b5e0048d3085ab0b545ba867f16390b5633e868316490b4e0048a68856b4da40f442838c622bca13dc6830cfe35fa12fc0091b2109160048cfe80ef002403b423d80122b7211ac3410fc5083e2d9828705b1036e00480da83cb0c7463f41c18012330a040c3c1010104e626986870812102c4bc8b5281074bbc9e3406789ea39ca012c61f1b2d00666cc8a7108a634e2005cd93001319340058fe91a0e0064004802506ce502c04d808304620d5c8418503276e04e419f806727f6217c49a815512420cf443193e0827303249d8851e81370d5c1998d3f041e0aa48d081451e4d01a63748c78807b289c9888c6c80130b6c0048c46803313c4004d0830032002c01e842b0d8a4c7c14980690382002c00c8e091a2213b4373809b09a2079445f8317047a50841b8850901da1eec66487cb0011026e50a8a371b1227ba034c0190856002c98f86c527460a4c70485a71a2213b42688d0500d204e404d8cfb117e1a8418b815f046a200c28484410c42246455742358f2a21040b386ff021e0aec24c8283073a37cc59d413980160064362931f27460a4c5058a2b1f1a278a01ed083027200f20f2c245264104e626882b50032002c11a8d1109da07946cb8139056a097a0f2c4d10016344427681e500d20b4c532813985ae04e465741e589a20ad400c800b046a344427681e5213900f6005908300320ad411a82d509a2340416e800b1a2213b428282df09c600f4827827b0a110b7e0058d1109da1a2c67642dd801634440348cfa85ab0ad400c800b1a0a08d61b486c506b6229c35d8234859f27641678aa4855f21ec15742d3899e115416b427b9006176c3ca8d5102d213144b842778a7228f200cc00b210609dc16a827b049200646ca82dd09a20b4c68884ed07050b7600c8d0284f7006413d82db85ba177a169c01914d909ee16e803f09da1344521809b19e909de00c827704f6002c16a84e70032344480e89a70ce60b4c4628dac85a700646888ffd11162f3a13dc2dd007e00642688def10061e545e786fd2622358a13bcd0d00161bf44458d10803309dc00c800a84ef420c16a827705d2002a13bc2d504ee139413d89a7001509ee51e85fd0a16200c3ca931119d909de169932104ee0b5416f82d309a20ad46f788030f2a0b6c005845506b609ec9378aae84f709ec68542df85aa002c84182df05d30d6c61842df856a142c401879505b609ec9888cee85bb020c00542db9aee28fa16bc97f0a110b5616b82d50383070400542d785aa002c041803f12de340a16ac00b1b36341400cc4d10106006401f42d39a22002a11ac50304690b4661582cf81a62b8a166d36702621dd4251879516210b160588baa8567066487288b885574b140b042a185420aaa157c6ed14290aae11484cc832b27fc0ca89ea85070ad40c991b326be0a0a143c52108ba1eb2142cf3f1e620f4c6fe4283a4ee059a136c399273509a619f88b084c314c45f3425f9af651fc63b424f98c63adc6a94247989a341a122c803101225fc3ca873b0dfa26c4669423d901225fc39d89b106e20c9459a422b983618bc47142278552510a10bcc4d1811083e199804c8413138c7a5414b8986052a0efd4871065073626e881281fb03f45ff41bf82160aca0d4c0bd048d05d60f88a56829712fc35a414389a6085a09cc44112320b7208dc7c3154503962ac86b081bf0b1412240ab98f249846be406990fa4c8201ec44100d200f204fc13b055d))) (q (q (ReplayFast.packedGroup 6 0xf8c34d83390df10f8e2be86fb0c7a0e240048d850cae0e6c365839f9b8e293a1cdc6fb0c7a0e2400489bf0df218d419b862705290e263288388867b0cf456743898cae13842898c39133648ec8c6870d0d1e0aec1a5834907120a541a0808f12aa4134256831515310e26270870d06920d2c8c682bb0d1e195432b8d6f0a2613f42758c39133648ec25582df075a186401f829506822a641cd812902ae092c1748ad126ca0e243bd876710aa058c38c8c608737186418a910304960584174810f02c61d9c5688389909a3f9c9ba871910710cf65438aa7157e06345494205840a0cf21aacbf9171e062c61d433d9dd23b741e28ee085d31bb45dd42bb8d361ed20b7c32102de3fda153c2a715a242e45258d2726221d9c6098fe7278e1b0c0e242b38326349c69b80111a65064e15386c5194e42e40be82b318ae064c117cd37045e34ca0c9c2651a6e064c14d42b38d8607143f38ad0854f12ac61c86c5194e05f415982a717f62a8460289b10fce1ef401f87950a0e1bf460a42a7a16e0a9a159cce30956315c0be86c5194e0c641b687bd0f2a1bf415989cf149a1f9c307803e85671b14653831906da1ef43ca86fd02fa0ae415987e70d8600fa159cad324a22a4a153cdb108c908be88d8bbc825f08fc568803f0003136c27a8aed00220dcca1a93e31f961eec3de85dd1fce061c3ca81710ea204bc09680950052000444e872d0e52019c11783fb0f2e1e6c33282bb054d094634d918c84930e9439983a283df28ac51f8a451196286a0f2cff90abe143424383fd0749077619f858a8327136c1b98fcb0f7a19cc3ca9345067903f637e902916a5037e0558c4e816731dc06f8dc90d0e36b2004c19306a60b4c12f800901b602cc07e81dd096e120c75b8c6f09a1077616981930012036c07e81dd09e2120498890132639077616981930012036c07e81dd09d23a3c34241dda6221e543de931d048903f6282843126e610fa059c2950e3a036c28282cb01fa02cc25b93bb081103f622a937308ad00261a982d304be064c0bf85ff01b6141412281ef01fa0a9493786c920d60d241a686730d1e0a543158e6903d2166c330844108ba002422584351202110a004c36d0f821d4c004807b01ee032c2c1828a81fb139c0ee931f134e03f20eec0db03de0914463850506ca0db43dd87bd109a1e540f281dc83df17fca438b1301421b7a0c9c25f05a60d4c1aa817f0522064a0f2c6ad0e29064e0c9829301fb14d406d81e504920324835825125721864333867306da1b843de899f0f2a032c07e898508fa124c480845083cb14d412280db06ea1ef40f2847f07c60ae41cf41e586ea1eec06d81c105f607941744193868216d414882b308ba41ac33982a524de0d244a183890006022c0c981ef0449064e001819921520ee40c990e727120e6a1c4c3410b6a0a44159906b0d1e0a94937834d0d92250c2ff92a30cae473c0f483890893160c1124389a4de17fc4a1829107120acc364845d074e11041a48075010a055c22480a701f21d4c3e08245038226c417b4449a06e112429e42b3a4de0d2468786c9054a17fc273942d221642a415989ba86ab0b4c1a9835504bd0e261a085b527e50d56122835501b60d042da93f3071213bc8a9849687130e24207c0db05ed0d561aa840f0489128e9b9830a881f0c2c1c4c1c126e226c21aac53501b6120c9b9848085b7117404793088147028c1aa42cb8162140422b41dd83ba132a15cc0af05710ade34082e884e7036c34a424ba29a18b43278e14818f0b540638b84840b103c1e783c91db506ce292863882d709cc89d40df8cfe1a0c6d740c78df60b545b98687164502ce06380b301be1202059c0c70166037e26c8d3c816708fc06380b305b6136406f8115099e06cc11f8405018a0b6c0598e4e81bf037c0b540c78166101411f83170a6a036c28280c50dfe3ed416d84d9018e0814382816b1c721db43b5879f0f4e0adc12582cb098219cc6c284cf287a424425183891c991c1629a80b30582045472984cf0d3a1304423824a840b10fc8d69203241e46a49008499040a045426746ff81b64b643ca87bd06e61202280c0af017214020bdc23f015e05ea376c23f015e4baa371c4610b660fb441b94288d9f111c0588e6c8d771acc4cb46b58ade453a162c0af05891ace43a804529151abe715863f1c59133676084cd1d8d13b67388e65078a39aa266c3c51d7d0e6e1cd84a3202213b207ec0fd0dfa1332354c4d51a51125e35484d509a1094624084e9099e094424b41e583ca4a5c24986ad89663f72354d31102ce120c08a84d08d4750bc6a4469f8c0a245a277c4b709060c6427746958902133ca3f84c08d2700ec889468ba1220e8c01d816089a73d447ad83cf1ec500260048eb709a51a1698884ee8cf74c3c324858f0e4d147e198895a8a3b147c28e40b78eba02da28ec4f70a3919c626e8bb31b3d19b62de8e4b0b8507d63368de11d1a07d4743466d8cda37740fb8dda8cdb080c742464f8792388a326cea704063a22318cf15272624bc6fd462d87aa2702314c37b0d65188679681f70705187e1a494108a3f13dc68942eda3d60bb42ad851e881f3ba477283c31dbd091e7a98f5f081e397a10bc217048e304230ec33325cd18461ad85f5170116261b187bc83b307641af94650b124bca307cda102aa) (ReplayFast.packedGroup 6 0x1e543a9873702c603e407a8d33127a044c088804b019a19ea161c22f05761104151836705ae42dc27d820514d6295477c8db10e3e287469a86190af618bc91687bd0f821e5439b86fd0c8e23dc526422f8df60b5c15190b7025e08fc11742bb85ae0a8c85b812f047e08bc16b8c39054506ae2c48370825f2ef40e682d705460d9c16390b703560aec01f82c306e61eec7f39367194e1b1469a82cd025e34da166cd4d0d023172161d40b274a4d9c04d8ca685770b5c1b987bd05860d8c15d42c385ae1b0c69a87bd10820aec90b8d2c85770d9c1638d368547077c69c4285906e18aa128c331121d081652581f3901e349a0efc963039b0b5c0be8ad0836b05f44e741ab82fa0b5a0ccc5e724c905461b887bb09ee50643de8795278a136c3408150831b0e841d381ab2655050625e949a80ff01fc37a807f068206640e686fb0c7a0504004923b09561b9c0af815d018a077c30781b503e60f8c9c49061040a063408a820d8546287a0c6c3fb1152296c51f89eb031a27fa102cdd51ce239942cc828483e71bec31e8141001207340cc923b018a0ba473b41df8df618f40a08009033248ec062807f02b20d040e6817d095600fc0ef8ca705d20cf40988e4883bf1bec31e8141001201fc0cc815f039a07cc0ef865d1add07ce27081b503024e2428783b70a5a14ac16141b5874244fc1284199839a1bec31e81410012521c22f82df265501fe03f859b0b4e1bec31e8141001213840cc865f0a26130c32d918d0e1a1a3c1a68d1480ff1bec31e8141001207340be923b095606649f988370df21a6c0f9845f018a0e844508205025205548a1815727120ba415d803f1376051c2f6823b01c628b40da820d071207c41b0876715a201fc63042bb893e10947ba92a30811081637d863d0282002437c869b114207349f981f308be0e84287923b018a110441b817d0956081401f921d084a0aec0b080750df618f4004923b0636133419b84ed06aa0b348378a2e859b0b3408a8a1886ab0fec4548a330fce28fa19bc11909d90c6e65382e907121d9c3b68fe70ea64d9c07c89ce8577056c9629389081108160e686fb0c7a050400484e1095606644dd86c70bda1c341a685d9098a12c48b38dba8233046469789d083e71bec31e814100121be434d883727e607340be923b095606644cd82bb0cc230e401f8425243a0e842ed831b03e6099414a8337040a0d5410c938886ab134c062803f0862056c78d84cd057a0d5409889c90d9e2aa219bc26501ce0314174819515a2034c71a431b9eea055c951843083e71bec31e814100121be434d923b095607cc0da92c528d107ce0cc86610bb6073437d863d0282002437c869b27e60aec1d0899b243a20dc61c8425007e19cc0be923b095610c40ad81f305223c6c18d8ca7154230143f38bfa863713342698205057a0d540988a9e83e7031418d84cd09a6209415e81f307361b3c58c41f38be208040f98f3707863cca18dcca7066e045c18d831f188510c61258409844a37b419b41cd8df618f40a0800909c248ec0cc84610b662de44cd82bb0cc217e42f681cd27e61be43fb882d0dc50736062899b02fa12ac0af834107ee49ec20483a90d3a0732204c3f5209a0f040998ccc87f702c40578bc686c303141748e3f1c8e390c71d8e3106c239121f1cec71bce0f4c75f42c38772003400782c286c315242a642bb833217fc15d8660866f329c59c8b170fce2a1a0cac9fb1492062c50641419ad206640a08c35134e12fc9b48634828306640a086c924de0d348e78634828305040ca869b0c6906560cc83610cc2463419c943d08c505060cc83610cc205043848707069a40120a0c199032a138425e823b0a560d843308d6f0fe205020cac199047614ac1b086611ade1fc4386834d0bb213140ca814188c60cdc0bf815b028245cc40d433788c60cdc1f1817f02823f3a1f1cdb70d96414219bc3f327da05fc19c81410d2506560cc870d0a460d843308d6f0fe211841d0819505220cdc3658cdd007e05f4127938905d22b4427a83890ece3f9c0b98a4b01a6304a1c4c1691ca21aa2127c349069608440ab8314832b148c1d081b506721b2c66e803f018a093c1c4867305d24e2494584cd032a0e6e4f588c513bd065650f8115147e3adc19281951e09093e062838901622d541278cec871339ac7388e5d1cca393c1e2820116950d8635f81990b4e166c2da81e9052a08e42ec84bf0de21c1a15dc59b0b4e0664835926f0d1e0d3440341998caa1bec31e8389001235a41cd86fb0c7a0e240048d850fe2195c1f186cb06721be434d82bb243a18d416b85d50ba6092c1fd840906b6269c25d817f06c2323c0cc94388813195c1c486fb0c7a00243f88d8507360f8c19c86f90d361b2c90e82bb05ae18d42e9829507f7092c16982930432022c4128ff925ca134c06282bd0d9e120a1f1c3890cae0e6c37d863d001236141f183370df21b2c90e82d70496022c7fc815b09990f8e32b839b0df618f41c480091b0a1fc436583390df2487416b824b251624b4266439b8df618f41c480091b0a195c1f183ed07360e5419c87f687370e2432b83e30df618f40048d8507da0fd45a8839b054a0aec047829487c71bec31e83890012195c2be83e3054a17fc364906b09ce1a3c0f485d308764fac365918887c70e2437d863d0012)) (q (ReplayFast.packedGroup 6 0x15442a9918d0aaa16bc2c8948323b221d436b85950b2f0bd477a4595998e32fc6648143193516462d884570aaa16367138f8b078e3e8222bc5af10d510f6868906708790ffe22b8f7c848f449c90e4195832a16ac2d8824706a7356421a8a6a848f16ac0ca85550b621484535824706a6459c70782ef01de3a521a9c2470aaa16c41ff82231c1d091e2d883c307a216bc2a88555088216ac0ca8d95080a155c2a985210a7e0d4c12382231be10d4e1e8835322ce0edc83091d910ea35ec110858d18ee1a0c712458d87124f5c6de8d97198a19f47058e0105ea37aa123c03303e208841118e05048e0afc8ea8c770f0a0e243e78d970cfa0e421ffc3cb1eed06562d882cd086229642d88431032a11042aa85510872246c51e41958b6210c416985b1059a10c422085af0aa2154c0ca918d14c106562aa85510aa614844c3819d230610e41ff8a6f14da40741c493eb032a28848328a650d06112a2b2cf610912148417d800d20c913be6ae8bc5223633b2136c5210b5a09b2241c605073a120c35388bb0ac9124e2ed904287ab34044b18d98848f091c7ca8e1f078e3dfa03ec3d31f0e3a547328f3100aa431c03e4365893a417c5ad42c79c563e8c1e38f8e8147028c2634247848e3de41e58e10848f0f4427741df848e0b1c0ef42fb8a460e7420142c39f820f547d842b9857212f426e825f84be05fa15cd08904df3e2c7d883d11c4d097e6dc9164809312f40a484bb0a4e1b2c26f833309ba1a2c25886d90586144412f81811146052419982a920c2254c48983490436012212fc52702921162005c2b90016097c29382f709261b2c642826e85730b4c36285350572128c12242b985a601dc12282d30a4e1b1429a871d0b1a0bec1b282b905ed163629386c512fa124e12f82b7856e0bda235c24f0ddd1186087851e88bb389c7d083cd1f81115e71083c71f2d0ae61b682b90f79113e21286b6856f0adc12242cb8c7a0024122825f1b4a2e8c005413988c20b2c22e8139048a149c169844f0f7a1e54988830a889f496417b42cb88c218f422e82930a4e113c37d800900fe14d416982cb018a0cd4731444f889e115c3398be888af1184122844f08c231542c6444f8526118422e8245089e097c9b6830a889f115c2278493131a11aa2c6c07f04bd0ad632282b48b17121c87845898df23fcc16788748a9b3a6474b83c91d3d14f674a8e97078a3a7a280ce711cca0f1473544f1a9164efc775441d813a1072277ce170786387a256c4ad0ff501361ab804c89db14a430b904706ae089a139c07f04e5107620e840289cf060c2b780550b8e1e2c3c8867720b9134e27c907482c703c407793cf02c513460a08b5a899b42d421744cb88c2266a260c0ed01e2376a25bca63140e285c7018a7e895b189447844ab893a37ca098c131282e4c7224dd0d71765125e1278fa8892b15ec28644838c0a1584383447f8ce6522c063447d81622b02231c8f12761116625e921116b5114e6cf90b7185511464f18ed113e1112e7cf8faf07863e22223c4dd1075111686e91730685079627c81e524510f061e0859488870f042cb443f878211621c7c3c1071d0e361e0838c875f0f041d7442f878210ba025c59100950f4e1e9804a80f701ec025407980f2012a21ac447009510c6229804a87a30f4402543cf879e012a1e6c3cd00950f2e1e5804a87930f2402543c7878e012a1e2c3c500950f0e1e1804a87ab0f54025424f8b1a012a0bdcd1f02f5087e10f824e804b00946cf44118d864872026c333009910261a0888c856715dc159405580aa1ad21fac2c30e150fa6254894c87c715541f4439b8c0e149a1c4c2c327b10d9e255852682ef136c0bb4125868204921b0c4db1aa10d560f8893a867b43f4a418180859f15547b041e589ba13e4237948b0b021254832800303c90abe15782ce866f4f541b9418f8e1a063c383433186720d040f6431b99c2131a174ca8b01a62c320c8c43b07fa237a038c58500e206420bdc17b17a1081670382051bbe38ca16fc0e114d90b5e336818183020fdc02542cd888a012a163c4111e9d0b0e2708526857741b48f1841920e90ace1ef92fc854f0a9c6d98687192d0a9e33e867f19050a8e2db93f484972584298422f93e227ac4f78b7b13d9081607780ed1ba507ce1fa824b0095077e1238e59081a396a0e6d389009506d627184db0f2a21046a8816925e213147d94195a5f6126a0c9c4f908de220c95a88ac81ab180c22f948c8097338c0ef8d3905ae05f40da8d3500960dcc3de8ad101aa00fc0c98195028634b20cac04b1a6d064e16b83631a6d03560258195032613d4033886901aa29520dac04b032a064c31e82b305ad012e0c9804b0c7a292c4078299054a349a0cac04b1825064e15182d7032642e4699419383e6065452a81931a6a0b5c0a18373149a1ef41b1803f025e06d20cac04b03e60b5c5358a49032634d4270923b13f6065499a85db064e1c341ac8a1c83270a8c0c982d7009605f415341938326012c16b82a30d8a329c60b8a511ab24c443ca87bd1362317425582b283270b5c151804b039a064c60b41cda1720b5a097c3730f76061c26d86810f7a1e547f3860115d9012e1178d3705ae0a8c1b38ef918ae0a8c1b382d709f61c7c30c82051b6234d409782c3015e0aec85b8441039a0c9c1b687bd0f82) (q (ReplayFast.packedGroup 6 0x8b43a8421f88ee2d6a10bcb23170a51fc5b940438086119a10ac29b0dae01242ae817d02920cd484a810f01d2039c7528fc7055e50d410b41ab86b648fc38686671045052e166835280f308541cc8382809306ac237825f009201e40a4949f10ea1b64832800d02961064269414b90ea522c35984f9029506ae36b804900f21b44365811902fa13e40d5815f061a1b64114932b05963f247b58fc10dd2087c06f422988ca08a47e4826381be0a0c627826312c60a9a131cc7b04831a0c6bf41ab829206ac131824108ba1634349933684c706ac024833504c6090422e42638f0e16342aa917c84831b6483241ab809201e40a48003035605746db86d90482078422e878320c2244a120d3370b1a418497e89128357012403c86cb029218740b08335169a000c0d581e0845314ec8c6421f8d3e46320f0ce271f160f4c7e041ab8f06242499b918d08ba41846f980c71f9101260a4811909f2220c26885130db2484426f804920ca0ae40018db7049206020cfcf6307923d5a0c9c9df28fe27aa04bc9ef012e277a0a5d091074a0bec244413188a2271203cc0790233002c0bf40798d96052427c80790232137444192290da21b644c9906120ca0034001813102c2048c3f5814b0d6233542919395044a064c893845f0805064e36b902b031e437c14d418f91ea0a6a0a5c70d058e1a7c232413188de1374199868d02ba064c223411980f21b2c08c8333066a479495c86f7026214340e641318c2e4ae48f29065001a138427c82b106b6449c201932b0539046603c84f90d9605240b09087023207340c090610a221b4436c9065001a36dc17082e327a607841a891270296239c82385230806107499582630531046608c8131033e1342098c5530e6215dc6db85bb0da20cb4451411989f204643988db72086228a08cc55309621b4445184bd031d01e627c86cb029211642899211293e1b4403c8119116e067c0c7411980f2052427c815f242212c426286d90da2527c22c86cb02321a7c386818f06960d242af831528c640da08cc0790292057c908949f09f21164289817d08ca1a2c91d80c50a0204640d5824113f901e60a484f902be484425884c50da2527c22c851302b61b2c82388a30b16185c2ac82a9063636fc03c845f06920d5c4a9821f265a04c406280a10a020de47e8832b058904c652c89fd0bd204c4114421f843e2562196c359058d0c6e90886d100921b6427c85130d96119418d869f20850c6e0a484f909621314368833302b6527c15490470b1637042ac83491a96518c4a9430d8666056c75882eb06921d0c4a942f78fce299a177c68924590b2e81780250b850a7e03d817d0231090612080b9045109060d5822900f605ec4b18a3a845306ac52c81ab01b228f20d5c16f088201d44998ced0e720dca0b7c0b1015e2f12098ca6101722812070c9df13e227b433589ee80f701ec85b915481a71654070407b82de00fc27a9155027204c422f84410356306406988bd263602bc03d8bc505262d520d5d155026205bc01f84fb04524c443b38fe726ce06ac6004229888208a20b7c13102da455422f84410d861b5c0b7853919da13647ec8bad24762e4c682416f82de08a4600829f185108a6069824082df32cc60c8d5b01a60c840b7836d04521ef45e288412476357490b83631aa50b1e2708ec48263455427d81310357195c4784131a2aa117c52c8131141e28f451889fd26da0dbc0c58a6f09262882098d155247629bc51e8a31035600fc27a8131052627a20d5c6c314da255c19081ab14c909ce05c89fc81433dbc7aa83c51eb1002e122800b01420b1c29a84a305a5028616982c70a6a1bec03b827301420b2c01f42c78aba01fc005824484e71574110c52705ee18f4110832f00110886122852704420bdc29a836d0f7a1e5437e830c8443149c03f82730442002c24042738016133a110c6fd0f2a1ef41b9827305a508563108f08820b122c08240a381460c6a0e9c4df22b906562b980c98f62170a03ccf851f760f147cd4055886210d46ac404f85d625048e94025832a00942aa85ab0b621574027821520c20ffa027c025044206542d585b10b5e07c42ab8f150aaa154c290853f1f023cf4a4b803303421dfc31b804f00aa3ffc13291f91f2e459c1374055a53a03247db80e700aa3a72027c6370a4220ac7db80551d3a0bbc0e98f96804b115c2d885550b1a154c11085b10aaa4764012855703e23e2c7138f6b1f923c6c77a802723aa1e0496d40258aaa16c4012804f1e8a41842c6404f865a009629085b109ce0bbc2d785ab0b2220ac23485510aa646340c28465080a08842ab85550a7e07c4027807910d60b1c7068e2d1c2637dc70c85c7006647543bf87850c6e15b43e7802523f101e61118e2e809f01d403c82c7009e3e441e38fa6809f14fc0278f551e1e3dec8ea877f0c6e074e2ea873c809f013c0c283c71f4a3d64789856f0b8e47543bf87850c6e202c3e781d3004b0e4433c802489cf16bc2d885ab0b2220ac2a885530442155c2aa853f03e221ac2738ea50aae15542a9859900f23f242ab8f6b1e3641e42eac2f10b8916667068e2d1c5e384c6fb805500662662273cea50b3238b47178e2b1c2637dc01984e68b3301e47e48f1b1f8e139c7e245918b2208847b5459585a214e49e28ae715b116462d585b108d2) (ReplayFast.packedGroup 6 0x11dc32d82a7065e13240fb86cb108a1be433980e514b203e4381884910963f6c39d813e81f3291451b8a0503164cd450a831f052227ba072c0e502b64c3401e865b03ee1be40f7822b08ee0b3435e878d06fe46ec2ac8673054e0cbc42280c50992176c1068d5d016233a407c420da7323f2c16240f980ea02c407c80f3086a032c654881a83ef0b3415384c901ca0cbc986815b03de08ac23b803d0bb6092c17581f7041a31ec9f18334841b28945118a270286286a0fbc0e502b64c3401e847703de08ac12582eb03ee347418141f788ee03940ad930d007a07bc115815704960bac2688581059a0a9c26484bf065e196c03a817d03ee023c12086d10dae0534322881b018a0d7414a88ff19b2032c18e835905061a0c33f820d045a36d21acc07906f213a218ecfd119d5090617588eb0482037c03c8b688483090433f8f6900f20c9c59e4241863209047b441f783ee037c34190db0cfe10d46b243198632337c1938ca286330c7418c8d20866b3114627876886073da4176c7c91e49092e2ac9046845711bc26941f79f5e3efc1e78f8883df0394166803b0ab60c2c15340e181c22712072c65b01ca00f416683d3054e0cbc27891eb02c205240a081f3031e0d946f682cd054e132423b85db167a4f8c5b5418f844a0a4482540e58cb6060201ec03d0cb6057c0c78215007a0b340c0824b02be063c10a81810ab607cc0fb803d08ee05740be82cd01ca0cec199849d03de4b8430a91ad11ca173c2e8858b06b22ad41d4813305160a520f7c64506ae1b34156942706b20bb2072c15f031e07dc10a803d02ba0c5c0be8303066a0a4c0c0855b08ee4b840728359075204cc1e3822b03de034c75243c788ee4b8436e41ef94b227f499a81ee8607057c0c782150302156c0fb803d08ee0d0c368864503d20d742e8830283ef057c0c7803d08ee05740be82cd065e25541e38339067e0d042d9884524f6127425540ef8c6207d407680ef1bae373c0fb8dd089570b3415384c90d860c5c13d8df306f250842a2418f807a057c0c783d303020b34197913e831f196c01ec2cd007a03f612282a6812f0cec5b8403d82ba0c5c0be85db059a063c1c083c706720cfc1a08613047e025c01e83fb19ee311407e8cee87f71edc682403d86ea1ef43ca9373248e00f46498d64812f296453581ef012e004453b8eb7144d025e04b89c485ff0044537427b862e1bd409884ab03e5063e1668381031d099e78a84c11ca508361fd8fd10d06083210ac5750765063e0af817d09f206040f9855b0c1a173c10a833b066612740c782c7224d063e30983570ab6458488383a905da04cc0c7421582be13e40c0855b0c1a17448b0861302ba05f49038359075204cc10a825b051a0bfc1a1421582fa057c27c81810ab605749038359075204cc55d83170bb608545b880d309fa02cc62782830a0613ec13d826718c5140e259902089fb38dc74d80f11bc513ee62793e31b3513e61f8911689e3011483844ed9f7a3eb41e48f9c89d339d473044e79eae3d6c1e18f50843f087c7be8f7707923e0a10fc21f1f260f147d4421f87860f3c7cc4009843e00220d5c1ab00110a7e14f800883a7074c004436586ca0022272d0430011138ea4f800889a3134400444e189da002206ac0d50011132e26580088937126c00444df96b60022223c447001113762c4800889a7461400444cf89a6002225ec4f1001111fe23f800888a7114c004407180e200220f2c1e50011006e00d8008894741140044493a3060022245ceeb0011122691f80088903224c0044141828200220c6c18d00110926124800888ef266c00444698d76002222fc60f0011116e283800888b318a400444578b46002222ac67100110dee1bd800887030e0400441cf839e00221b4c369001111464c1800886c70d8c004442b97660022211d18d0011107646d8008881f4a740044403a16e00221f9d0b900110f4e4418008878f243400443999d6a00221c8c88900110e0e461800886df30e40044359a91600221a9d48d00110d463c18008865f4cac004432da482002218dd23b00110c3629480088617435c00442fba1da0022171d0ef00110b4e8248008859b13e400442c789ba002215cc4fb00110ade27e800882fb05f400442b188be0022154c45b00110a9e28980088543144400442798a1e0022130c4e10011091626f8008847b2a748048af684430024995845f04c107362da8464829701948c4405580aa052c52c41c187e607320bfc8fb23de1be208cc0332399036e40a871a8153170c01285ba80ef46644dd400980120b4a005d1b311f60602004c0db015201dc31e817f00160adc00440a9848a103c150811900ee18f400480db0a0a0db43de88410f2a1eec3d481c10442140c272931120061d449a792f11ff6044c054854704f1088603b807f04422c140e242218542046403b863d0012036c282836d04421ef43ca93111b52138c18541c18d8a01dc06d82a1044218f4004850506da1ef43ca81c108561a849889003021e12641ce830a83830a8403b807f0d86071406d850506da1eec7f381c126ce08f213cc7952006044443282790f8e172c02c85eb103e1ca2150c077044208d435286730c7a0a440bf800b0012136c1498fcb00ee18f400484db090213a421182a108a9097e39f8080845b47f4979422995b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc0ea80fb15d100c60af8f6a805b055c0af8f8b005a016404c803101820f1477a82f511da3d8a060c03102ae016404c80c105ea484477140c18062057c9088f568063026402c802d1f16055c0af815b093e0f84004881b012600c477182f51ead00c60c2805d0ae20ebc3ea85971d7a3b5c01880fb0e4902660d08f4480b306847a281571dea06140168f8b02b600940af817d093e016406080491d9e03ec04c81370eca1e3c07c8a3120362adc0668e9122623a7a07cc65f0fbd030602c8185005a3e2c0ab815f02b6127c1f083eb0012206c04980991d7a3b047638571075e20f489840998062268a016c1a11f16055c0af815b02fa127c01e80c105fe00b47d58f391d863b9c9f7814d0a920164a298013053d00b617f808d018200f40d08f8b02ae056c24f81f7050600b47658ef11f8601642a4840d053d00b60ad81571f1600f417f822b02b63e2c0d0803d01820bfc04681f70506026401686411f89026602c856f030a1014009840d013250bc7648ea1012600c407d826b0e4a1e2c0eb402d893e05f40ad8f8b034200f406082ff011a07dc14180590ade021c012815f038e00b4122819d087a03e416a402d805a35620e3c56f04d6075c3f4842e805b016401680991d023a842a4829e805b00b429f854f0a923a8478c80e7051e2012016c059053e3904740802d01ce0e3413281c6853f00c407d875f07190a0e75d8f411e8600c42a48641081a0e343e6881f0fc21ffc21f823f013a10e40b78e5683ef0bfc060803d03423e2c0ad82831d763d040fb8f42850703040ab815f05063d9c17a8ef08507057c0ab82ff007a3e2c0ad822b05ea3af40fb8f6484573abc77781f780621524320840d099a0e320a6cf391f5a3b0c77393ef1d3201642b780fb04d61d6409b40c182ae0a7c0fb80c1007a3e2c7d88fc5081a35643218fc0818300f40d08f8b02ae057c0ad817d059a18f423b80c1065e0a9c25f84c9053e1be497b867305aa053417682af1f9609da0a6c03d285e004c6768fcb1ab903061418477007a056c1158157018213441a9806522c650bc40d8013029a46ec1a2429f87761342060c28308ee18f401e81a11f16056c115815702be05f432a92f709a20d4c16a806522c650bc40d8013053e39dc0a691bb063a030430b8c491f5d0a0e23b863d007a06847c5815b045600940af817d059a19541538353097e4bdc16a82ed052a0b7c481825904aa0a0a176c00511fe0a3c04e42d59d163a447408e991d423a7c018840d0ad607ec2a142839d4a0abc141861723421adc17489eb13c6255c4f04283a1b60bac7b582831dfe0ca4195840d18890a0e16a82ed16350686012880d0da20c24141804907c2056c0a6881b238e0d7c2c282cd22da068415dc4bf054d0a7e72e8f5b01823a42141c157004a20340ad814d0092206c26f89590b060c3c18486d1098a09f40d0426381f6073688083ae834323fc88880c5053a0aa4298849281831104076803d08721dca059c0b306560c7c66840b3965e0c845b9409d8182031404e8492811722541938544806700140068090804b056c0478025080a0734045851b03e202cc055821d0de231a47e48f8b0a963c6c3e4803303421e143e788971d9d02ce16580ab9f160e247d0408b811e4844045808f0606009416682bb25be0734122815702be056c27183e31ff21c1c37c82eb1f92313c059835d0155084616682a6839b006c012c08f0116055c0af815b0492009490881f1093e08447c581cd1ec63bb47638f9925da3cfa0e6c3c51f4100960128303011e0732012c303011e0124042808b02ae0b3413180250596167c32c865320ca002447e801f0476238a131c35906060a840ad808f01160924115804904c60a0c18d80c51cee0a7c926865d0e0d0a0e04784650605098e1ac815b011e022c124822b04c6037c30b8fc884c7056c047808b049208ac1ac8617060605f47e4828306ba02cc03d826286bb093c7e0434599720d1467a43598606056c047808b049208ac042815f2376007c1ac836509ca0d747c582a11f8a104c73b809d0712449c7d04389878a3f021b2c303011e119432e830286b3022c181815b011e01240af83590cba11921acca59049208ac272835d06b2356a1aec21d11460baa1acc4e506b233bc67b867d1f820a241278bc5052635621acc4e506b23dac190814319750d6665a83211ed50d166b18d731ace31aa18ec3270b990c0e04782ff859a0a9c0ab888084972cf45af8b5d1656255c5ab421b85fe086ca2d815909a1086e17f824b23760f4c01e82cd04360c742ba942705963f8c47e838906760c0a19ad03f1a0d0c7610d82ff07a60dbc8dd8575059616f419d90950607023c181421b85fe0f4c01e82cd08ee086c15384d1097e056445188e3068a351210dc47705fe092c1e982cd063a15d445188fd0b82056410d82ea863b11dc8dd82cd0b3a23f40ac81570607051c1f782cd0952228c17591eb03de41da17fc15509a1092e0a484d082cb13540b284848377063c14981ba8483356c6cd93551b2908b66be8bdb27f2340a0fbc2cd01f907be122901e807b0b3407e803d19da00f451e85db007a11dc1fd418b99da28f42268d00807b176c01e8477101e0dcc3de884125e2357201ec477007a04fe52c82ff14d503e61668157077612c2072c957139500f601e85db059a) (ReplayFast.packedGroup 6 0x4e4017402b8272002c2db85a9007a00ac017c211097e100c32a829526d2238a015c139001616dc004802f07de0ed401680d10056010c1478354808704e400585b7001200bc1f783b5005a0344015817d06d616dc2ce85a90272084425f8655052a0ad40bc92cd049a094c9db402d8272002c2db859d0b5200f410886d1097e00b432a81f6805704e4004802f07de0ed400585b307a616dc2ce85a902fa11dc01e80050266022c23380430d46047c30b80450da2084425f802d03d605e40638ead1e4a3bdc73f8fb91c5e3e44029802a808b16cc2db813901a205e402280c7040a2cf444a80b3063213547e5408b8272002401784af07dd011652c89ed13c2278c19081de805f002c2d481390b660f4c2db800902fa0f6c1d491eb0436000c02080450d2605240688477026605e430b847f005e27ac4f089e313de359c4ef402f840a099c3e488948017002409c81f3001612bc0b0400b827200240c0802f0282002a017c01b232e50f2005c0090272060402281f3076a0ecc0be8477007a0b341e9802f048a0fcc1ca81ef01c62d0c89481910376002c0688ded042e03840458204805f002409c818107a6011408783b30752148c18486d7005e0c7413f863a863b04e401e8660862b0de4974402f8dae00f401790cc8613002409c818107a647ac18481f302fa11dc2e2818f080626540738ded16d23a8c17482af286a278a187d21319c90c262af8139118214343339047136a11dc36d430394f229fc236894485f31b7c2bd86db06be0be217fc6df0af61b6c337831484d7090413542f1a4ba33ea16ac4db09b23572120c24105aa0bb60be8ac285ab09040be825193a6203c56a4241848204fc128831b02de0472128c241027e09446768d5d070a136c60c8fdd051e2f12128c251101e3412128c4f71882214438a424194b204fc51e824114da01fc5378c412861090651e8a590dce1e4c51881c514de05449bd9175065627f412889e8838b296451e831b03173ed44fe413f888204fc1b781c5031629c42268d5e8317110409f818b04c20844582803e838b062c0bbcd59101e29aa09fc13f0316356452c8d5d02fa2b540bb83730f7a1e543a880ed15da071436183630482050c6a9413f827e29ac407818a827f113409f818a82ef11346ae8ad51abe136c27b93e31fc2190438b40198076057c00c83e31ff21be200cc27124220064197803b073a4c6416a9439012246cc78d806305aa056c0a0848b0d2219cc197931908f6006c01f82b709d601fc122842b0de215341768b05107218ac33085db08aa136c381884910963f6c39d900306da0af40bb8ab285db057c15b807f147a14e4147862b0cc2176c17693991a090bb607680af0be22bea16ac01b007e0cbc15b8245085616d414880e70a9a09de41c8b0504ed0066138824508563ec40be801907aa2b7a00cc24502fa10ac2188019053f274c4b18a3c850711c4333848a84e300ec4bd917f074a1a840af86f884d7357c21a8a7084cb060415481e084c70a7447c829a8493098445b4247872a0bea115c05f0979080632a85b5005a07de15a829483a7267416681d3049200140019065124614841d0848708d1040608081d503af160490e81d320ca000c12441d5848a106412341d38aca4242093c1271cd907360cf8f5a838f3ec471383cb1f4106f67368e65078639aa0d8cfc11f160f3c7d841a18a4200dc0544185890e1c1a0a6c2610e1904de73283cf1ce1049e73583c91ce103e684483a112f60e8c290930b03e503065aa8ced063e0cac1928cb31ab6318c3f586f11d61026602c83530446123a049c24500c310dc26182a680b70cbc2da80d509864be4251405987fe016470783c31c2901661ff83cb07a23dda018c1cf059500be1af87c512a6049a016c1e90c5606c2012cb371506258c593400982b6055c012802d00ba138c26f800908ea00c402c805b00c20f9c40d803d01263c4479a890b1d8220344ac830f005e0bc43658237105e09c47cf4093a35a47ac05e81d280c3016c018802d004a0174024880d1e69016e02c8031005a055c012805d09c60f8c01d815f02b605f40308ebb00b650e48f18ff905d63b5479f8e8b1df603ec0c1802f057a42c4100878513be28e4540405b893e056c0ab802d004a017427183e3006201640308ebb07ce00f47a08ed51e7e3ce42a0805b0ad2190c04c83af0fb220641e083230885018602c8157004a00b402e84df08ea138c1f180090076057c0ad849f23e6018c4068959061e024400f82f10d9608dc049827105d603047768ec71e2e016c07d8060818303047598ecd04020afc41840c18ad202647698ef3005e20ba04cc05b04c50166018802d02ae009402e84e307c6057c0ad849f00b23ca475e8ed71eae3d8c40680fb00b615a417881cc80c3443c0c1802f13150166018802502be01244068f2880630094016805d02ae057c0ad803100b23d5a02ec03b00ca0f74048405980760b3424f80590122018403283e31ff23b8c7608f99215a3e7a02cc3dd12163b8c4578ec0806300b401d802502ae057c0ad849f075601742b884e307c600c476b8eed03f601641f383af007a3b9c3ec8eef10321504321844280b33b5c1d584e30092478c7fc903105d61be444a4031805a055c1d584e307c615c402e815b093e00c41d882f5037a1f5c3ed90f30f22)) (q (ReplayFast.packedGroup 6 0x29fc52289ef144e0c94a40830114f628dc2d9826d0c6a14ac9cd407b80161794022ca3d001605f41f98079000a04e402285b3041e057c4aa83f7209a46cc6f9819313dd011611780451ada13cc768830e80f30014005813900fe0c6c1b7817d147a07141c885ff20d603fc9f581c325724144017807913da277c193813080f3011403c8da514f20624514407994ea3adc51240458656464a017c00b02720a8a005c00b0cbe001400582b1005e43f44ce81e0805f02ac017845d008a001400582b1007606cc1d2402f82fa01e400280450016195c15c88f127621c7c1a4834f0806039c29e82df0cba01ec22e82b10542056c0af870d01420abc5468219005e0b940a1832701ba31c203cc00b0572117402282b1000a00ec1d2865708c501160028045243a117202dcdf3167a2d549b989e8808b057c00582b10df2011401d9238808b001487e80aa805f0a4c062850100270b1451e400b800a002c0098019005e43f410f402f8016004c00c805b0b4e00bc299875504d63ec2017c65b0b4e166c10084c30089004e00280132906071a009c005243a07ca005c005243a002c0af81c68017004c03c800b000a0ef41dc83b7290643f48ff80030a420a4c1128161074e048c873400b80f200bc0f9803b00fa0fcc00281b3074e004c01781f3043201f403c8013005e07cc042800b07e6001436f809f0412107c01d801f02fa022c091837f014a0a44073408b80fa00bc0f9800b07e600141c8816b0282056c245407d80f200bc0f9803b00fa004c836897b074a157c1499085039a05bc8ba402f80f2001400585550cb6063416382a705722f9c167802e80fb004c005807d0446049a03ece6d1cd60f2c6ea40798026001419e821f04460162015c1371cd9004e0028079067a01e4005821f00b2024c01581bd062a004c2bc828f292900ae03c805902b6139c10f80130af217042a9824928b61264015844a8027002c03c821f012601640ad815709ce15d42e085510026030203ccfb10116025c83680b300fa07cc01d897b074a024478d855f00c6421403c8117057e288421a8c628167002c03e81f3024e00eca1c854d01da27a204bc08b1f620014005809700fa00eca1c854d07e600fc09380ed147a2c145384097811601f40f9408b800a487203ec575223d00ae06f832b189d006e122843a801700ac01a800b018a3dc41498090801700ac0af807d0016001410f912d003600d4045817d28a6025c03183f302ae02ca05ccb050a7102ce33082f905fd025e1f9809102be056c0ab8005007e05f404b8005227615ec33040978a9a122c238829110720b7c86d86df0db6067c2c187eb1b4e2c1429c917481170014005807d043e00ac01a801b074e47b4292852107e61b6a03ec02b006a002c03e9337013200ac01a8f710446024203ec02b00fa46040ad814109a501f603e800b0866026203ec01b0056088c2ba911f06a500be14188988057002c0e3401b801600ac00d81c725f20064017402b9ee200ac1388035012200be2da821e805701642fe81f28037002c06a8019038d002e002800b082a180c1d694830cc1002e7b883b8800b0b34197802f0016006c002807d02de00aa03ec00513fa296405c802b823a0016237802f001600ac02482cd000a122c0aa81d709610016166846f058e26cc1e9906d210e157c22387f9000a226c27f85df03c9006e4bd908908ba002c00d898f005f002c017800903c100be32f800b001209ba016cb19165624045ab402b801600ac004802f059a1af42d3802d008900be1df845c8057002401581610016012401782350b6a421c0e08293258a063a017c07d005a00ba03ec02b02c201fc00d800b058e3c3426e90870cc60782017c02b02fa058416686bd0036002c024868b005e00dc022c59b0cbe0aec100402f80361b0c16686f90302070436384a5292647bc1508657132641946f68f711b6e2efc17084c70bae226c18a8025005e01f4738402f9ba651046f4402d8cba00f2015c6f50016006c0f081d308b9002e16681390996002c015803d02fa00240ac821507a60cbc26883b5005a0cfc2d983f70d960d04198866123d64bdc2558df3051e0ba4752402d82720f4c0be802b09960114016802f0806039c029c5391d49011609c82cd065e0f4c0be802b15b200b42658acb15922b049319310805f33ec6828d071a0613dc92d402d805a100c005813907a60c5c0be8477005e01146bf8d8102a235f2022c13908ee05f400583d3005600b4201802f062e01147688d9e808b4f14147822c805f0c5c56c8ae3278a2b82016c17d0012002c073802b02720f4c18b847701a608442648e9d1bca03c4a10402b82720f4c5328a3d00561b0c09c800b02b2057423b817d0dae0024201814101ce13441da8211099212fc16687b907e6296418b933513fa0a4c1a18445052a0dd4a1087bd0f7e029c4208735120629b4377801f242e161c0d68df313dd00ae09c800b07a60c5c23b802b06720ccc6c38d1d287629ec53b857f144d00ae005800902fa04e4015801b0b660fdc1a091eb04f500ae0058097001604e423b831702fa04c4532802b147a29b476c8a710f2628da005c2cd065e002a015c9d9139a03944eb400b8272002c2d983d30b6e05f423b803d005a00ac125802f0086203c59e404393da27144f089e30f2627c2017c5b70b52) (q (ReplayFast.packedGroup 6 0x4e400288c1270d01e6017804d00e20cfc8d9800b0272057c4aa8339062e16cc24e805a80e301340058139287a157c2d98071040e0c2c15384c3093625540ab815b010e01d43398837005e050403c83a900f60a544b9806b008a05f4033807f00fa488423e80b1160a2b5a03fc0b9107101f60be806b008a01f441c89630a7101f6005806709b605f4035804501ce01342d98139000a48849ba80a70eea0294420801f0e06027c2ed910b0cc101ee033800b009a16cc035804502720a3c31586610bb6136c1064079809a002c09c943d0abe16cc038820706160a9c27584c312aa055c03a8673106e00bc0a0807f02fa0e4c16c90dd103601e4147862b0cc2176c55d88ff019601ac022806709b637fc381883f1fce05cc033804d02fa0214548407983520a52038c04d001604e42d9943d0abe20dc017806702fa01ac0228005209a0f742c083bf270e41440b0849b0616003c0879197091a1b9415385310442284c6f684eb0cc2029c17486191652400c910876702c6213438c8a8e805f002c0268005011e00bc11a834105260efc8268161258a1022033c00b009a16cc09c807100ce023c0178235068206048cb878880cf01c40358045009a01fc03380b11ab9019e033804d00fe3412033c04d00fe2dac035804d00fe002c09c806700e216cc00282d502d21d9c3ca8fe70f7a4d9c92c836d199231ec18b8269110a0e7ca1e407180ce002c02685b300fe05f4035804502720014122832f09860a1c03c807b08764f7433092f700fa0a4c147825505a24dd43ba87790f2a1d4c079807512aa01c40fa859316e901f6005804d0b6604e400293eb23122554017815f050a0a5203dc00b000a013414380670272050403f806b008a17bc301863517ba09146828cc926ce1f9c3ba8c7b0f2a48f49948d7e80f3002c026832f00fe01ac0228139014e2f9c30180af17b9019e0be804d00fe2b8a026c17d001604e4026836f00f22b8c03d8079009a002c09c836f0e2201ac022806708a501ee03584f500f2002c026813906de100c1f98045181e022c9da4079809a01e403d8d0300d613d400582b9083a100c0be804500fa02c404b8229181501f600582b9083a100c1f9806b008a301c677882708da41bc0c48bab193231141ab84ad066606bc173407b80d601e4049806b00f213d4005804d0572107420183f3008a01ec6b18c1d104e4ed40418bcd0eea3f9c18b87950f76400c37e810f18d60d5c1498b5d263a32e411384ac80f70134201806b008a02c472887671fce4f1c61440798016013415c841d02fa2b64176814315c101360be8079158601f403d807900d601140268ced00d6341c0058045027202c41208d0506360314737408b8eea1e54682831b01690136045931319f21d443b387711fce212c9e393671822013465240978ea21dac3f7876709b611b433e87a3080e4e62026d37b1ff640645dc8673009a314a045c4db09ea142c92e92691fca214442a879510ee1dec44f407d80fa1d9c4268079000a17ea03ec07b00f2022c03c809700f601ac022800b02724d3c99480ad00fa3492056c079001604e41c082fd19f5025e0be800b00d6011409c934f26522b2c56282fd0701022e0be800b00d604e40458acd15220c6c56592691232214494c8ac48117341c03584f5001604e403e824500d6002c09c831b0bfe03fc5c881c307f22eba03ed24910a234140da82f080f7340c03cc07900160c6c09c838100d62c14005806b008a04e41b9880f0f7a357c3ca8bdf05fa4ca46c0407980d62c1403d806b008a002c09c863d00fa372c4078079123235d203ec06b00f6024c6cf407b82fa002c0358045027201ec5828a8f15ea2bdc19583750f7a1e544209311242e2b5c48c8ad880f701ac022817d05262c1457b9357153901e61b987bb1fce4d940968aed09ea01e4236812f1b6501e61b987bd10821e5439d87bb101e136c7e5934f0ea24bc40c384b90a8e02b451c85c9104217aa035c005007d0116022806b14b20a4c06282731ced01ae03c804500d601ec00585b70272023c0c0838707e60b6c1818a7c80f7002c2db8139011e06040178005046a0d040be883705262304148807b04424fac828407b8abe465c25b81610d8a3dd424d406b808a00bc1d5806b09e649a4429884d0fea12848fb8a3e80d7002c02285b70272023c0c0839314b201ac022937b052627f2035c07914dd011603c8a6f147a01ec4b18a3d00f613cc0228a5909ae05f44e28f0313ae02144e480d7064a2b644528371248e0b1c205806a80f701ec51e804500fa29c49b3808b14da024e0a1812e81171b14518407d82fa0014005813913b6271415c841d13aa3b6475b89d7139216cc36081dd27b501ee0be8a3d00f2002c3ba8fe710821eec03d89db138a0ae420e8ce5263a1b144e5407b801604e40a08a3d0eea3f9c3dd804514b201ec03e8a79058e0d8203ec2b9083a01f44f589670d8a29d203dc4f50eea21043ca800b08da485c37e807b14da288419f8673287901f64f5931d146501ee26b879510823a4c0b4840b0e05011651e807b008a002c1f98139011627c426d807d14fa246419593c514f1022e03d804500160fcc03c813909b62464042822f1e0629b2042c00b00fb0cfc800943c80f70fcc03c8a7f160a2912022c00b02fa0fcc03c8005027201141c9807b13b2) (ReplayFast.packedGroup 6 0x51946cc402983c2009e0178018804715ac17a80db21f100660118019004e48440554027803200a4011800505961bc47e4807d043a07c401d8ef51f16145c013403b82b6008a014c0190362008c1dd8019000a3ec402a82450132018200cc0230052001400c800921fa3ec47d083c905963f02014c023007600140ad815f005207c48d7806300ae1adc8c0837d0065015e0f8835120da158c8d98033055a1a648c7402980460a84004827902be056c77a805b083210a487e805706a21d0c23d8fa11d9e3dac73b8f45008e03ec01486b91f921e2c160875a80af008c004805b08320a8413c815f02b63bd402b83e308f6009c0238fc880af3f0478d8ecf1ed6011c15e8fc90df20bac03440279e36066c76740238046071c13780710586389a011c02303c23f0471383cd02023e82011c027075616348ee8ef5000a0b2c2ba80570de231a43738fc903a207c47138e77004641e417a82f2804f009c00187871f41009e7d094831dea001403d807f0de2001403d8fc90fbe31a40f882f31c4e3e2c013800500f61b9c17a907905663c6a03fd17f266e1064267948280e31cc4a41800307a64cda035d12720a501961668480809724244c484230832011e859855f098e121c466404588e6134a01cc039006607c403881f3048a084406f4039806614940f882d7072e12448d58be7090100ce01c8033008a0aa402383ed00b203448fd4047808a0aa4122803303e2011c98180d4808f00cc0f8838a808b00cc01c81f1008a3c1c2c691b3235a05f486080e7013611748f191b302fa048c78380050b8601ac482822b02c101160198005007207c4022804700b2087c2e191fb10ba007441a4047808a00cc01c91e303e246cc8d6824502fa001415383d305724c6401f85c300ca153427686df200e01fc25a4045806600e40f880450ac646cc8f191ad0832048c1ab82790096011c0af8091090e494a023c04708b9024600485e10dbd019600281f1032a03a422e9007001240b2025c0050536218c2074047800a015a022c03903e21634002807d015500ce022803303e2011c0f8800500f9011e2ba8005053a011c0f48cd70aaa0d4a023c5230a560ff442d85f704861ecc24940458066011c01c804500ca321c0f8804b002d019602c8555000a07c49cb404b800a0a6c14e827f10b5011e01c81c7008b00cc023804b007e00141548044809700cc1548047093e0132023c00503e20aa42aa85bf0af2005a019c0390066011c0f984290381011e0af8033006a00e40f886b700c6024415483ed072a10cc2c1895903b607a440891ce806700e4023815f006602f43058116806700cc01c82a907da0e5400281f1053a160c06b40338072011c0ad815f000a002420281f1006629ac025806500c602440038021007614040508ec71e2e0af40c1829b053a05f4408827d047e216c29e809501761d1c3a483770f0a068c30d853f1dbe07a40f1820a80cb00140198a6b009602fa019c1f10072011c019817d1fde019405c40bf807202f6023815f0256045a05cc15f043e049c2a68f1b007603b48bd853680cb011c0af86b703e2011c03191af015501760028d00808f07cc154845c807302e401c858503e202fc02e804700ca001405e8df28173011c05f839500ca001415480d7017102fe023806505a6130c24040bd8aee0f6c16982fb07fa321c8c84065800a019405cc1f10539019602382a901ba01942bb8cd706a5019606e80bd017e011c15481f10172019400f800502b600240be904d029651c4131825d069e06743e940b981ba02e402340dd848a011c05f80bd03e201741ed842101ba00e406fd04d1be5037616683b50edd035e12281e919ae22e201cc1f1008e00e415482450aee0f6c2ab81e907fa3f3498084a28073011c0f880d700ca0f7401c800920a2148406881b681af011c154824503e206041ca8397235a46ac248899117ce31cc06b40d386e61eec3de8fe7109a4d94913813481a3095c12a82fa808f07c40688f2b008d034606880d30012011e02380d103c1034e83090fd1be503460239483000a0112064c00500f5011e0f8804729060b34064404783e2011c2be80d103aa034c2b191e323561fca023c1f100ba41846f981f10ac6011c0db885b01af16040f440d597ce0a9a069c1f100ba41846f940d18ab62392064c32f224101661f78058818f29644ff8fb5147d030624e86cb209902e6154818081670dcc8098592815b001409f40a995022a0c4d887bd0f2a4c4437e8a8907262b6204fc34b069e0e0a04bc08b05ba2a22045c80f12c62d82042c083101e2d52041ca5913de271428e89f080fb0fac2ba80c880f715dc0544079846608dc14b40718a4a5172035c005067e0cec2e1406785520f9c8cb816080b70014232404d83c2520c2c64045801207c43ef81e0805f47642c6400b96c651fc5b54005801601342d98139000a293c017800b009a16cc09c8071062e057c19c833f12aa12748d98045072a016a022c00b00e2057c03c8139009a2554002807b093601f4296914520a2003c18582a709860cfc19c83170b6626b4022843b0cc24fac88882812215011601791b3001604e40268955093a019c2d9817d00d60114301843301de020c5428b47164e0c0458a4083960a4354585407d809a0ce4005815f0272001433a407b809a01c4005815f0b66)))) (q (q (ReplayFast.packedGroup 6 0x847ba8c8d060e00547c58549071d00563e88745010207e47a240078002001402d85ad0b72005400381331eea49f431a905f06224b2c1314015800a004401d805b0b420fac2dc80150276007c0238091053a01e48038369001605e4183908104b609647138c8d11d20c9463d85e318c5011e8dc92cd200e024200ac001000a00fc094805b0b420dec2dc8153191607b400a8d1b020e0424263829d254a423c1b482630692187c06992cc8077001401f812900b616841f5837b0b720034007800300be01b4048829d06d202140bc8253259a034c284834f08f201f2017c013015200bc019801101763f7426d84d50172018c05e4033800a35647da80ba805f0014008807f0022000400280bf00660a8415480ef0076055c0aa802f0d861b142088f75009a322c02b93370852109c20c839d11d2073c02380830daa3ab40278e83058231da017c00501de04a49d2802e8067014c122842b12c600ca029c00502ed004e009805c8097179c0e5404383ce0042009cd030002010c56180530702012c01f86c308be004c004805b0032051c038878700a901c600280190252016c02b858d084e4cdc0a6813306920d3414c829d04260a2c30c833480970004029838104c2127c038805b00324874031804a80e30004009c457018a004c73b405380020e041b382a5014630d41b480d50bea016c2d086350d8e00fc04a8053070e16040e0815f011e023459e81b9089d014e1528b6519f633b4196867306ce11b400880b102ca0454623404b8096055c2c6404395863414008900926aa33b402186231a0630245d68053007e467c04d8c9a80a71af404c404380861454681404380224d5467680f3000a091415480ef23fe055c22e858d0832341c16586c5000200442aa8f75266e322c26384710aea1b940e780528063203c008ca3d008600441b3809f02fa01c456c8a23006229e436286c305ee28ca018c0050022027c038804306ce288c0be8ad90062296453584f7016e031c479832501d22842038c0050022010c0be803114b229ac983845f16ca0d2c53380d700e213cc0e488f31f6a271c4fb89f3016e0ce4164832513b901c6000801100862d941c0803100e229c206bc01100860d9c5104043808629b204fc011008629b41b38a21013e0da461a832d0a5619cc31a89011461027e018818b14b10256360836880df00142e98632808705f4076803114b23ed44fe801106b60c3424480a30ab217d402188e314ce28843bb89d2808700440188a591f6a27f402189d2802329bc0028a6b0062004452c40438062296402180a701b1010e021833b034a1844037809f07361bac1fa858302aa1a5c0ad82250b4a0062037c3730f7621349248a7080870d6c0b686e7012211448038043000a29ac4b387bf0e6a163c19586ee806300c41548a3d01ca0dbc0704031947a025407289fd00de00c407140ab80ca015a018c001048a0dbc018842708320612018c2450062116c055403181ae03ec07e803100d103f690e81c081f7001436182cb04c901be03780ee81c3025407189fc8157001487e80ab059615d42158037048501be04a80e500de47fc0ab8001048a0fa40708005059600dc0e7829880df0024002800101ca1b0c0378245059612a4070c0e103e501be03786d320c9025600280f101ca03cc220806501f6161c16580950d861d54533885b0c3203bc09480fd02fa274a07ec00514d64d94915877880cb03c490e83bf00c903ee078805780ae1172079c00101f903c6000848081db03b453840ef8002120400c4063800209146b7869d08ae1b241c085f300c6106c2ba841681db0dcc3dd932713a503a614689ea81cb29c40be829e81c70014535911b14dd03868ef81c080cb019400c40df800248bc17240c38002010489480c281bb1b1427040db85522462011c1fb0045013e0d2804e8063100c01840d7858e120a06ac261032d0346430840e817f001456f40bd800a35ea05dc00517b102e60028d96815300146ca40a384c23162050c6690209025600281a08123001414d4083800a116203ec0010146131c84788f4806700146cc400180660ae415b8001059a00fc5828ae480670adc561800180660ae4002800100fa12d4942814f10ad01f601980830c4600cc00082cd007e49a47f08c088067000401982b7057213ac41c8fec80670ae46834001857201f40028d99057201f4683807d057229c416682b900fa00fc2758373101e1eec3de8d5f1fce1e549b38171025200045ef932901223602000c2b919960d7c11f8231051a00045b68d9f00660d6c83e407da64e1eec09082cd007e2c1404182cd007e467c0028c9b012a33ec0508d05017202a403e813f02de031413c8e6e81730b3401f82b91a0617ec0c48851188e1e548039329175902a625d833906ce1afc62380330dfa2cf43b38fe703b102868cf8c9b201251fc5d69007188d026e35f8099851a00cc59e4095859a0ae427585fb264e21543b3877b262205c467681290123006415482fc8107001415c83d480ff203c6ac407d86ce311c166803f16ca0cb467d8673118901ee002829c80e300142328069039e1a6c5f4829c80d3001414c406380761be2030d067098d0096012944900c2020c535406186ea2df4054405782ae0062005c00b163501561668245054e00640f084a723bd00ee0ac8018805f) (ReplayFast.packedGroup 6 0x2a00fc0c501aa003c0de80c90055007601d8245058e03e200ac005002a00ec02d8427003300640ab8028802b0914130806c800b001400a8ced00ba026468280a306b6176c0218c0908a2005c3ca8082802f0f5c68340158062000400283730f7a1e5400e80170d02005437e8d5d061a354c659887f1e5e00fa00ec001000a011c1b987c10e6e02b400e826101460e6c01d85db0bea14bc02d92310c962d542c3808f034a0cec224401d80020b546ae8fcb0286024c3398d530732355200bc03118c500560008327015e0bbc6af401386ae0ccc06e9252802300440004005801e0012001c001001e000c0608011818e125a007c6e700010036036804b1cf500060be800080170164398818080070aa40034001800600040024007818202aa002c0ef01e2055c060806508b9000e0008d5b0062004a000c001007609140568fb08003004c0178001055203bc0ab8003004e0aa40778003006e0a842208427083200142ba809f10b6473c11c8068800b161c30c83368007450c02b40018026016c00183d907ca0f9c0028001012209fc00386f9067e05d40188b54800f157c37981cf0c12001a000c3e707ca0f641a08be900ce12548a585d300023142002c05b00060f9c1f28013005e0034007803f000a1be4033855f0022005400b86c50eaa322c7e9823b0186002c35780cd0c7e3aac0358e7c802f005c0628b0502f639e473d863f1cf9005e14680e704ee3aac754863f1d4d0056048840f000d00460f8905f0c11001618b834106720cfc03d809123663f047e380a3081e1abc31f800504063c8a007c013005e000c006805b07ce0f941ec82a10d861b2c0078341067e01ec8d986c7035602140ba830503da3dc400586af0c9a080c0358e54801f0f9c1f283d9054200bc37c80670abe26ec09e8147095208ec00a834720ee0084020807300161abc066863f0a8201447d2400d80b60f9c1f283d90542003400786f900ee019c2e784a9009d003e36586c302b20d0419f84df00f6024436381bf0356096c13a8175010900360068341067201ec04886f3081e0cb405b80d90dc9003602d83e707ca0f6437c883700ce00341899147081e1092006c00d00d2024412b8408801b182437c840f000e0a342048c5100da1aac873400781162a2a001c05b0882004c0178007002e00fc00e8003038201d40af808f011a02447e080111f8e003400780cb04fa095c03c86b70e9e2a2c7f393748023024437c827f003e02e4008900721d21ada00fc6f90ce61b140e780d103ba158435b8031005900360038fc1005e3f1c007842d002600bc02d8007002e007400181c102b600fc7e38fc1001e096c12b808f012208c40af82a1001a1314052881b008a042c2b380df04ea0092006c013005e001c00b805b003a000c0e0815b007e055c7e38fc1001e095c0478091081e057c37c8837011a021c006801f11fe008c47a90df1b8602dc1b380258d6e2c6c54587e71659008e2c188e71f82003e31f8fc4801b04348b9842511e9000e0178007002e016c00e82a120a60f841df81ff0b024134006800f00063dc41b48023012200940ae8339067e1bcc24c927d012e103c07086e511920d2406c81b90161009600686f902c202840128097a11e013a012c40f11ea05146e1402380163bd4150834117d2102441b81610136069c12b80a103d2013c2e986af019a18fc2a080231e99001600280248023025c008408b8116004201cc00500710386002826281b3001490240d7847a004206ac16f0021034e0cc8010819f409c00840cd991a0042063c4310021030600282ca817b001408d40b9800a40b205bc00507e102c60029342815f4dcc00840a99fba0042000c001090d027e0008416813723a40084099a6aa004204ac28900210226994801081074c440084081a012004203fc0cd002101f6067801080f303dc0084071815e0042037c0f5002101b6002861280d703ac0084063800a2bba030c00515e1017e0028ab880ab00145634053800a31da027c001098d01360028a9a808f00146ac403b80020a9a00ec005053a0a641a0808f17d2070482983bf0556022200bc011005e001c02d82a100121b2c36386bd03820efc1da801706822fa484a801d018a4b14204812504fa09fc005806b11ce1abc646863f1d5603ac73e401d877e0d0484a86cb17d2040c361828d06d6300c0924017800a004c01780070012070436186c70542030400b829d0c1206ac0424017800a0044009802f000e00240e080c100b60ed425286c30d8e0a84379829d065a02146f9825704aa01ac00a806f00161abc64681fd0a31002e0088e291d4e03ac73c40078002001c02d85a10b5a0fac1ef837b0b72161c1508441002600bc3788c690dea002c20b807b06e61f0439b86490c9618642ed9368801700040028161098a5284258803f01220a741b48017200e002a00bc085063e2c140188cbc8017002c0bf9490800f0004002805b0b420fac1bd85b90542004c0178159000e05240a386bd03da321c3788c690952131c20085cf068e108c0428179064a0c7c14e81ad187900560008060800f004c0aa815900b616b41f583df06f616e4150802f1ed6001c23d801d1eba024400a813304fa330400b8084802b389c8348005053a08fc00a8f8b2922046478d4015800a004414e809104624b348d5825304ae)) (q (ReplayFast.packedGroup 4 0xdbc571400d8006002400382a906de2b8c000800315b200244ab9323021e004c55b400b8002000c004800705520dbc388801100c600fc06d8ad9031219f44ab800b2645001e0078006801300240018ac28013000c00a80bd000600240188ad7001a2af400083730642005a006c003001200c456b8373002e000400183730f7a1e54193832b15662a3c00d801915b100261b980030f762134934803f0e2a12cc3df8735003a00c40548ad50002000c54b8009055201241278ab706421bba004c00f000600240068039051a2a2a00ec003017d005600a83728037000c00d8060802b1eec42687130029006e09187010a3e035a00cc00309aa02240b384611539005e001800100c21efc39a80f108d500560018ae480230004001806100aa0f4c1b78ad900c6255c36b805e801b003c060800302fa004405f400b821e017c04a805300260132002c03d10de006a001c00301e2001400580330006001406a80c5015a002c03d808f03e20dcc01880b30f7a1f045e2894b1aa613bc6ec87950ea642ac067806f18c60444089807f00fa1c9412f400b800a03540628ced175a017405a800d1ad61db43ca8c090e6e005c22880d30c320b8a001c00b00b6000c21480188007002c02d80051cee01c400180ba80170054002801d003e10e49f5809d006a) (q (ReplayFast.packedGroup 1 0xc004800705522b64000803d000a029c05940058552091c00240018002000c56c803f03122aac001800b001a003c0408a96801f000c00380090552) (ReplayFast.packedGroup 0 0x17d00062b0c00182510006002400382a906de000406d8ae28003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32129 : (runProg 6 (evenMask 217) (s32129,get4 s32129 0) p32129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h30 h31 h39 h44 h64 h72 h76 h80 h88 h96 h103 h108 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z4809 u72 72),Z1004,Z1004⟩,⟨(R u109 Z1917 109),(R (R Z5524 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨(R Z165 u12 12),(R Z4038 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1183 88),Z5195,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2157 u44 44),Z5634,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2961,(R (R Z7046 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z429 u13 13),Z4451,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u123 Z1390 123),Z5320,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u109 Z2421 109),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z7498,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z830,(R (R Z4636 u39 39) u103 103),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5413,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z5822 u39 39) u103 103),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3489,(R (R Z7747 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u88 Z1033 88),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1957,(R (R Z5559 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2802,(R (R Z6862 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z233 65),Z4226,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5660 u96 96),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z2986,(R (R Z7153 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1420,Z5348,Z1420,Z1420⟩,⟨(R u113 Z2506 113),(R Z5750 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7556 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z907,Z4670,Z907,Z907⟩,⟨Z1759,Z5442,Z1759,Z1759⟩,⟨Z2662,Z5839,Z2662,Z2662⟩,⟨Z3536,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z4855 u72 72) u96 96),Z1105,Z1105⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨Z2843,(R (R Z6910 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4306,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1323,(R Z5259 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2318 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u123 Z3030 123),(R (R Z7258 u44 44) u108 108),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4559 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u76 Z1459 76),(R Z5368 u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u49 Z2523 49),Z5773,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,(R (R Z7613 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z942,Z4730,Z942,Z942⟩,⟨Z1818,Z5470,Z1818,Z1818⟩,⟨Z2678,Z5865,Z2678,Z2678⟩,⟨Z3617,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3986 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z4874 u72 72),Z1140,Z1140⟩,⟨Z2073,Z5616,Z2073,Z2073⟩,⟨(R Z2887 u128 128),Z6989,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4370,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1352,(R (R Z5289 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2358 109),(R Z5708 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u123 Z3049 123),Z7362,(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4612,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1591 93),Z5389,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z5797,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3424,(R (R Z7711 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z979,(R Z4787 u72 72),Z979,Z979⟩,⟨Z1851,Z5489,Z1851,Z1851⟩,⟨Z2745,Z6742,Z2745,Z2745⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),(R Z4813 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1931,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1931,Z1931⟩,⟨Z2779,Z6833,Z2779,Z2779⟩⟩,⟨⟨Z177,(R Z4046 u72 72),Z177,Z177⟩,⟨Z1193,Z5199,Z1193,Z1193⟩,⟨Z2171,Z5642,Z2171,Z2171⟩,⟨Z2969,(R (R Z7094 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z4466,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u123 Z1401 123),Z5325,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5733 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7519,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4642 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z5423 u39 39) u103 103),Z1723,Z1723⟩,⟨Z2635,(R (R Z5826 u39 39) u103 103),Z2635,Z2635⟩,⟨Z3498,(R (R Z7751 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4837 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,(R (R Z5563 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2818,(R (R Z6873 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z249 14),Z4244,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1281 93),Z5238,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u123 Z2231 123),Z5666,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z2990,(R (R Z7166 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4530 u96 96),Z512,Z512⟩,⟨Z1428,Z5353,Z1428,Z1428⟩,⟨(R u113 Z2510 113),Z5754,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,(R (R Z7581 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z923,Z4692,Z923,Z923⟩,⟨Z1763,(R Z5454 u96 96),Z1763,Z1763⟩,⟨Z2666,Z5845,Z2666,Z2666⟩,⟨Z3572,(R (R Z7797 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z4859 u72 72),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2044,(R Z5601 u96 96),Z2044,Z2044⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6925 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4322,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1330 u30 30),(R Z5265 u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2329,(R (R Z5685 u39 39) u103 103),Z2329,Z2329⟩,⟨(R u123 Z3034 123),(R (R Z7273 u44 44) u108 108),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u76 Z548 76),Z4568,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5373,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),Z5778,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,Z7620,Z3378,Z3378⟩⟩,⟨⟨Z946,(R Z4771 u72 72),Z946,Z946⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u49 Z2687 49),Z5869,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4009 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1161,Z1161⟩,⟨(R (R Z2081 u72 72) u103 103),Z5621,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4404,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨(R Z2381 u78 78),(R Z5713 u96 96),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3067,Z7371,Z3067,Z3067⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4622 u39 39) u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u93 Z1595 93),(R (R Z5394 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z5806,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,(R (R Z7715 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z984,(R (R (R Z4791 u39 39) u72 72) u103 103),Z984,Z984⟩,⟨Z1860,Z5499,Z1860,Z1860⟩,⟨Z2754,(R (R Z6772 u44 44) u108 108),Z2754,Z2754⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1021 88),(R Z4819 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1940,(R Z5541 u96 96),Z1940,Z1940⟩,⟨Z2783,Z6845,Z2783,Z2783⟩⟩,⟨⟨(R Z190 u72 72),Z4202,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1234 88),(R Z5211 u96 96),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2182,Z5646,Z2182,Z2182⟩,⟨Z2975,(R (R Z7121 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4484 u39 39) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u123 Z1405 123),Z5339,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u80 Z2476 80),(R Z5737 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,(R (R Z7532 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4647 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5432 u96 96),Z1737,Z1737⟩,⟨Z2647,(R (R Z5830 u39 39) u103 103),Z2647,Z2647⟩,⟨Z3506,(R (R Z7767 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,Z5572,Z1968,Z1968⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z262 14),Z4254,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),Z5245,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z5671,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z7204,Z2994,Z2994⟩⟩,⟨⟨Z531,(R Z4535 u96 96),Z531,Z531⟩,⟨Z1441,Z5358,Z1441,Z1441⟩,⟨(R u113 Z2514 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R (R Z7590 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z929,Z4701,Z929,Z929⟩,⟨(R Z1791 u39 39),(R Z5459 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2670,Z5849,Z2670,Z2670⟩,⟨Z3585,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1125 88),(R Z4864 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2048,(R Z5606 u96 96),Z2048,Z2048⟩,⟨(R u88 Z2870 88),Z6954,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z306,Z4342,Z306,Z306⟩,⟨Z1341,(R (R Z5269 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5690,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u123 Z3041 123),(R (R Z7291 u64 64) u128 128),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z557,(R (R Z4592 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1490 93),Z5380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2549 113),Z5788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,(R (R Z7690 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z957,(R Z4775 u72 72),Z957,Z957⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z6718,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R (R Z4882 u39 39) u72 72) u103 103),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u109 Z2115 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,Z4432,Z366,Z366⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨(R u45 Z2386 45),(R Z5720 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u123 Z3080 123),(R (R Z7379 u44 44) u108 108),(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z4627 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5399,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2591 49),Z5810,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,(R (R Z7726 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z989,(R Z4798 u72 72),Z989,Z989⟩,⟨Z1867,Z5503,Z1867,Z1867⟩,⟨Z2764,Z6797,Z2764,Z2764⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R Z4826 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1951,(R (R Z5551 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2787,(R (R Z6855 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z5217,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R Z2186 u108 108),(R Z5654 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,(R (R Z7145 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z488 76),Z4506,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,Z5343,Z1414,Z1414⟩,⟨(R u49 Z2494 49),(R Z5745 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R (R Z3237 u31 31) u59 59) u61 61),(R (R Z7547 u44 44) u108 108),(R (R (R Z3237 u31 31) u59 59) u61 61),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩⟩,⟨⟨Z901,Z4656,Z901,Z901⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨Z2652,(R (R Z5834 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3524,(R (R Z7776 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4848 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5588,Z1973,Z1973⟩,⟨(R Z2838 u103 103),Z6903,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4270 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1315,Z5254,Z1315,Z1315⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5677,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2998,Z7216,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z539 76),(R Z4546 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1449 76),(R Z5363 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2518 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z7605 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4710,Z933,Z933⟩,⟨(R Z1813 u103 103),(R Z5463 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,Z5855,Z2674,Z2674⟩,⟨Z3613,(R (R Z7816 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3931 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2056,Z5611,Z2056,Z2056⟩,⟨Z2878,Z6982,Z2878,Z2878⟩⟩,⟨⟨(R Z323 u39 39),Z4354,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1347,(R (R Z5285 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5700,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u123 Z3045 123),(R (R Z7352 u64 64) u128 128),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4603,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1533 93),Z5385,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3401,(R (R Z7704 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z967,(R Z4782 u72 72),Z967,Z967⟩,⟨Z1845,(R (R Z5484 u39 39) u103 103),Z1845,Z1845⟩,⟨(R Z2731 u125 125),(R (R Z6730 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨Z154,(R Z4026 u72 72),Z154,Z154⟩,⟨(R u88 Z1178 88),(R Z4888 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2133,(R (R Z5629 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2952,(R (R Z7026 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4442,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1382 u31 31) u59 59),Z5315,(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,⟨(R u109 Z2409 109),(R Z5724 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7490,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4631 u39 39) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5404,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,Z7738,Z3464,Z3464⟩⟩,⟨⟨Z997,(R (R Z4802 u72 72) u96 96),Z997,Z997⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2771,Z6807,Z2771,Z2771⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4810 u72 72),Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z5527,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,(R (R Z6817 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z166 u12 12),(R Z4040 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1184 88),Z5196,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2159 u44 44),Z5637,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2962,(R (R Z7052 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u123 Z1393 123),Z5322,(R u123 Z1393 123),(R u123 Z1393 123)⟩,⟨(R u109 Z2424 109),(R (R (R Z5729 u39 39) u96 96) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z7500 u64 64) u128 128),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4638 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z5823 u39 39) u103 103),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3493,(R (R Z7748 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1034 88),(R Z4831 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1960,(R (R Z5560 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2805,(R (R Z6863 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z239 65),Z4230,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1266 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z5661 u96 96),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z2987,(R (R Z7155 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1422,Z5349,Z1422,Z1422⟩,⟨(R u113 Z2507 113),(R Z5751 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z7560 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z908,Z4682,Z908,Z908⟩,⟨Z1760,Z5445,Z1760,Z1760⟩,⟨Z2663,Z5842,Z2663,Z2663⟩,⟨Z3559,(R (R Z7790 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4856 u72 72) u96 96),Z1114,Z1114⟩,⟨Z2041,(R Z5598 u96 96),Z2041,Z2041⟩,⟨Z2852,Z6911,Z2852,Z2852⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4308,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1327,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2319 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u123 Z3031 123),(R (R Z7265 u44 44) u108 108),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4560 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1461 u96 96),(R Z5369 u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u49 Z2525 49),Z5774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R (R Z7614 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z943,Z4732,Z943,Z943⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨Z2679,Z5866,Z2679,Z2679⟩,⟨Z3618,(R (R Z7823 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3998 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R Z4875 u72 72),Z1146,Z1146⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5617 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2901 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4378 u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,(R (R Z5290 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2360 109),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u123 Z3050 123),(R (R Z7363 u44 44) u108 108),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4614,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u93 Z1592 93),(R (R Z5390 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z5799,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3427,(R (R Z7712 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z980,(R (R Z4788 u72 72) u96 96),Z980,Z980⟩,⟨Z1854,Z5490,Z1854,Z1854⟩,⟨Z2748,Z6745,Z2748,Z2748⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),(R (R Z4815 u72 72) u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1934,(R Z5535 u96 96),Z1934,Z1934⟩,⟨Z2780,Z6836,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z181 76),(R Z4048 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1200,(R (R Z5200 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2172,Z5643,Z2172,Z2172⟩,⟨Z2970,(R (R Z7100 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z452 65),(R Z4470 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u123 Z1402 123),Z5326,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5734 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4643 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,Z5426,Z1727,Z1727⟩,⟨Z2643,(R (R Z5827 u39 39) u103 103),Z2643,Z2643⟩,⟨Z3500,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1965,(R (R Z5564 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2820,(R (R Z6877 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z255 14),Z4246,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1286 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u123 Z2232 123),Z5667,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z2991,(R (R Z7169 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z524,(R Z4532 u96 96),Z524,Z524⟩,⟨Z1431,Z5354,Z1431,Z1431⟩,⟨(R u113 Z2511 113),Z5757,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,Z7582,Z3323,Z3323⟩⟩,⟨⟨Z924,Z4697,Z924,Z924⟩,⟨Z1765,(R Z5455 u96 96),Z1765,Z1765⟩,⟨Z2667,Z5846,Z2667,Z2667⟩,⟨Z3575,(R (R Z7798 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R (R Z4860 u39 39) u72 72) u103 103),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2045,(R Z5603 u96 96),Z2045,Z2045⟩,⟨(R (R Z2866 u24 24) u64 64),Z6948,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R Z4326 u96 96),Z300,Z300⟩,⟨(R Z1332 u30 30),(R Z5266 u96 96),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3035 123),(R (R Z7274 u44 44) u108 108),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z551,(R (R Z4589 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2530 49),Z5782,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R (R Z7622 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z953,(R Z4772 u72 72),Z953,Z953⟩,⟨Z1825,Z5477,Z1825,Z1825⟩,⟨(R u49 Z2688 49),Z5872,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3633,(R (R Z7841 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1167,Z1167⟩,⟨Z2083,Z5622,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨Z1357,Z5301,Z1357,Z1357⟩,⟨Z2382,(R Z5715 u96 96),Z2382,Z2382⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R Z7376 u64 64) u128 128),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4623 u39 39) u103 103),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R Z1604 u96 96),(R (R Z5395 u39 39) u103 103),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2579 49),Z5807,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z985,(R Z4792 u72 72),Z985,Z985⟩,⟨Z1863,Z5500,Z1863,Z1863⟩,⟨Z2757,Z6776,Z2757,Z2757⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1022 88),(R Z4822 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1943,(R (R Z5543 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2784,(R (R Z6847 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R u88 Z1240 88),Z5212,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2183 u108 108),Z5648,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,(R (R Z7127 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z476 14),Z4486,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u123 Z1406 123),Z5340,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5738 u96 96),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),(R (R Z7538 u64 64) u128 128),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4648 u39 39) u103 103),Z883,Z883⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨Z2648,(R (R Z5831 u39 39) u103 103),Z2648,Z2648⟩,⟨Z3512,(R (R Z7769 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z4842 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z5578,Z1969,Z1969⟩,⟨(R Z2834 u103 103),Z6890,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z263,Z4262,Z263,Z263⟩,⟨Z1304,Z5246,Z1304,Z1304⟩,⟨(R u45 Z2297 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2995,(R (R Z7208 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z533 u12 12),(R Z4536 u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1442 76),Z5359,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2515 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z7591,Z3331,Z3331⟩⟩,⟨⟨Z930,Z4702,Z930,Z930⟩,⟨Z1799,(R Z5460 u96 96),Z1799,Z1799⟩,⟨Z2671,Z5851,Z2671,Z2671⟩,⟨Z3589,(R (R Z7807 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1132 88),(R Z4865 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2049,(R Z5607 u96 96),Z2049,Z2049⟩,⟨Z2872,Z6956,Z2872,Z2872⟩⟩,⟨⟨Z308,Z4346,Z308,Z308⟩,⟨Z1342,Z5270,Z1342,Z1342⟩,⟨(R u45 Z2335 45),Z5691,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u123 Z3042 123),(R (R Z7313 u44 44) u108 108),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z564,Z4596,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5381,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,Z7692,Z3395,Z3395⟩⟩,⟨⟨Z959,(R (R (R Z4776 u39 39) u72 72) u103 103),Z959,Z959⟩,⟨Z1834,(R (R Z5481 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6720,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3642⟩⟩,⟨⟨⟨Z139,(R Z4021 u72 72),Z139,Z139⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z4885 u72 72),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u109 Z2116 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R (R Z7017 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4434,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1362,Z5310,Z1362,Z1362⟩,⟨(R u45 Z2394 45),(R Z5721 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u123 Z3082 123),(R (R Z7380 u44 44) u108 108),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z4628 u39 39) u103 103),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5400,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2602 113),Z5814,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R (R Z7729 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z991,(R Z4799 u72 72),Z991,Z991⟩,⟨(R Z1868 u108 108),Z5505,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,(R (R Z6799 u44 44) u108 108),Z2768,Z2768⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),(R (R Z4827 u72 72) u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1953,Z5554,Z1953,Z1953⟩,⟨Z2792,(R (R Z6856 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4222 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),Z5218,(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨Z2187,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2187,Z2187⟩,⟨Z2983,Z7149,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z489 76),Z4510,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,(R (R Z5344 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u49 Z2496 49),(R Z5746 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u123 Z3254 123),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z904,Z4660,Z904,Z904⟩,⟨Z1753,Z5438,Z1753,Z1753⟩,⟨Z2659,(R (R Z5835 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3525,(R (R Z7777 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1974,Z5589,Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z6904,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z270,Z4286,Z270,Z270⟩,⟨Z1317,Z5255,Z1317,Z1317⟩,⟨(R u109 Z2313 109),Z5678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u123 Z3026 123),(R (R Z7220 u44 44) u108 108),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4550 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1453 76),(R Z5364 u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2519 113),Z5769,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z7606,Z3339,Z3339⟩⟩,⟨⟨Z934,Z4714,Z934,Z934⟩,⟨(R Z1814 u103 103),Z5464,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,Z5861,Z2675,Z2675⟩,⟨Z3614,(R (R Z7818 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1136 88),(R Z4869 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2067,Z5612,Z2067,Z2067⟩,⟨(R u88 Z2879 88),Z6984,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z326 u39 39),Z4358,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1348,(R (R Z5286 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5701,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u123 Z3046 123),Z7353,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4604,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),Z5386,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3413,(R (R Z7705 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z968,(R Z4783 u72 72),Z968,Z968⟩,⟨Z1847,(R (R Z5485 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2734,Z6734,Z2734,Z2734⟩,Z3651⟩⟩,⟨⟨⟨Z160,(R Z4030 u72 72),Z160,Z160⟩,⟨(R u88 Z1179 88),(R Z4901 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2136,(R (R Z5630 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2953,(R (R Z7030 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),Z4446,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1383 u31 31) u59 59),(R Z5316 u96 96),(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,⟨(R u109 Z2411 109),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3158,(R (R Z7494 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4632 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5409,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z5819 u39 39) u103 103),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3465,(R (R Z7740 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z998,(R Z4803 u72 72),Z998,Z998⟩,⟨(R Z1894 u39 39),Z5511,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2772,Z6810,Z2772,Z2772⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R Z4811 u72 72),Z1009,Z1009⟩,⟨Z1924,(R Z5532 u96 96),Z1924,Z1924⟩,⟨Z2777,Z6830,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z175 76),(R Z4042 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1186,(R Z5197 u96 96),Z1186,Z1186⟩,⟨Z2161,Z5638,Z2161,Z2161⟩,⟨Z2964,Z7082,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z441 65),Z4458,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u123 Z1395 123),Z5323,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2435,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2435,Z2435⟩,⟨Z3202,(R (R Z7515 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4639 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R (R Z7749 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,(R Z4835 u72 72),Z1039,Z1039⟩,⟨Z1961,(R (R Z5561 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2815,(R (R Z6866 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z244 u77 77),Z4232,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1267 29),Z5233,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u123 Z2229 123),(R Z5662 u96 96),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z2988,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z505,(R Z4526 u96 96),Z505,Z505⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u113 Z2508 113),(R Z5752 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7565 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨Z1761,(R (R Z5446 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2664,Z5843,Z2664,Z2664⟩,⟨Z3564,(R (R Z7793 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R Z4857 u72 72) u96 96),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2042,(R Z5599 u96 96),Z2042,Z2042⟩,⟨(R Z2863 u24 24),Z6912,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4310,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1328 u30 30),(R Z5261 u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u123 Z3032 123),(R (R Z7271 u64 64) u128 128),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u76 Z546 76),Z4565,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),(R Z5371 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),Z5775,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z944,(R Z4768 u72 72),Z944,Z944⟩,⟨Z1821,(R (R Z5473 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2680,Z5867,Z2680,Z2680⟩,⟨Z3619,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4002 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1148,Z1148⟩,⟨(R (R Z2079 u72 72) u103 103),Z5618,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2913 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4390 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,(R (R Z5291 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2361 109),(R Z5710 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u123 Z3051 123),Z7364,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4616,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5391 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2574,Z5800,Z2574,Z2574⟩,⟨Z3428,(R (R Z7713 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z981,(R Z4789 u72 72),Z981,Z981⟩,⟨Z1856,Z5491,Z1856,Z1856⟩,⟨Z2749,(R (R Z6747 u64 64) u128 128),Z2749,Z2749⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),(R Z4816 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1936,(R Z5537 u96 96),Z1936,Z1936⟩,⟨Z2781,(R (R Z6838 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z182 76),Z4190,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1228 88),Z5205,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2179,Z5644,Z2179,Z2179⟩,⟨Z2972,Z7101,Z2972,Z2972⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4482 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1403,(R (R Z5332 u39 39) u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5735 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7524 u44 44) u108 108),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4644 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5430,Z1735,Z1735⟩,⟨Z2645,(R (R Z5828 u39 39) u103 103),Z2645,Z2645⟩,⟨Z3503,(R (R Z7758 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),(R Z4839 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1966,(R (R Z5565 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2822,(R (R Z6880 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u14 Z258 14),Z4248,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1287 93),Z5240,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z5668,Z2233,Z2233⟩,⟨Z2992,(R (R Z7171 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z525,(R Z4533 u96 96),Z525,Z525⟩,⟨(R Z1437 u12 12),(R (R Z5355 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2512 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4699,Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R (R Z5456 u39 39) u96 96) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2668,Z5847,Z2668,Z2668⟩,⟨Z3581,(R (R Z7799 u44 44) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1122 88),(R Z4861 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2046,(R Z5604 u96 96),Z2046,Z2046⟩,⟨Z2867,Z6949,Z2867,Z2867⟩⟩,⟨⟨Z302,(R (R Z4338 u39 39) u103 103),Z302,Z302⟩,⟨Z1335,(R Z5267 u96 96),Z1335,Z1335⟩,⟨(R u45 Z2331 45),Z5688,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u123 Z3037 123),(R (R Z7275 u44 44) u108 108),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z554,(R (R Z4590 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1486 93),Z5376,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2531 49),Z5784,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3388,(R (R Z7629 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z954,(R (R Z4773 u72 72) u96 96),Z954,Z954⟩,⟨Z1828,Z5478,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6714,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R (R Z4880 u39 39) u72 72) u103 103),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u45 Z2084 45),Z5623,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z7009 u44 44) u108 108),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z357,Z4422,Z357,Z357⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨(R u45 Z2383 45),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7377 u44 44) u108 108),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R (R Z3075 u44 44) u59 59) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4624 u39 39) u103 103),Z724,Z724⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R Z5396 u39 39) u103 103),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2587 49),Z5808,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3455,Z7720,Z3455,Z3455⟩⟩,⟨⟨Z986,(R Z4796 u72 72),Z986,Z986⟩,⟨(R Z1865 u108 108),Z5501,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2762,Z6793,Z2762,Z2762⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z4824 u72 72),Z1025,Z1025⟩,⟨Z1946,Z5544,Z1946,Z1946⟩,⟨Z2785,(R (R Z6849 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),Z5213,(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R Z2184 u108 108),Z5649,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,(R (R Z7130 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z478 14),Z4496,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1407,(R Z5341 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R Z5743 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),(R (R Z7539 u44 44) u108 108),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z894,Z4652,Z894,Z894⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨Z2649,(R (R Z5832 u39 39) u103 103),Z2649,Z2649⟩,⟨Z3517,Z7773,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4846 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R Z2836 u103 103),(R (R Z6894 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z264 14),Z4264,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1307,(R Z5247 u96 96),Z1307,Z1307⟩,⟨(R u45 Z2302 45),Z5673,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2996,Z7210,Z2996,Z2996⟩⟩,⟨⟨(R Z534 u12 12),(R Z4538 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1447 76),Z5361,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2516 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R (R Z7598 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z931,Z4703,Z931,Z931⟩,⟨Z1800,(R Z5461 u96 96),Z1800,Z1800⟩,⟨Z2672,Z5852,Z2672,Z2672⟩,⟨Z3591,(R (R Z7811 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1133 88),(R Z4866 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩,⟨(R u88 Z2873 88),(R (R Z6958 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z314,Z4350,Z314,Z314⟩,⟨Z1343,(R (R Z5277 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5698,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u123 Z3043 123),(R (R Z7325 u44 44) u108 108),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4601,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5382 u39 39) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2551 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,(R (R Z7696 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z960,(R Z4777 u72 72),Z960,Z960⟩,⟨Z1837,(R (R Z5482 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4022 u72 72),Z141,Z141⟩,⟨(R u88 Z1175 88),(R Z4886 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2121 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2947,(R (R Z7019 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4438 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1368,Z5311,Z1368,Z1368⟩,⟨(R u45 Z2395 45),(R Z5722 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u123 Z3087 123),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4629 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5401,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z5815,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3462,(R (R Z7731 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z992,(R Z4800 u72 72),Z992,Z992⟩,⟨(R Z1869 u108 108),Z5507,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,Z6800,Z2769,Z2769⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z4828 u72 72),Z1031,Z1031⟩,⟨Z1954,Z5556,Z1954,Z1954⟩,⟨Z2794,Z6857,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4223 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),Z5221,(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R Z2188 u108 108),(R Z5656 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,(R (R Z7151 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z495,(R (R (R Z4521 u39 39) u96 96) u103 103),Z495,Z495⟩,⟨Z1417,Z5345,Z1417,Z1417⟩,⟨(R u49 Z2502 49),(R Z5748 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u123 Z3255 123),Z7552,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z905,Z4662,Z905,Z905⟩,⟨Z1755,Z5439,Z1755,Z1755⟩,⟨Z2660,(R (R Z5836 u39 39) u103 103),Z2660,Z2660⟩,⟨Z3528,(R (R Z7778 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z1091,Z1091⟩,⟨Z1975,(R (R Z5590 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2840,Z6906,Z2840,Z2840⟩⟩,⟨⟨Z283,Z4292,Z283,Z283⟩,⟨Z1321,Z5257,Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z5679,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u123 Z3028 123),(R (R Z7241 u44 44) u108 108),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4557 u39 39) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1454,(R (R (R Z5365 u39 39) u96 96) u103 103),Z1454,Z1454⟩,⟨(R u113 Z2521 113),Z5770,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R (R Z7611 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨Z1815,(R (R Z5465 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2676,Z5863,Z2676,Z2676⟩,⟨Z3615,(R (R Z7819 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),(R Z4871 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2068,Z5613,Z2068,Z2068⟩,⟨(R u88 Z2882 88),(R (R Z6985 u44 44) u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z340,Z4362,Z340,Z340⟩,⟨Z1350,(R (R Z5287 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2356 109),Z5703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u123 Z3047 123),Z7354,(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4606,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5387,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2555 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,Z7706,Z3417,Z3417⟩⟩,⟨⟨Z969,(R Z4784 u72 72),Z969,Z969⟩,⟨Z1848,(R (R Z5486 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2736,Z6735,Z2736,Z2736⟩,Z3656⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4032 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1180 88),(R Z4902 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2145,(R (R Z5631 u39 39) u103 103),Z2145,Z2145⟩,⟨Z2958,(R (R Z7033 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),Z4449,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1385 u31 31) u59 59),Z5317,(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,⟨(R u109 Z2412 109),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z7495,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4634 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R (R Z7741 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z999,(R (R (R Z4805 u39 39) u72 72) u103 103),Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z5513 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R (R Z6811 u44 44) u108 108),Z2773,Z2773⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),(R Z4812 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1930,(R Z5533 u96 96),Z1930,Z1930⟩,⟨Z2778,Z6831,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z176 76),(R Z4044 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1190,Z5198,Z1190,Z1190⟩,⟨Z2170,Z5639,Z2170,Z2170⟩,⟨Z2965,Z7089,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5324,Z1400,Z1400⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z5731 u39 39) u96 96) u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7516,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4640 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5420 u96 96),Z1712,Z1712⟩,⟨Z2628,(R (R Z5825 u39 39) u103 103),Z2628,Z2628⟩,⟨Z3496,(R (R Z7750 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R Z4836 u72 72),Z1042,Z1042⟩,⟨Z1962,(R (R Z5562 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2817,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨Z1278,Z5237,Z1278,Z1278⟩,⟨Z2230,(R (R Z5664 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2989,(R (R Z7162 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u78 78),(R Z4528 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1426,(R Z5352 u96 96),Z1426,Z1426⟩,⟨(R u113 Z2509 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z7580,Z3320,Z3320⟩⟩,⟨⟨Z922,Z4688,Z922,Z922⟩,⟨Z1762,Z5449,Z1762,Z1762⟩,⟨Z2665,Z5844,Z2665,Z2665⟩,⟨Z3566,(R (R Z7795 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z4858 u72 72) u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2043,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2043,Z2043⟩,⟨(R (R Z2864 u24 24) u64 64),Z6913,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4318,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1329 u30 30),(R Z5264 u96 96),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5684 u39 39) u103 103),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R u123 Z3033 123),(R (R Z7272 u44 44) u108 108),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R u76 Z547 76),Z4567,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R Z5372 u96 96),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u49 Z2527 49),Z5777,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩,⟨⟨Z945,(R Z4769 u72 72),Z945,Z945⟩,⟨Z1822,Z5474,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z5868,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4006 u72 72) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1160,Z1160⟩,⟨(R (R Z2080 u72 72) u103 103),Z5620,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6998,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4394,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,Z5295,Z1355,Z1355⟩,⟨(R u109 Z2363 109),(R Z5712 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,(R (R Z7370 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4620,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u93 Z1594 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,Z5801,Z2575,Z2575⟩,⟨Z3451,(R (R Z7714 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z983,(R Z4790 u72 72),Z983,Z983⟩,⟨Z1857,Z5494,Z1857,Z1857⟩,⟨Z2750,(R (R Z6757 u44 44) u108 108),Z2750,Z2750⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1018,Z1018⟩,⟨Z1937,(R Z5540 u96 96),Z1937,Z1937⟩,⟨Z2782,(R (R Z6841 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z187 76),Z4194,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u88 Z1231 88),Z5207,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2180,Z5645,Z2180,Z2180⟩,⟨Z2973,Z7120,Z2973,Z2973⟩⟩,⟨⟨Z459,(R (R Z4483 u39 39) u103 103),Z459,Z459⟩,⟨(R u123 Z1404 123),Z5335,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u80 Z2470 80),(R Z5736 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3209 u125 125),(R (R Z7530 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4646 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5431,Z1736,Z1736⟩,⟨Z2646,(R (R Z5829 u39 39) u103 103),Z2646,Z2646⟩,⟨Z3505,(R (R Z7762 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R Z4840 u72 72),Z1065,Z1065⟩,⟨Z1967,Z5567,Z1967,Z1967⟩,⟨Z2828,(R (R Z6882 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z261 14),Z4252,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),Z5244,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u123 Z2235 123),Z5670,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z2993,(R (R Z7181 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨Z530,(R Z4534 u96 96),Z530,Z530⟩,⟨(R Z1439 u12 12),Z5356,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2513 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,(R (R Z7587 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z927,Z4700,Z927,Z927⟩,⟨Z1789,(R Z5457 u96 96),Z1789,Z1789⟩,⟨Z2669,Z5848,Z2669,Z2669⟩,⟨Z3582,(R (R Z7800 u44 44) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),(R Z4863 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2047,(R Z5605 u96 96),Z2047,Z2047⟩,⟨Z2869,(R (R Z6952 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z305,(R (R Z4339 u39 39) u103 103),Z305,Z305⟩,⟨Z1337,Z5268,Z1337,Z1337⟩,⟨(R u45 Z2332 45),Z5689,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u123 Z3038 123),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z556,(R (R Z4591 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1489 93),Z5378,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2532 49),Z5785,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3392,Z7689,Z3392,Z3392⟩⟩,⟨⟨Z955,(R Z4774 u72 72),Z955,Z955⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6717,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R (R Z4881 u39 39) u72 72) u103 103),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u109 Z2110 109),Z5624,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R (R Z7015 u64 64) u128 128),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z360,(R Z4426 u96 96),Z360,Z360⟩,⟨Z1359,Z5308,Z1359,Z1359⟩,⟨(R u45 Z2385 45),(R Z5718 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z7378 u44 44) u108 108),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z4626 u39 39) u103 103),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5398,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2588 49),Z5809,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,(R (R Z7722 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z988,(R Z4797 u72 72),Z988,Z988⟩,⟨(R Z1866 u108 108),Z5502,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2763,Z6795,Z2763,Z2763⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),(R Z4825 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1948,Z5547,Z1948,Z1948⟩,⟨Z2786,Z6853,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z200 1),(R Z4210 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5214 u39 39) u103 103),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R Z2185 u108 108),Z5651,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,(R (R Z7138 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),Z4502,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨(R u49 Z2492 49),(R Z5744 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z7546 u44 44) u108 108),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z900,Z4654,Z900,Z900⟩,⟨Z1751,(R (R Z5435 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2651,(R (R Z5833 u39 39) u103 103),Z2651,Z2651⟩,⟨Z3521,(R (R Z7775 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4847 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R Z2837 u103 103),Z6898,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u14 Z265 14),Z4266,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1309,(R (R Z5250 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u45 Z2303 45),Z5675,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2997,(R (R Z7214 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z536 u12 12),(R Z4542 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1448,Z5362,Z1448,Z1448⟩,⟨(R u113 Z2517 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z7599,Z3335,Z3335⟩⟩,⟨⟨Z932,Z4705,Z932,Z932⟩,⟨(R Z1812 u103 103),(R Z5462 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2673,Z5853,Z2673,Z2673⟩,⟨Z3595,(R (R Z7814 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1134 88),(R Z4867 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2051 u39 39),(R (R Z5609 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2876 88),(R (R Z6964 u44 44) u108 108),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z317,Z4352,Z317,Z317⟩,⟨Z1344,Z5284,Z1344,Z1344⟩,⟨(R u45 Z2337 45),Z5699,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u123 Z3044 123),(R (R Z7346 u44 44) u108 108),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4602,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),Z5383,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R (R Z7698 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z962,(R Z4781 u72 72),Z962,Z962⟩,⟨(R Z1840 u44 44),(R (R Z5483 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2726 113),Z6725,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3647⟩⟩,⟨⟨⟨Z147,(R Z4024 u72 72),Z147,Z147⟩,⟨(R u88 Z1177 88),(R Z4887 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2122 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2950,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4439 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,Z5312,Z1374,Z1374⟩,⟨(R u45 Z2398 45),(R Z5723 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3093,(R (R Z7396 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4630 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5403,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R (R Z7734 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z993,(R Z4801 u72 72),Z993,Z993⟩,⟨(R Z1870 u108 108),Z5508,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,(R (R Z6805 u64 64) u128 128),Z2770,Z2770⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1032 88),(R Z4829 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1956,Z5558,Z1956,Z1956⟩,⟨Z2796,Z6860,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4224 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5222,Z1254,Z1254⟩,⟨Z2189,(R Z5658 u96 96),Z2189,Z2189⟩,⟨Z2985,(R (R Z7152 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1418,Z5347,Z1418,Z1418⟩,⟨(R u49 Z2505 49),(R Z5749 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7554,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z906,Z4666,Z906,Z906⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨Z2661,(R (R Z5837 u39 39) u103 103),Z2661,Z2661⟩,⟨Z3531,(R (R Z7779 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z4852 u72 72) u96 96),Z1095,Z1095⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨Z2841,Z6907,Z2841,Z2841⟩⟩,⟨⟨Z292,Z4296,Z292,Z292⟩,⟨Z1322,(R Z5258 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2315 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u123 Z3029 123),(R (R Z7250 u44 44) u108 108),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4558 u39 39) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1455 76),(R Z5366 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2522,Z5772,Z2522,Z2522⟩,⟨Z3352,(R (R Z7612 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨(R Z1817 u103 103),Z5469,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2677,Z5864,Z2677,Z2677⟩,⟨Z3616,(R (R Z7820 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,(R Z4873 u72 72),Z1138,Z1138⟩,⟨Z2070,Z5615,Z2070,Z2070⟩,⟨(R u88 Z2885 88),Z6987,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z343,Z4368,Z343,Z343⟩,⟨Z1351,(R (R Z5288 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2357 109),Z5705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u123 Z3048 123),Z7356,(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4608,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),Z5388,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3422,Z7707,Z3422,Z3422⟩⟩,⟨⟨Z970,(R Z4786 u72 72),Z970,Z970⟩,⟨Z1850,(R (R Z5487 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2743,Z6737,Z2743,Z2743⟩,Z3661⟩⟩,⟨⟨⟨Z164,(R Z4034 u72 72),Z164,Z164⟩,⟨(R u88 Z1181 88),(R Z4903 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2156,Z5633,Z2156,Z2156⟩,⟨Z2959,(R (R Z7035 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),Z4450,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,Z5318,Z1388,Z1388⟩,⟨(R u109 Z2420 109),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z7496,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R Z4635 u39 39) u103 103),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5411,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,Z7745,Z3488,Z3488⟩⟩,⟨⟨Z1003,(R Z4806 u72 72),Z1003,Z1003⟩,⟨(R u109 Z1906 109),Z5516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6812,Z2774,Z2774⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32129 ok32129)
