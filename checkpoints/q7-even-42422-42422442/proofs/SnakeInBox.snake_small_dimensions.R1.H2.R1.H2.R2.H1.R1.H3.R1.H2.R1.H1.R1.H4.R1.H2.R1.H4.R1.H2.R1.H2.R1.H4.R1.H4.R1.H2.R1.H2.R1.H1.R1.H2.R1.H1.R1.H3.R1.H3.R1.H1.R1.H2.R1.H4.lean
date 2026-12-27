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
private def s22465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139535339566) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 1135012667535818816) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 140750642249760) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206716105719864)) (node (node (lf 1207006484530044932) (lf 138551552344148) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 516157) (lf 1130533258775068692) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1153049059096592422) (lf 778271) (lf 778271)) (lf 3457325)) (node (node (lf 253979) (lf 109964048269376) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 1130534361507938372) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 9076870070726705397868) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 3825606665) (lf 810742496564248620) (lf 3825606665) (lf 3825606665)) (node (lf 1053954476615417994) (lf 1153022668803866632) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 131957436235950) (lf 12885450816))) (node (node (node (lf 1597587) (lf 864791194952532022) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 138546787287118) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761481) (lf 140753863868448) (lf 1761481) (lf 1761481)) (lf 9335178535360133824700)) (node (node (lf 86871016292486) (lf 10603839518) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466539) (lf 138004279394336) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 1099005860212703280) (lf 17248821469) (lf 17248821469)) (lf 3440955)) (node (node (lf 999903581552427150) (lf 13690896460) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 140754334384208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1080992019110461640) (lf 3244397)) (node (node (lf 59926672416781) (lf 7084369475098456277038) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 7674584201973245181964) (lf 130306155323533) (lf 130306155323533)) (lf 141303419363565) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 1135012667535679552) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508503) (lf 1130534357481406472) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 8560118002699601379364) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 1220741) (lf 131952938975276) (lf 1220741) (lf 1220741)) (node (lf 1548461) (lf 1130504672680280102) (lf 1548461) (lf 1548461)) (node (lf 1892515) (lf 9076897063737167347768) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 140753998102555) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3539321)) (node (node (lf 61026184060967) (lf 8855446057362144362542) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 936826793187737614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443662515) (lf 878300893987373086))) (node (node (node (lf 10134610055) (lf 1080976068271767619) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 1130538755796418572) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 9076897052742051069988) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 14429905047) (lf 112162266251316) (lf 14429905047) (lf 14429905047)) (node (lf 12953575583) (lf 138004682096688) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9076870049835984470086) (lf 16443580645) (lf 16443580645)) (lf 3211601)) (node (node (lf 3288653861) (lf 8855247890182446678046) (lf 3288653861) (lf 3288653861)) (node (lf 13490512009) (lf 747672308155727880) (lf 13490512009) (lf 13490512009)) (lf 9298226494919463764140) (lf 3539327)) (node (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 747687700647411744) (lf 132505178579145) (lf 132505178579145)) (lf 974935) (lf 1134993975838007326)))) (node (node (node (node (lf 1106053) (lf 95663149309998) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 8855355999663247949896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 140750776483872) (lf 65426781003847) (lf 65426781003847)) (lf 2056427)) (node (node (lf 13758472325) (lf 1135024762163740739) (lf 13758472325) (lf 13758472325)) (node (lf 516147) (lf 137998776008726) (lf 516147) (lf 516147)) (node (lf 123160269340830) (lf 9076897053841562697766) (lf 123160269340830) (lf 123160269340830)) (lf 3195187)) (node (node (lf 14765490324) (lf 117660629778496) (lf 14765490324) (lf 14765490324)) (node (lf 581699) (lf 1130517868967493702) (lf 581699) (lf 581699)) (lf 16577847527) (lf 3473761)) (node (node (lf 10920940896786848202788) (lf 864785692092792876) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 59928551710789) (lf 1153030365385375752) (lf 59928551710789) (lf 59928551710789)) (lf 62129856946257) (lf 13422362691))) (node (node (node (lf 1409359877) (lf 107214598209590) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 1130480481410842632) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 7674593222366639472676) (lf 761939) (lf 761939)) (lf 210014103650366)) (node (node (lf 783713206178758790) (lf 131951999451166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575925) (lf 138005219033120) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1108016358136594480) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 319523) (lf 138552156323916) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 1130538761970434152) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131957033582792) (lf 3244399)) (node (node (lf 90673421238059478307651596) (lf 7527172397661583638574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 78068547059726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419363537) (lf 15033172035))) (node (node (node (lf 13221798021) (lf 109964249645128) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 1130481581190922252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 7674737337554715590692) (lf 2056415) (lf 2056415)) (lf 3482023)) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1130531060959739942) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 8560226106682844512324) (lf 1990851) (lf 1990851)) (lf 3457353)) (node (node (lf 1026919682161262724) (lf 7084324430306089467934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 738665108095631368) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725) (lf 3391869)) (node (node (lf 91276186993368266130636814) (lf 8264961099116549947444) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434573) (lf 9076861011850404134926) (lf 62127843434573) (lf 62127843434573)) (lf 8389566517) (lf 864780749256523806))) (node (node (node (lf 13355901063) (lf 1135019269370642508) (lf 13355901063) (lf 13355901063)) (node (lf 4362543159) (lf 1130504671069667342) (lf 4362543159) (lf 4362543159)) (node (lf 1810637) (lf 891803990382477350) (lf 1810637) (lf 1810637)) (lf 3440927)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 1130511270958104632) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8707908152260916215888) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 3825606695) (lf 864777995511398430) (lf 3825606695) (lf 3825606695)) (node (lf 15638012101) (lf 9002758780282980319240) (lf 15638012101) (lf 15638012101)) (lf 7584210991) (lf 11544059948)) (node (node (lf 62126769446959) (lf 8265006136212335362102) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430988) (lf 1044925280483049504) (lf 131956429430988) (lf 131956429430988)) (lf 135805928259798) (lf 864785697394393132)))) (node (node (node (node (lf 1138823) (lf 864790095440904244) (lf 1138823) (lf 1138823)) (node (lf 64325255864341) (lf 8855446071655795523656) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 140751447654432) (lf 14430134471) (lf 14430134471)) (lf 1711436585662906428)) (node (node (lf 43432789794827) (lf 1135039060579942512) (lf 43432789794827) (lf 43432789794827)) (node (lf 11584834534455200006170) (lf 1130531059885998102) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348640) (lf 1044936275599491120) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424565)) (node (node (lf 18144022421519) (lf 112163608428616) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630403) (lf 1130537660177088582) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3162467)) (node (node (lf 11611234443) (lf 8855337969871575646252) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1153035862943596552) (lf 59928551661581) (lf 59928551661581)) (lf 62129856716849) (lf 13691805772))) (node (node (node (lf 4630618117) (lf 918839888039215168) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 1130494775062216712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 1153012775078117412) (lf 778315) (lf 778315)) (lf 141304224555201)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 137999715532836) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 7305793459875714990136) (lf 1892581) (lf 1892581)) (lf 3506497)) (node (node (lf 1368227) (lf 16107044942) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 1130538762238869612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726091) (lf 3375473)) (node (node (lf 130303739076749) (lf 9298059828740921819182) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 1107963581577822222) (lf 44535523106831) (lf 44535523106831)) (lf 141303419314385) (lf 16107724912))) (node (node (node (lf 4764803079) (lf 1080973874818842696) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 137998104920076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967398977738) (lf 8781587017975575740452) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3227913)) (node (node (lf 10256777044238822162438) (lf 11677630510) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 1130538757541249062) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 1153049061109858372) (lf 7315726437) (lf 7315726437)) (lf 3457357)) (node (node (lf 88859811120685952352403462) (lf 6715398556030482104350) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 140746615422984) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091565) (lf 3506557)) (node (node (lf 131403384938639) (lf 8265006135112823734324) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 1107966880112705556) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980596) (lf 918821190502998046))) (node (node (node (lf 109960357789828) (lf 131954482479182) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362543157) (lf 1130531059349127182) (lf 4362543157) (lf 4362543157)) (node (lf 6510338127) (lf 1107976775717486630) (lf 6510338127) (lf 6510338127)) (lf 3244321)) (node (node (lf 12416376969) (lf 109963377180726) (lf 12416376969) (lf 12416376969)) (node (lf 11806208975238779568176) (lf 1130533261190987832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 8781713142954398154832) (lf 15369543845) (lf 15369543845)) (lf 3408215)) (node (node (lf 7046897703) (lf 7896125284738862252062) (lf 7046897703) (lf 7046897703)) (node (lf 14027399305) (lf 936823494652854280) (lf 14027399305) (lf 14027399305)) (lf 7449927759) (lf 11677491246)) (node (node (lf 7583834161) (lf 8855337975369133785142) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 1107976775717404704) (lf 5839167571) (lf 5839167571)) (lf 1112522164304265398) (lf 107213927071788)))) (node (node (node (node (lf 1204363) (lf 963869282075697204) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337364) (lf 8855401037858544992332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 140753326932000) (lf 14430036119) (lf 14430036119)) (lf 141304224719037)) (node (node (lf 9961593105864873598982) (lf 100066161770526) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2056381) (lf 16844718112) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 1044949469739221040) (lf 15101321425) (lf 15101321425)) (lf 3424567)) (node (node (lf 104464276177038) (lf 123158724870216) (lf 104464276177038) (lf 104464276177038)) (node (lf 46734412128261) (lf 1130533262801600592) (lf 46734412128261) (lf 46734412128261)) (lf 7584161865) (lf 3342691)) (node (node (lf 1417261) (lf 1008900880974118956) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9076870015751124008968) (lf 114912724082829) (lf 114912724082829)) (lf 62129454063665) (lf 1597518))) (node (node (node (lf 10000343173) (lf 105558753960000) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 1130512367248523272) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 1071946878650023972) (lf 614427) (lf 614427)) (lf 141304157438144)) (node (node (lf 1243022085866012676) (lf 11543363628) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1581245) (lf 1130533259848810532) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 8560226100085774745656) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 3557138469) (lf 16107044948) (lf 3557138469) (lf 3557138469)) (node (lf 963880284776317062) (lf 140754334629998) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727060930637) (lf 3375481)) (node (node (lf 1062952877763674252) (lf 963865983540903982) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 8781388847497343172622) (lf 61028197523471) (lf 61028197523471)) (lf 1153054011597586640) (lf 774708756708950046))) (node (node (node (lf 9597689991) (lf 112163272949836) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 1130531059214909452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 9003056033251550101540) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 12282224791) (lf 138550143057966) (lf 12282224791) (lf 12282224791)) (node (lf 516143) (lf 138001997414448) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1153035867104346182) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 1035927981531652258) (lf 9297942726354516951070) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399367) (lf 7674584199774221926408) (lf 14027399367) (lf 14027399367)) (lf 9298240007368016167116) (lf 3408255)) (node (node (lf 1071961176664260750) (lf 8855337974269622157364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644407632502292552) (lf 7674584207470803320854) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2023543) (lf 963857187447791646))) (node (node (node (lf 13624254603) (lf 117660831105108) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 140754333843470) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 8707800042780114944038) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 1220745) (lf 117659958689846) (lf 1220745) (lf 1220745)) (node (lf 11806208974138999439392) (lf 1130512371275055172) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7986864231) (lf 9076870055333542608976) (lf 7986864231) (lf 7986864231)) (lf 3359067)) (node (node (lf 7046832165) (lf 1134993975838146590) (lf 7046832165) (lf 7046832165)) (node (lf 5302231115) (lf 7231952413996934955016) (lf 5302231115) (lf 5302231115)) (lf 132507192058031) (lf 13087703092)) (node (node (lf 3557187603) (lf 918839882737614912) (lf 3557187603) (lf 3557187603)) (node (lf 1089988771729391762) (lf 1044936275599491104) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852597305) (lf 810743601377476654))))) (node (node (node (node (node (lf 90117) (lf 918829992434565166) (lf 90117) (lf 90117)) (node (lf 16308936883) (lf 9298239982621621616704) (lf 16308936883) (lf 16308936883)) (node (lf 12544308434414017740820) (lf 936857579513495584) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 206715971502136)) (node (node (lf 11610988683) (lf 1080981565829988419) (lf 11610988683) (lf 11610988683)) (node (lf 499763) (lf 140754333892628) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 9076861025044543668262) (lf 15101321431) (lf 15101321431)) (lf 3457327)) (node (node (lf 221203) (lf 112163071557696) (lf 221203) (lf 221203)) (node (lf 140750441922744) (lf 1130537660042870852) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577798375) (lf 1153056760375722092) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 7046897713) (lf 7084369473998944649260) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 131407344877742) (lf 13087801408))) (node (node (node (lf 7158066364012550996100) (lf 878307492667850806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 1135030259721961556) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843401) (lf 140753998102560) (lf 1843401) (lf 1843401)) (lf 210014640652382)) (node (node (lf 95667109314694) (lf 10603888670) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 138004547862560) (lf 2056371) (lf 2056371)) (node (lf 141302345474257) (lf 140753058463792) (lf 141302345474257) (lf 141302345474257)) (lf 3473723)) (node (node (lf 53330676293663) (lf 117661435084876) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026932878649893058) (lf 1130533264412213352) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131957033582820) (lf 3309933)) (node (node (lf 59926403915789) (lf 7379517380278345973806) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 936825693676109836) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107217) (lf 14362001475))) (node (node (node (lf 13221601413) (lf 1135014321366990912) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 1130537656016338952) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 9002839860469435924516) (lf 2056413) (lf 2056413)) (lf 3326211)) (node (node (lf 1482901) (lf 138550008840236) (lf 1482901) (lf 1482901)) (node (lf 16980091053) (lf 1130511269750145062) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1153055657374416952) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 810742502000967812) (lf 131956428636256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 140754334695542) (lf 44535120453701) (lf 44535120453701)) (lf 110016382146554406048989228) (lf 3187075)) (node (node (lf 61026184060943) (lf 9298239972726016966702) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1071934784022118414) (lf 1712209) (lf 1712209)) (lf 16577880275) (lf 819744752982736926))) (node (node (node (lf 11208351879) (lf 1080976073842098252) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558581) (lf 140754333827084) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1153055656032239652) (lf 16980386013) (lf 16980386013)) (lf 3211543)) (node (node (lf 100615985488019) (lf 12080234548) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 138005084799024) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 9076897071433748742214) (lf 15638241477) (lf 15638241477)) (lf 3244369)) (node (node (lf 3825524773) (lf 7084369466302363254814) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 6789149491433807593480) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007367613317292) (lf 10940039198)) (node (node (lf 62125695688749) (lf 7527136373262611120182) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 90163174998048) (lf 132506252353741) (lf 132506252353741)) (lf 974903) (lf 810742501865848876)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1080973869248528456) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1044949469739221024) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 13758734477) (lf 1135024766928781398) (lf 13758734477) (lf 13758734477)) (node (lf 516139) (lf 1130504671606538262) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1153055656166457382) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 14765490316) (lf 123158187999296) (lf 14765490316) (lf 14765490316)) (node (lf 614467) (lf 1130531063107223622) (lf 614467) (lf 614467)) (lf 16040911047) (lf 3490145)) (node (node (lf 1400875) (lf 7527172396562072010796) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 8560226073697495678984) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946225) (lf 13423370312))) (node (node (node (lf 4630585349) (lf 963877534855512118) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025301) (lf 1130481580922486792) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 8560036937906308562980) (lf 761931) (lf 761931)) (lf 1720439936224313406)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 17180131355) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 140753461166128) (lf 876647) (lf 876647)) (lf 3408193)) (node (node (lf 352291) (lf 688206) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 140754334580840) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131957033566408) (lf 3285391)) (node (node (lf 90673421238057828838834188) (lf 900815588220796974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 891790796242812942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419347177) (lf 15033983072))) (node (node (node (lf 1105927) (lf 109964249694280) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 1130484879725854732) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 8781541981979301953572) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 47830836371463) (lf 109962840309806) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362592303) (lf 1130533259983028262) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 8707800059272789360708) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 8412526040113556504708) (lf 774706002561171486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 828737101985218568) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091621) (lf 3416479)) (node (node (lf 91277957943850287122169894) (lf 7527136372163099492404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 1153052356020912142) (lf 53331750412361) (lf 53331750412361)) (lf 7852433461) (lf 878307491057238046))) (node (node (node (lf 13356032135) (lf 13086916686) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 1130511268139532302) (lf 4362543159) (lf 4362543159)) (node (lf 2072797) (lf 936839987327270950) (lf 2072797) (lf 2072797)) (lf 3473695)) (node (node (lf 118209782210711) (lf 131953475846196) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 1130512370469748792) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 8781695128555888640080) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 3288653833) (lf 7896071241543333707806) (lf 3288653833) (lf 3288653833)) (node (lf 13490495625) (lf 9076545756577952743432) (lf 13490495625) (lf 13490495625)) (lf 62129856700463) (lf 11543273516)) (node (node (lf 4362477613) (lf 9298023804341949300790) (lf 4362477613) (lf 4362477613)) (node (lf 131956429430984) (lf 1107975676205760544) (lf 131956429430984) (lf 131956429430984)) (lf 135805928259766) (lf 878307491996762156)))) (node (node (node (node (lf 1204359) (lf 900827139937992756) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 9298167929425630068808) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038151) (lf 1099005860212703264) (lf 14967038151) (lf 14967038151)) (lf 1711436585126035516)) (node (node (lf 43432789794823) (lf 94568603549726) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564861) (lf 1130534358420930582) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 1098979471933243440) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522869)) (node (node (lf 86441664369572614550798358) (lf 13422411848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 1130538759688732742) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3195235)) (node (node (lf 11745452171) (lf 9298059827641410191404) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9003056017858387312648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695761) (lf 639011))) (node (node (node (lf 4630683653) (lf 918841539252813888) (lf 4630683653) (lf 4630683653)) (node (lf 9002839869819446395028) (lf 137997836484616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778267) (lf 828752495148138532) (lf 778267) (lf 778267)) (lf 141303419248833)) (node (node (lf 945853788350218387) (lf 105564659515436) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107757) (lf 1130504672546062372) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 8560172056890246201400) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 1400995) (lf 16912449614) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1130537662861443182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726059) (lf 3457393)) (node (node (lf 846771849111306380) (lf 918829987132964910) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 140747018076174) (lf 61028331806735) (lf 61028331806735)) (lf 9445818464107210014928) (lf 16912769148))) (node (node (node (lf 4764852231) (lf 1135017070347386952) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669463) (lf 1130504670935449612) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9002947946860493013028) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 10671546515) (lf 117659421818926) (lf 10671546515) (lf 10671546515)) (node (lf 4228309023) (lf 140754334040102) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1153055658179723332) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 100617059360903) (lf 7527055295275178770462) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 6125057697579801018376) (lf 57729796874249) (lf 57729796874249)) (lf 132507057627309) (lf 3539325)) (node (node (lf 855780147877691534) (lf 9298023803242437673012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 7674584206371291693076) (lf 62127843418185) (lf 62127843418185)) (lf 138554908754100) (lf 107212987547678))) (node (node (node (lf 1006739467) (lf 138546787237955) (lf 1006739467) (lf 1006739467)) (node (lf 466997) (lf 1130534357884059662) (lf 466997) (lf 466997)) (node (lf 794719) (lf 140748628820006) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 1237129) (lf 112162400469046) (lf 1237129) (lf 1237129)) (node (lf 11806208975238779568160) (lf 1130534360702631992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 9003074071839315427408) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 7046750217) (lf 9298077834343338311710) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 1044909887320358920) (lf 128107132035209) (lf 128107132035209)) (lf 7449731119) (lf 13087653934)) (node (node (lf 11216124835161333678124) (lf 1135007169977679926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7718215763) (lf 140748628738080) (lf 7718215763) (lf 7718215763)) (lf 7986913385) (lf 1080971124496269356)))) (node (node (node (node (lf 1335435) (lf 963877534721294388) (lf 1335435) (lf 1335435)) (node (lf 93091568007182266614972436) (lf 8855446073854818779212) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16577650839) (lf 1108016358136594464) (lf 16577650839) (lf 16577650839)) (lf 9445872513900345131196)) (node (node (lf 96217938911371) (lf 105563719991326) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564851) (lf 138001863180320) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1062963868517138480) (lf 17248821471) (lf 17248821471)) (lf 3522871)) (node (node (lf 122056462221454) (lf 131954818023496) (lf 122056462221454) (lf 122056462221454)) (node (lf 55531042021381) (lf 1130534362313244752) (lf 55531042021381) (lf 55531042021381)) (lf 925801) (lf 3424613)) (node (node (lf 26941055131685) (lf 8855446056262632734764) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9076897037348888281096) (lf 130305886871693) (lf 130305886871693)) (lf 13577312605488510795824) (lf 1335380))) (node (node (node (lf 11074084997) (lf 963877535526600768) (lf 11074084997) (lf 11074084997)) (node (lf 31339772796951) (lf 1130517864806744072) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765570287955020955674) (lf 1098968476816900132) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141303352131776)) (node (node (lf 1220755) (lf 11543412780) (lf 1220755) (lf 1220755)) (node (lf 16980123837) (lf 1130537657895387172) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 8707800052675719594040) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 3557072901) (lf 16912449620) (lf 3557072901) (lf 3557072901)) (node (lf 1035937878814244998) (lf 1108019656671526939) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727060930605) (lf 3408249)) (node (node (lf 8707709974640019669132) (lf 1080959575597367342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 7674593210272011567118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986913395) (lf 783715955963707422))) (node (node (node (lf 10134560903) (lf 963882476215304259) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 1130533258238197772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1153049058962374692) (lf 6241820749) (lf 6241820749)) (lf 3162383)) (node (node (lf 14429708439) (lf 100067638165556) (lf 14429708439) (lf 14429708439)) (node (lf 516127) (lf 138002668585008) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 9003056051943247773766) (lf 6778560549) (lf 6778560549)) (lf 3490127)) (node (node (lf 1035923583015338118) (lf 7084360459103108497438) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 8560027915313891016712) (lf 128107132035271) (lf 128107132035271)) (lf 9298240007368016167084) (lf 3441023)) (node (node (lf 1071961176664227982) (lf 9298059832039456702516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716465226540220488) (lf 1153035863883120662) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 974963) (lf 963877533244899358))) (node (node (node (lf 909820592747806859) (lf 123151745450051) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953526455) (lf 1130494775867523092) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 8781587019075087368230) (lf 6376054815) (lf 6376054815)) (lf 3457321)) (node (node (lf 1515669) (lf 123157516910646) (lf 1515669) (lf 1515669)) (node (lf 141300197744825) (lf 1130517868833275972) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927751) (lf 1153055658985029712) (lf 7449927751) (lf 7449927751)) (lf 3391835)) (node (node (lf 3825508361) (lf 9298122870339612098590) (lf 3825508361) (lf 3825508361)) (node (lf 7181279307) (lf 7305739390291907379208) (lf 7181279307) (lf 7181279307)) (lf 131957436268774) (lf 12215148598)) (node (node (lf 7717953587) (lf 9298077853035035983936) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 1107986671322202144) (lf 64327135043605) (lf 64327135043605)) (lf 206716105818216) (lf 878300895061114926))))) (node (node (node (node (node (lf 90119) (lf 918829986596020270) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 918844280381472840) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 1071965570347876384) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2072827)) (node (node (lf 13758472331) (lf 1080981571400237142) (lf 13758472331) (lf 13758472331)) (node (lf 499755) (lf 137998775877654) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 9076870032243798425638) (lf 15101321375) (lf 15101321375)) (lf 3522863)) (node (node (lf 12617678988) (lf 12885540928) (lf 12617678988) (lf 12617678988)) (node (lf 140750441906360) (lf 1130538759554515012) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257863) (lf 1153056760509939822) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 7046832137) (lf 7379517379178834346028) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 1153029265873731592) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 13422362659))) (node (node (node (lf 1089541) (lf 900827140072210486) (lf 1089541) (lf 1089541)) (node (lf 103916265447589) (lf 1135039055815114836) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034138824) (lf 747687701318516772) (lf 15034138824) (lf 15034138824)) (lf 210014640652350)) (node (node (lf 95668115988618) (lf 117658348077086) (lf 95668115988618) (lf 95668115988618)) (node (lf 2056363) (lf 138004682096672) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 1108015258624950320) (lf 17248821457) (lf 17248821457)) (lf 3522875)) (node (node (lf 158333969637406) (lf 123158993305676) (lf 158333969637406) (lf 158333969637406)) (node (lf 918844288368394372) (lf 1130534363923857512) (lf 918844288368394372) (lf 918844288368394372)) (lf 1080992019110461640) (lf 3162479)) (node (node (lf 90671650296583557193433100) (lf 819750794927980590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 9076861010750892507148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419363561) (lf 14362894422))) (node (node (node (lf 11074183301) (lf 918844288233209928) (lf 11074183301) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 1130538755527983112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 1153022670682914852) (lf 1827027) (lf 1827027)) (lf 3416479)) (node (node (lf 12147925125) (lf 98967723868206) (lf 12147925125) (lf 12147925125)) (node (lf 2072765) (lf 1130512369261789222) (lf 2072765) (lf 2072765)) (node (lf 1925315) (lf 7674737355146901635140) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 1026919682631049378) (lf 138553498501216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 7674476113383164837896) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627) (lf 3219847)) (node (node (lf 61026049810471) (lf 7379517383576880857140) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 140747018207246) (lf 44535523156041) (lf 44535523156041)) (lf 2007157) (lf 819741998096760862))) (node (node (node (lf 13355835527) (lf 1135019267223158860) (lf 13355835527) (lf 13355835527)) (node (lf 3825655861) (lf 1130494775464869902) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 1153056755543883812) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 118208171532435) (lf 12080283700) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 138005219033136) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 1153055658313941062) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 2617548809) (lf 7527091324072197799966) (lf 2617548809) (lf 2617548809)) (node (lf 14027399365) (lf 7674593206973476683784) (lf 14027399365) (lf 14027399365)) (lf 1957999) (lf 10603749406)) (node (node (lf 4362477615) (lf 864791189248278582) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353737) (lf 828752495148040224) (lf 132506252353737) (lf 132506252353737)) (lf 7986667575) (lf 878300894926897196)))) (node (node (node (node (lf 1335429) (lf 1135002774548742190) (lf 1335429) (lf 1335429)) (node (lf 31339638579237) (lf 1080973869248577608) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 1071971067906097184) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1711436585663037532)) (node (node (lf 918828891447050372) (lf 1135030259721961539) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516123) (lf 1130511268676403222) (lf 516123) (lf 516123)) (node (lf 53332555735073) (lf 1153056755678101542) (lf 53332555735073) (lf 53332555735073)) (lf 3375413)) (node (node (lf 120958896734348) (lf 131954281152576) (lf 120958896734348) (lf 120958896734348)) (node (lf 680003) (lf 1130533262130511942) (lf 680003) (lf 680003)) (lf 16040911015) (lf 3514795)) (node (node (lf 3154485291) (lf 900814489111822380) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 8707800026287440527368) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489) (lf 13691543628))) (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 6936804533563976614036) (lf 1130485978969063432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761883) (lf 9002758795676143108132) (lf 761883) (lf 761883)) (lf 141304224686305)) (node (node (lf 3422740499) (lf 95669054717996) (lf 3422740499) (lf 3422740499)) (node (lf 8389140541) (lf 17181925408) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 1108019656671526960) (lf 843811) (lf 843811)) (lf 3440961)) (node (node (lf 417827) (lf 14362001486) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1130534364192292972) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3309935)) (node (node (lf 90673421238059478307602444) (lf 900815588623450158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 936826793187606542) (lf 44535523139655) (lf 44535523139655)) (lf 132507057856721) (lf 16107462768))) (node (node (node (lf 1006706695) (lf 963880277192015939) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 137998104789004) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 8560226089090658467876) (lf 2056403) (lf 2056403)) (lf 3178761)) (node (node (lf 47832447049751) (lf 112161863598126) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 1130534359494672422) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1153035866970128452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 1368103) (lf 774706002963824670) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1044909887320227848) (lf 57729796874309) (lf 57729796874309)) (lf 132507057823917) (lf 3441021)) (node (node (lf 91277957943850287122169870) (lf 864790089736650804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 9076897040647423164430) (lf 62127843434569) (lf 62127843434569)) (lf 68727329169461) (lf 900806791725080606))) (node (node (node (lf 1122313) (lf 117653516173379) (lf 1122313) (lf 1122313)) (node (lf 466999) (lf 1130512367651176462) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 1044926379994775590) (lf 1826911) (lf 1826911)) (lf 3490079)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738221944865) (lf 1130517868027969592) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 9003056057440805912656) (lf 16443547845) (lf 16443547845)) (lf 3539285)) (node (node (lf 7046832167) (lf 8855301933377975222302) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 1153012773199069192) (lf 128106595131529) (lf 128106595131529)) (lf 7449960527) (lf 13087637548)) (node (node (lf 7583703085) (lf 7527172402059630149686) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898653896) (lf 91262686642208) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 135805928128694) (lf 900827139401121836)))) (node (node (node (node (lf 1335431) (lf 107214463942708) (lf 1335431) (lf 1335431)) (node (lf 93089501971846011145191444) (lf 1080976068271784012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577716439) (lf 1108013059601661984) (lf 16577716439) (lf 16577716439)) (lf 14020088509751603462204)) (node (node (lf 43433863667727) (lf 95668115193886) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548467) (lf 137999715434528) (lf 1548467) (lf 1548467)) (node (lf 1585320401457250336) (lf 1107986671322202160) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359031)) (node (node (lf 86441664369572614550798350) (lf 13422461000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 140754334302278) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3260771)) (node (node (lf 15772016811) (lf 8265060173910305767468) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1153049057083326472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695729) (lf 1335374))) (node (node (node (lf 4630814725) (lf 107215269249088) (lf 4630814725) (lf 4630814725)) (node (lf 9002857884217955877012) (lf 1130504670667014152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 936838887815643172) (lf 680011) (lf 680011)) (lf 141304157569248)) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 1130511269615927332) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1153029269094957112) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 1466531) (lf 14362001492) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 1108016358136594459) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3482023)) (node (node (lf 1062952877763674276) (lf 8855355985369596788782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556295) (lf 7305649321597894688782) (lf 61028197556295) (lf 61028197556295)) (lf 1085498367919587536) (lf 16912449603))) (node (node (node (lf 4764917767) (lf 112155421147203) (lf 4764917767) (lf 4764917767)) (node (lf 135801968320663) (lf 1130511268005314572) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 9076734923155465437220) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 138001057775664) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 8560226107782356140102) (lf 7852630117) (lf 7852630117)) (lf 3359055)) (node (node (lf 127005875364007) (lf 783713201815928862) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023300) (lf 738665108900970504) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 139104127590573) (lf 3359103)) (node (node (lf 1071961176664260774) (lf 900818887158333492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 9076861015148939018260) (lf 62128917192781) (lf 62128917192781)) (lf 134706416615604) (lf 86867056287774))) (node (node (node (lf 9597722763) (lf 138551552344142) (lf 9597722763) (lf 9597722763)) (node (lf 532537) (lf 1130537656418992142) (lf 532537) (lf 532537)) (node (lf 6510338079) (lf 8560118003799113007142) (lf 6510338079) (lf 6510338079)) (lf 3227943)) (node (node (lf 1515671) (lf 12214452278) (lf 1515671) (lf 1515671)) (node (lf 11806208975238779502624) (lf 1130537659237564472) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047274567) (lf 9076861048134287851600) (lf 7047274567) (lf 7047274567)) (lf 3473751)) (node (node (lf 3825606693) (lf 1134993975838097438) (lf 3825606693) (lf 3825606693)) (node (lf 15638012041) (lf 1098953083654111240) (lf 15638012041) (lf 15638012041)) (lf 110620845065368920025317422) (lf 12080930868)) (node (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 130849266073632) (lf 5704933395) (lf 5704933395)) (lf 7986913337) (lf 1135001675037114412)))) (node (node (node (node (lf 1597579) (lf 1008905279020490804) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593222676) (lf 9298167931624653324364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 140753461166112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345000124)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564843) (lf 138001997414432) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 1071971067906097200) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)) (node (node (lf 122058542669974) (lf 138551887888456) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681079912863791333380) (lf 1130537660848177232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 860233) (lf 3178861)) (node (node (lf 59926672416811) (lf 9298167914032467279916) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 1153055654153191432) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488242360368) (lf 688195))) (node (node (node (lf 13221568645) (lf 1080969474624847936) (lf 13221568645) (lf 13221568645)) (node (lf 31339772698647) (lf 1130531058946473992) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 140748494602276) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 12147925139) (lf 117659287601196) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 140754334023716) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1153035866164822072) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 6778429477) (lf 123159664394326) (lf 6778429477) (lf 6778429477)) (node (lf 8486466154191170060422) (lf 1130538762775740532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722466349) (lf 3424633)) (node (node (lf 1433647) (lf 1008901980485746734) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 8781397854696597929998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577896691) (lf 878297595452440606))) (node (node (node (lf 11208302727) (lf 963882483530252364) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 1130534357749841932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 9003074047650059616292) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 12282159239) (lf 105565196386356) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 138004279394352) (lf 12953575607) (lf 12953575607)) (node (lf 107598678076773038304034852) (lf 1153049061244076102) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539279)) (node (node (lf 1035927981061849222) (lf 810734799580200990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 9002749773083725561864) (lf 114912455614601) (lf 114912455614601)) (lf 8855504637150434525356) (lf 3473791)) (node (node (lf 8781505959233624260750) (lf 1008905279020630068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 9076897045045469675542) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7986896983) (lf 1080950779504255006))) (node (node (node (lf 1155085) (lf 138549404860500) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 137998641790996) (lf 12953526453) (lf 12953526453)) (node (lf 778319) (lf 9002947947960004640806) (lf 778319) (lf 778319)) (lf 3391789)) (node (node (lf 1515657) (lf 131953610063926) (lf 1515657) (lf 1515657)) (node (lf 106115624304824) (lf 1130531062973005892) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 9076861061328427384936) (lf 7986798663) (lf 7986798663)) (lf 3440987)) (node (node (lf 7046897701) (lf 9298239963929923944478) (lf 7046897701) (lf 7046897701)) (node (lf 5167996939) (lf 8560117987306438590472) (lf 5167996939) (lf 5167996939)) (lf 1080995317913796782) (lf 13087719478)) (node (node (lf 92487031301390908245950482) (lf 105558754050112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 140749836845088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693418338862825528) (lf 819750800632234030))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061289518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 918844280784126024) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1107994367903711264) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 11610988677) (lf 1135024764781297750) (lf 11610988677) (lf 11610988677)) (node (lf 499739) (lf 1130494776001740822) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 1153052357631524902) (lf 14967038111) (lf 14967038111)) (lf 3309873)) (node (node (lf 14765162636) (lf 12885590080) (lf 14765162636) (lf 14765162636)) (node (lf 565315) (lf 140754334285892) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1153056760912593012) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 7046897673) (lf 8264961094718503436332) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162635) (lf 7674737322161552801800) (lf 59928820162635) (lf 59928820162635)) (lf 62129856946281) (lf 13423108168))) (node (node (node (lf 872488965) (lf 100061195821110) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 9298240000213807661152) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 6789149506826970382372) (lf 778333) (lf 778333)) (lf 210014640521278)) (node (node (lf 95668115988614) (lf 123155906297886) (lf 95668115988614) (lf 95668115988614)) (node (lf 1126004373065187498) (lf 138005084799008) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1153045214564942032) (lf 1099009158747635760) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 303139) (lf 131955086458956) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1130537662458789992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600) (lf 3211631)) (node (node (lf 90673421238059478307651620) (lf 7896026214343152943150) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 747675606019473422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 109956397858883) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 140754333794312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 7674728330355460833316) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 12147925125) (lf 100067235512366) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1130517866820010022) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1153030369411907652) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 138554572243056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9076437670186895654920) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 3375485)) (node (node (lf 61026049777679) (lf 7527091336166825705524) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 8781587005880947834894) (lf 53331750412365) (lf 53331750412365)) (lf 8389566549) (lf 878301993499017246))) (node (node (node (lf 11208417415) (lf 1135019264605519939) (lf 11208417415) (lf 11208417415)) (node (lf 3825655861) (lf 137998239137806) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 828753594659766310) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 100615985488007) (lf 117659824472116) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 17181925424) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1153056757825585222) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 7046750245) (lf 9297978755151535980574) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035269) (lf 8560036922513145774088) (lf 128107132035269) (lf 128107132035269)) (lf 7584211023) (lf 13087522846)) (node (node (lf 7583703087) (lf 864791189650931766) (lf 7583703087) (lf 7583703087)) (node (lf 123159329734856) (lf 936838887815544864) (lf 123159329734856) (lf 123159329734856)) (lf 7986667575) (lf 819749701120606252)))) (node (node (node (node (lf 1597573) (lf 878301994975412276) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 1135017065582329928) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1107999865461932064) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1711436585663037500)) (node (node (lf 1171471) (lf 1135039055815114819) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 1130512368188047382) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 936849882931986480) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1130534361642156102) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 3539297)) (node (node (lf 11745468587) (lf 8265042159511796252716) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 8781587002582412951560) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913457) (lf 13690830915))) (node (node (node (lf 2483134469) (lf 900827140743299136) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 1130493675550572552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 9076545771971115532324) (lf 778323) (lf 778323)) (lf 141304224686273)) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 1130494776941264932) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 140753863868464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473729)) (node (node (lf 1351843) (lf 15033172046) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1130537662727225452) (lf 47834058006599) (lf 47834058006599)) (lf 16040960235) (lf 3342703)) (node (node (lf 130303739125901) (lf 8265042160611307880494) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806791) (lf 1071934784021987342) (lf 61028331806791) (lf 61028331806791)) (lf 141303419347153) (lf 16107044931))) (node (node (node (lf 1543577607) (lf 963880284506996808) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 8707800041680603316260) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 10256777031044682629126) (lf 11677581358) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532543) (lf 1130537658029604902) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 9003056050843736145988) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 3691372583) (lf 8855211861385427648542) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 1107960283042938888) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091597) (lf 3473789)) (node (node (lf 96218744414351) (lf 864790090139303988) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1153056754067488782) (lf 62128917192783) (lf 62128917192783)) (lf 138554908754148) (lf 900827138461597726))) (node (node (node (lf 1188989884648439812) (lf 117660831105102) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362543157) (lf 1130517865209397262) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 1098969576328527910) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 1237141) (lf 105565330604086) (lf 1237141) (lf 1237141)) (node (lf 35737953509409) (lf 1130531062167699512) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547813) (lf 1153049061915164752) (lf 16443547813) (lf 16443547813)) (lf 3359063)) (node (node (lf 3825524745) (lf 9298023791147809767454) (lf 3825524745) (lf 3825524745)) (node (lf 15638077641) (lf 828737101985349640) (lf 15638077641) (lf 15638077641)) (lf 7449960495) (lf 11678277678)) (node (node (lf 62126769446957) (lf 8265042165009354391606) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1071947978161569824) (lf 1728595) (lf 1728595)) (lf 135805122822326) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 107214463991860) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337380) (lf 1135019264605585484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650887) (lf 140753058463776) (lf 16577650887) (lf 16577650887)) (lf 141304224719069)) (node (node (lf 9961593105863866925062) (lf 98966650126366) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548459) (lf 137999849668640) (lf 1548459) (lf 1548459)) (node (lf 1585320401323032608) (lf 936857579513495600) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408183)) (node (node (lf 86441664369572064459407374) (lf 117661166649416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1130531063778312272) (lf 46734412161093) (lf 46734412161093)) (lf 860263) (lf 3309923)) (node (node (lf 8633859947400709554314) (lf 8855355984270085161004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 9076861008551869251592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722499121) (lf 639043))) (node (node (node (lf 9463472261) (lf 105564055699520) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424645268) (lf 1130511267736879112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 679963) (lf 1044925280483147812) (lf 679963) (lf 679963)) (lf 141304157569216)) (node (node (lf 46732801122309) (lf 112161729380396) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 1130531060825522212) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 8560181064089500958776) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 1351717) (lf 15033172052) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1130538762373087342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68726792478797) (lf 3252619)) (node (node (lf 1062944631225090188) (lf 9298077843139431333934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 7674584203072756809742) (lf 61028197556239) (lf 61028197556239)) (lf 1153054011731804368) (lf 16913031292))) (node (node (node (lf 4765048839) (lf 112163272900684) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 1130517865075179532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1153035864822644772) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 10671546503) (lf 131953073193006) (lf 10671546503) (lf 10671546503)) (node (lf 4228243487) (lf 138001863180336) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8707800060372300988486) (lf 7315693637) (lf 7315693637)) (lf 3408207)) (node (node (lf 819750800901554310) (lf 783713202218582046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 6789140484234552836104) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965) (lf 3383707)) (node (node (lf 1071952929991475342) (lf 8265042163909842763828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 1107967979624333334) (lf 62128917192777) (lf 62128917192777)) (lf 138554908639412) (lf 107212987596830))) (node (node (node (lf 11476770955) (lf 117653516222531) (lf 11476770955) (lf 11476770955)) (node (lf 106115288719541) (lf 1130538755930636302) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054863) (lf 1153022670817132582) (lf 6376054863) (lf 6376054863)) (lf 3309863)) (node (node (lf 12416360585) (lf 12214501430) (lf 12416360585) (lf 12416360585)) (node (lf 11806208975238511067168) (lf 140754334187576) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047274535) (lf 1153051260938453072) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 3288637449) (lf 1080950779504394270) (lf 3288637449) (lf 3288637449)) (node (lf 8560226109437932765320) (lf 140746615554056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192090799) (lf 12080144436)) (node (node (lf 3691421747) (lf 9298167919530025418806) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 135247849455648) (lf 14430134419) (lf 14430134419)) (lf 7986815033) (lf 1135014320024813612)))) (node (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 131948912214094) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843415) (lf 1108019656671526944) (lf 1843415) (lf 1843415)) (lf 9445872513899808129212)) (node (node (lf 783713206178758790) (lf 112160789856286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 138002668584992) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 140751447654448) (lf 15101305041) (lf 15101305041)) (lf 3391803)) (node (node (lf 122058542669966) (lf 13690847308) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115941660810297348) (lf 1130538760359821392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404873) (lf 3195245)) (node (node (lf 59926672416805) (lf 7379508373079091216430) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1107962482066194444) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107241) (lf 1597524))) (node (node (node (lf 10000375941) (lf 1135012670153392192) (lf 10000375941) (lf 10000375941)) (node (lf 65424767508519) (lf 1130533257969762312) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 7674674287159932289060) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 12147925139) (lf 123156845821996) (lf 12147925139) (lf 12147925139)) (node (lf 1548469) (lf 137999849750566) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 9076861034940148318264) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 55528357404677) (lf 131955757547606) (lf 55528357404677) (lf 55528357404677)) (node (lf 1035945575395639430) (lf 140754334679156) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792429613) (lf 3449251)) (node (node (lf 26941189316623) (lf 1135002771931168814) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1153012773601722382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662547) (lf 810737553727979550))) (node (node (node (lf 13355786375) (lf 1008918473160097859) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 1130537656284774412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 9076861023945032040484) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 14429642887) (lf 109963242962996) (lf 14429642887) (lf 14429642887)) (node (lf 12953575599) (lf 138004547862576) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 9076861042636729712710) (lf 15906709733) (lf 15906709733)) (lf 3178833)) (node (node (lf 8486322024707295297670) (lf 810734799982854174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1153011673687425032) (lf 15638012103) (lf 15638012103)) (lf 9298240007368015970476) (lf 3506559)) (node (node (lf 3288719405) (lf 9298167918430513791028) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556937) (lf 1153056754604359702) (lf 123709085556937) (lf 123709085556937)) (lf 974951) (lf 1134996726899245086))) (node (node (node (lf 9887797121270128132100) (lf 138546787287107) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105565532897460) (lf 1130531059751780372) (lf 105565532897460) (lf 105565532897460)) (node (lf 6375989279) (lf 9003056034351061729318) (lf 6375989279) (lf 6375989279)) (lf 3440941)) (node (node (lf 101165137297544) (lf 138550679928886) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027620231151800) (lf 1130533261996294212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1153055660595642472) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 7046733833) (lf 8264925065921484406828) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 9002839845076273135624) (lf 13758980235) (lf 13758980235)) (lf 131957436268718) (lf 12886237248)) (node (node (lf 12282405043) (lf 1080969471202066496) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 1107993268392067104) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716105818168) (lf 864786796906020910))))))
set_option maxRecDepth 524288 in
private def p22465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac1088980819f30fc0c08b58804b07cc012805f16b201ac700402583e631341b180fd189a07cc0128c291bfe2d62055c4e309c23824623402586c6012c033806318922f645ac8bb7004a03ec5e980ab00de033c203840b18aa09442f6436386c6017418e436396b230fc1b1806702de30a21b1cc3f02de30a461f8bd9004a012c0318bb717ce044403786510e6e19c409282ef18690cd627d83b90665033e32687430cc2194c35386c70c9e1d1431f8309066a033c19884ad0122001a19ec2e1023107ce19e8b59189a07cc188850506c60cea2ebc1310bad36760988d9c83e7313419e8b5901fa07ca35ec30f065107ce0f984cf06ea30fc29385071c2230a2343c5f518a5106e15c810483e707cc18ecc291c2230fa0f9cc491c1e2e8461f837506da311c01885070262056c0de83090a52149c2c284df189e0e4418e86bd0e021a1c61a81a1083607ca708c1691869383e1ba8e0d806e01c21b6c50706da37f2705c52d0a8519de33b86c49c130fec6294e078b820a9a19ec33d189938163a28713095d380e098815c9bfb138c293433d9bee31246fe8c3f067a38066148dff82d630d2360c22b0ba90cf602883090262141c127815d17b2094462a833d0d821d0c3268051004a01ba6fec181186937ee0e085749bf309440ae4d83861e360a0cac195054d186630c85d09bef1414188835f067537d62de85e89b07011c6c14d8b8a0e093a20dc2ef17cd095612a841b0bd90096012802b188e0c3c2718d8386d20ca262bcc510b4a315a2bfc009002e15fa33bc7010ced2fe622383a497d301ac6c54be589da00f25a6c30f0afd0cf627e840b06690976287805f0679096e12d829b04b92d2e01b8dec96931384293423780ca0cea119c237052a08ca2ebc06b1b05174e2e985d717d205ec5fc45d782fe061c5f245d3969a2d2c0be8b488ac704bc02081428abf175c25a85d28967158c259855e9be706a46f8c74f0d031cd43404a018b92172c5004def89e2052a6f5c485023d095e17182568cfb37ac33e4ded80ea02322f7c6050c7117b62f684bd0bdd37ae3a587589b130b7c6c44de9858206d2352c76105221ad43524de7849237963ad86998e7e1a626f1c30f09da0caa6f0c30f09e20caa6efc07501413776280857a9bb70b7c17e4dd9802a13326ebc4ff06670c241994dd58612015c19a4dd383fe0a9a6e8c1310a1a13326e7cdcf11da171c4724dcf8b92172c49d4dcd9b6a1b7a6e5c6c10e8619323aac7550eae1b926e4c16d030a2daa6e3c013003202826e2cae30be62b926e1c5f3163d37060c781d29b7f0ff46dec74d0dd31cfc374403d861e0dac01e83288b87133430385c308a136ee28085228e930b2c17846458e92191438284908e7b1d342ff86478c8e1cf26dcc4590c1936de183831c9b6b1d0c3604db3860e134c1a6831c9b630de422b83928ce70b943394daf82020b5c04a81149b5b17843114dab856615043094da989260bd46d3c70b0e1a1ac2334c455091d103e2078d790cd1187e233861e9b4b181430e861f0b7a139c2664305825e00ec277822902910c0e18282930605190600386410c7d0e6603c83990119368e2498da18c52367e68b8702849f04c4127815c9b3b141c0ae4d9b840e0a9a19cc3110671364e1ab8d929b33063c0d9465f8e8a197a392c7430e49365e2788049064d365638086bc867310641ac83389b2714146c74d9188a20a640864d8f86220cea6c5c3111b1d19966c586649a5715940ec466b8c9219aa36ccd2b0db1363e289833a82bf04c40af4d8d88ca34226c5c7570e0536260c781d8867f0c4419f4d8785720c0232cc7370cb11c8615d83008dab1d5c36a46938e6e1c82325c64b0d253616302861e8d731d1435c4d838a2605726c0c7210e6e1aea377c7570ddd192632486d89aff1d2c33e4d7d9a3e1c126bdc6ef0eae1d1a37bc70d0ded35e632386f29aef11a46bac2b9021535ce15b8d529a1711a46854d7188d60b140854d6f8b920ac43084d6d85720bf26b5c51b027230da6b4c26105f9166e398859a8b7f181c2df84509acf1d543ab868c9acb063c0ea452b896217aa294c529096214aa6b1c4bd098615ea6b0c47d1a411cc63aa87570e611cce32487329abf345c3a34d5d88fa159c3114d5b856e0bf26acc27d1a25355e12f82a103b935560998135054d35466a882f29aa7063c0dc4d519a1a18a2688c5671a21353e28d859c9a9b0b246974d4b9a6e0bc26a4c09d023d1a3e3a5868e9a8f0c4c18a84509a8b1e2c3c380229a870fc42004d4187e2103a69fc53b035134f60ff8d3b831e0af41534d3984e21724178860f1a6f347c3554d35857e34ce06181089a63244c04a889c9a5f07dc124467381b204722c0c4e10a4115fe276832889771d0c33940a78afe12ec2c040a5814a00440534d2d8ec20bc4359c64b0d651a1632586848e2315a42f186248c7b18f438884ae9a571cd43ae4d298c520734693c75d0d071cd43414d258ad2348e24086289a43159c31440af815e008a68fc74b0e9134763548d1b8eae199268cc75f0cdb1c343364d178eae1d5268ac42b077d344e15a82fc9a230b3c23e86291a1f0bd4686c7550eae1aa2685c08b1a130b0408542f9879e11c424942f7898612cc162846b0212188406185d485030be414082f6892f040423a82cd0225125624b84270929) (q (ReplayFast.packedGroup 6 0x35d2652c4650215317e16e827b05fd315e272803b028d02be03080ae989302c4104464d80ca1932292c5a70a490c761fd831c8a67018c2994bd5898617525cbc041028d00a66248b970052329462b8bd519fa05dc65f8c5e979301145e44cbf89ca36ea641c5c10411093e033824e98af32940148c5719fa16946814c57989206145cb4c5589e2012435e441388261044228439f873e1bea32dc4e306ce196a629c049176d2d360238b4c8cb7010c32d4bc989ca089e1138148974b01ac6c944db89b636da1adc50506b51c5e26d8716966307fc12c433589c60da429340299a0231245cb802917aa33f45988335174a01045e44c5189ca149a19acbd519fa00246248b97194a05ac0bb8c8318be141c2728c51066a33d2628cc49172e009c6fb8cde989f0dbc294435b86b608da1afc50506be149a598cb3118be13941a08c49172e32940b58c83189b141c2934b3198922cc45cb4bd598922f545cb4c478a26056a5eac1851949009e27d8051004e0ebc6268332805331245cb80291793317c598c177194900a66248b97166232fc0148c8302d63292598cc49172e060465240299a0231245cb8ca5030a00a467e8cf509ca141c19acc470a4500a66248b971662061467e84e5176e0524025806b00c6089c66f8bc917aa0d240148335189b372c0374c49989203f465f4c4998923294598817502d2317c5e98c82989700ec0384c4999fa060c6524c478b62340a61fc6e9087530d62778148985307fc171825897cf12c46c74bd981aa02ca5e9c03b00ba2eda5dcc4e5028d2ede28384e5176b380c0ad81490c7e051a5d0c4f102912d662788146940f030c15f86fd88d20422299c1d10df906be13d82fc832f06bc2998196937300c41c684a8934b1244345870489530f6c37086df0d7236d4254498183fe08b20cbc077032d257e1c2869e8eaf0b84180474b88d21cda1ecc6771b9a0f623a2c2df05fd1c566e683da89b300c438a431d89b20c723a1c5030a4d1cfe09189010e6f0ae40844735840202ca397c43d02111cae4dc80cd13491ca6471827112091bfe37f8c41184e05b4619472788d2041a38fc3fb140d1c6e242811a86ff0dfc03d471985c6355a38bc38d1b6d12a66db84a9066513d627a83328e2b0e346d9471389d20c9a380c701176a0ecc625470d8c660c0a385c465020d1c061d883af17711bfe37f8c3702d230aa37fc1710306309237ec50d02b51bee0248de085ef182417b46f9856634fa32dc30f0cb505762c5815c8de711e46d646e7878e36c208ac10102290c8618383208dc7098c6a641178202045a089c1010225054609481508d6b0b9c6a4433186120cc234dc6b50d351a76386869c8db71c3438546d38e1a1b6a353c70d0da5001e35380068ca71a9c32946c58e021b12368c7350da11b2639a86c88cf71cd433d44dd8e7e1372348c73f0d211a2e3a5868a8d0f1d2c34346cd8e961b3234fc7570d3d1a563ab86948c871cac32146c78e6e1b8a0fec74503f9195e3a2865689bb1c6c26e44af8e3212ba351c717095d1a8638a84ae88771bf421d469f8df210ea34ec6ff08751a2e37d843a85231a8414846898d460a42343c69f052107f634481fc8c871a2c0fe40078c86001a19ac053066908de18882368cf304bc6f7467780ae375a30fc6050c3d19d623f8dae8ce30b7c6ad433980d20ce20cbc133032d056e098815a82b304c40ac438186260e0224bc123092d052e097814a829304bc0a44145825e05120a3c12f028d055e0988156864b0c3c192432b861e0caa30ec6050c39186e302861a841304d410443f9862a0fe20a1c12f028518863028620864f0c3c1934323861e0c8a330c0671b1519761878d968cb70e7c193465181a6008a326c50b1b1d09761b08311082e097231fc2e31a7912b602e803688971a9c33c436384960a9a04cc5090bd1009604c80fd00490cee2398da2804b30fc012818318690cde225841c806f04c401b43298e0a0c7e3a586e6863b0c1c18f4099813230d2067c43b0de61cfc37e409996b2061401240378a2237e2012cc4d006e14141888025068202640678b58813337fc62680370a0a0c440128341013230a212ac52d0aea12bc39387450e25033e02f833a813301ac19d4037806e012c6248309189a09545ac805b00ba01645ec8c29176e04a427f80990a02140c6288c55038e0ee42058243019d026661a825516b231340128c490682149c26f8c4f0a5200dc02c8bb700ba30a402d8bd90096315c0df84ff02520c241dc831d0e521cbc39b86a70d8619d432e833702a2033404c431d877214b42c5857484ab00dc0128c49068e311c626834109c6005c004832884231d1438f40cf82a219dc19b40379892033c01b41cf8e86196a0dbc7370e51033e07e80ce82bb068426b83911c15033e61a8c4d16b2033c283816b1851033e5ac8c4d004a0d041a38dfd188d02ae2718d82806f0c7461f8c4d019e00dc6268507026200941a081b716b2149c0ad815d16920b8c6298bd9176e30fc07c8be702322f4c1198111015608444af41b7986a060461f40cf84aa315406784e10d0d033e6268507004a0d0429340818342020201cc7570d3a0a4201bcc35189a141c0988c3f004a0d04067852702b62d2426f81cf18a6313c1b18039006e06da1b1c02503e70d0403841b7974206dc5e982330342) (ReplayFast.packedGroup 6 0x1204710899e8dbb0ae44c88985035e1b74181830104c209f416382df116a27bc4d789d70902388245ac99311691b760d786dd04da23c236ec1af13b60b7c17d8a13058e23c40d785e30dba1d6468f8a0f13620acc6eb89ac942727bc4d785e304da283e0ef814f192a319c506c51102b1276e0d782fd1ab2098445a82af1326284c4f785c9090207dc09c8d5b042d264e4c988f093ab01f4082499393260abc16981f713aa04e410b49d59cea1a324e2c4591add264e2e48a0e93230aec0d7898f142227c4169826d0bc61b74235875b141a042432380c30bfe172c4ec498f8c5e0c0c15d846b1c3926360ef8290930b26444c782b9131a06bc4c282db04da1b742f1875b0c8e17fc2e285c7132611ac317861c916b275c4ed89c508ea0acc22c8d4d13aa372a39fc3f7016519fe44e80070cfe3a142c28919116a24742358d710e7e030c46f85630a5235aa0d6c2af03da04e40d64e85923222d448a847508b20acc6eb87510db6123c489c3cf122519fe73f867e9d070aec3188c5e8cff19fc4784d6985be35a233fc007116a07b415c8465197e042403e867f016a030c14888de9d030aec3188300822f120416d85e7022d39fe15c81ae9cfb018c0ab4e379c6e1d32691c2db1a4539ee31a83029cf309cc72d4e778c96180a73acd170db939ce1ea848e9a4b0b5c692421d855e04e4139821c9ce311d42474e6f8d9a0c7c1ca8435080139b606181049cd70f542cd4685812a073434283be9cd30b7c6ac4bc3812a2f0a6c2c6311b0919fe23282b9116a14ec33f86311239399e22f86129ccb1b041814d6b83da35aa731c5e303ee1a943134e61856638643094e5f8bc2395e2ff8db10c4d045e066862b1a32045a695c08f1a551a2603e8e568cff14d429d8d8512390a4615781f704ca04e410a867f035907260a782d302020a4434486990d06072272ec3950862123a72dc1ed0272069c72cc28f042d395e05a810485ff0ae417f4e558c5e0c0a729c4ef09d61882728c27d06051b7623986dc9c9f06340f181a89c9b01f46b84e4b858a361271fc45f1b550e662a583991bf90a261558e3f0d560bc414582890352086433fc6910cfd38fe6bf868f1c7d392617882890431391e2e385fe9c7f06a414782188c97192c3a04e378dd210022a6c15304ad151e2a68547099938d61678e2d88f238b270dc5e11a430b3c3134b7f84de1d220d7c2dd035d001e003889c8f0f07dc1338e2283cf11cc6a6400783ce001c480478587e2178420087550c4d1bb623d8d170d5b0b6c71645178586386a1becd1706f711fc16d8d2083f709bc0f882f083f315a4314413d8d3e1ba41c283fc827713a435e40078d5a351471f82c108ca042448a85cb1a16244422d87870f1638dc02582a9016a1e243c281011c6a07ec0fc841f01f2245c23d83f104e2100437286ed0d3e192c1be837b043a04ec09e8641000e193c257806f09e6145c5bf8b4916f939166a586109c6b0aa420f891707e2172c13884010432192c3764d4582462462356ce35024624643568d4503ee38fa721c7471a2e39062408d4c9a9311742ff8d490c2138fe16084650212030c46f4d459a8a0af42328d329c7b34dc3094d458d5a38d4169826111be0b0423281090552245405a85cb1a8a086271dc4651c6d38e623d80cd0bca350271bcd8d021200fc04180bb004538d60f389009c6707dc7114e31829a091a711c2b11c45386e2318e1a9a8b1a3468b84810db934f62f186271b6217f2356c1e7120209841668123123223c416084651b1a021c041891504f2042446f80b5017603dc15485cb1a8a1ab448d8e1b123a157c708874d0ea61a44359821d05e205840bb81e516d2054c46546ad83e2146c1788d3d0d5938be0b28c6c9c3718b470d4e2d8bc2189a122c7471add07261228111039138ae0d984eb0291388e10c86910e9a18426d7c0c30461079e15b8e231b5e19c417e82dd11e2232c2c2852903cd388e13d88f104c2388c6d74e29856e364a711c48105b6146c2f186270eb6191c3004daf89020b6c15b8daf18be0c0418182df04c209f447888df1c42232a6d7ce291c4609ec13e848111e2247448a8daf11bd38a6317891a9c4f172c2ff4e23856e0bf416e88f1123a12046a685e30eb6191c71189149c4b053c1234e238b8e09b42ff4e2183ee178c0a782470d321d6c6a64a0f8b96283a0f3c51b03ce09b464849a380c6008a4cfc9b1133e26b44d18daf9b5e384270fc5690b35387607d810893ab171c2e489d49c3715446c24e198ea21b6c2474e178bc638566d98d4c9c2735342e387591a3e36e2708c45d1add166e2cd86288cd719ac1df4e0f890a19ca6d1c5e703ee368a704c2db0c4e380668c81148db31b641dd4dff88fa0de46f04dfd8b7e17526fcc5730c5137de3ac8def9a3e35ba6f0c6290db20efa6ebc45d0b8e18426e6c5e31a09372e6af86109b6717fc6d8c6470eb536be6af8d4c8d3b1a743af4dad8dd20ff25eac4e717aa15726d1c6a50c55365e05a81089b270b7c1804d5b9ab61a326c7c0b51b17119439b4d838bce189a6adcd171a99355e23e8d4d85aa1b762f186268d0b1a1436e4d498c8e1d3237bc6f70ebd34fe3a68d3d8c8e180a389c0470e25344e27385d109861562681c2dd04ee344a680c27313b133f6022814299eb03242ec825899bf13940a24cbf88ca))) (q (ReplayFast.packedGroup 6 0x6d461ac041186927d62f189f49e530b7c3904f27859e3582792c1d903aa018c6ef4f23802200240464f2189020b6c0894eb785b63ada78fc51b1a793a6616d8e98972f0afc5cb4f139e2600ec1164b9781862e5c4ec4f1d856a376a5ccc05f00e1286e2a08a1a968f2e641d98b4686ff064c042837e9e3701f405a810c9e33159404781d68d371a6c3a04f17826604c40ea4f159be2183a700cd2305b612047004e75814239d2789c22d1dfe051a0cac5e70c55039e304819481c7039c07180228407181c1014f11807e01041194f0f83b2074c2868e029e1b0024051422b84562452785c5bd0a56173a784c6f708193c1e15582f49e0b171405a8d429e07357c7734b979dfe2e5c1164f018e8e184a67ac48105b6346c68b8cf49dff08b427782309dfb176420e46158d9a0c7c1c9843507f906a615981a91be2185277dc2b31bad3be63af862a9def119c2a786208d2b0b3c17a41c585a2345c34a81c5007138be69b82f498db0e2c26d41cd85b215a40e640eb890e03ac0904b6785c235625b1c17d18d92d4e5b18b5302fa2d9a61bc681034908ae11588b4881f11ec2074b739dee30dc7178b729def3bdc0b9817f1849378623e8de08a9b03742a6471185a21c425bbcb7718e6059461e4ef796aa059c5b04ef5897e13142bd4ef38c5e15445074447888e020c03d49f58bc227d25c3c345170d3b8e16d8ee29de30af4063808702092fd63a38d171b052ea65f68ba9038e2fd2777ceed146a060c51e4eed94662b540c38adc9dd7173c1174ee98b9e08d2773c2d91c592db663b8b6d02f630c2771c18f03a6359404785651dc63a62772c05d1c053b8e68c8d229dc30ab430846258866189a0e2c1c50c493b3e29a81a88c3f153c30f4df988fa37e207ac0f5023933d675c8cf5022534ee14d87169a670b3c76746b5857a0b9c4ec8d330106021c21e84430d6a34ec0114d2b9a4634ac74c4edb88a634d2767c7470ea63adc767465181ae194276cc05900e1091e0458ed8838b0a3c0e282469a77080469d409d813a3b6a6a4c5c71a913b7e09b822c80c3047c03a80609dbb173c1184d819b02150a68ecd1d02293b6e04d8022932b14ec4ca4ed988d2043276bc1d51da60762768c1091da2042a76ac063006d3b4e0318e029da300fc0464e978216042401f8dec8407080c15341bb837608d2030c11d023e01840514c7d98fa3a5c676432b80860caa10fc21f054d3b3e35982f29d9b0b0404581b89d970b040458d529d93033423d81129ccf14e473341bb854206ea763c2bf02113b160c781b48aef15dc2bc84cc9a7b0b5469e49b9868626e20edc42b03b5384e22a84009a8b11cc70944ed89da35120fcc2d903f138262378d408dbb09cc36e4daf8902382238bc2bf1b5d009e1a48026805f00bc38b4643825a190a0fec12d03f93ae62408eb89b070b546c144db806a136a0a2c4ef02890c76019831c9d870b846f54d39855a34e2751c3b90b1613ec0e1852d0ae906c627581b08447088c7514b5980922d6233fc2bb0cfd245623589148cf3012433c4ec185c2361275fc45707aa124a75ece5903493aee0858e6d01193ae616d86269b0711e46c14d45864611a46a24eb78902346c68b81130482189a75ac473092138ee1608e3a881f103c0894eb383d21d22390c62f0e413ac631984a69d5f12446cf86269d5b0b3c2b481e90b353aae08f8006934707540ec807513453aa61568dd69d4f155c30f4ea588121a2a0d8c0410362052a751c0b119053a8625286349d3f0e742ac4d319a62232a6ecc0171bb13a761ce865c9d37010474d465789be195a74dc4eb0362051a395c1c707721cac4aa435f89ca0d7a74cc48102293a5e0b38024988f01ac6234e958b5a148a2c7c58f10a13a4e1b98528800b0e3400246578b56148a002c34300620f6c4dc86e1000a195c03f4e918b220ebc1ed4e8f8a0e148a746ce8d1d1e22cc0f1890c9d1f07840f488c09d1b22b474688d686fb0be41be87029d1b07bc464452f8a5e3742745c2510bd50c9e2748365073a0c9a744c5ad189d1c8e3918d951b6d3a1e23a8d0082b7141c0ad4e85859a0bca0a2c229028939d6099813103a539b66b8803f116903a607280e90045396e0c981d89c970c3c18983a49c4f11cc0f38d9f09213886172848701d6047270ec4bd096217526f1cd7108d60b14084803f0656378c2a586209b630b9406c81189b57121c06d811a9b0b121c06d811c9ab70b642b98d289a8b13b45a686bd01120432680c115199319942484b8b99922e2c1a38cd4869b0d3c1a68b94942733345c2835319a12456162861c800f001c44e89151a8a2402507c46b1c9522d623588b493e3030c11949af855607844d749ef8d2208724edc3cf091d2646277814a870b11ac4c841db886a0e141ff41d783b60a740eb49d9857e39b24ebc4571c3236aa4d7c18d0351245e2a783a48d5b11ec3564915800e240448a889d059a12044d789ad0bc2107c48b49ad8c4e36c44d649af9326237a4d6c2711c4d267e2f08d409327119469a4991818622d24c2c5e107e20de422d869d0c4d22d616281088e1b0b146b883a10c3d1b762e482b30a76183c3a6874f0d221a0472d40078572001a346c6950d1919fe2318d84800f001c44e867f0dba119408480fb08ca0424061870d06060bf40d78d0113b218c416382df13e2) (q (ReplayFast.packedGroup 6 0x964577824105dd141609784e50a090ce61a78341162e0ce47e385d71f972b247e4c16b15b93f1e7dc829f05462fa412f4fc58b522c527e1cf9d15410e8e304860706220e8a0e8c50d0c120ec42c181d114550d961b28c549f830d0462a8f969f7f0a6414f84a505fa17ba7dec5990b1a2b827ddc6070c0a26827dcc607082d3a7e1a2831c8a1f182430285850b32165451d8e9f147d105e28784170bd10c9e58885f31625012602482a505320c9a4eec6070c0a08a44ee4fb78c120a9414f850b0c9a074c2c1439f86823152193c39f064e06e25a1c5e116853ed62d88a468a0b182430383110a093ece304844f0892110c5828af90622170a7d8ceab15353ebe30285f31ee22bd2750c6051d413eb61c88db69f570d2c1a88af89f5317844d34fa7960e0d1c523482b8bc220aa7d2cb1f0bee2bb24d0c4ef0b9d0bbe56e8ac9054a0a7c0ea8b2503822b745778299053e0bf455082ef13413e8e3048607025e0c3c27884cc9f2f2c2c57e834714793be615d8f9698970174625400186860e2c26b8333000236da336c48105b219d42b9866d1df13e5616784591f293e8622a8eb49f3f15a419d4da9859a11d46d44f9d823a001a799c26b1e653e6e24282e1023937561b88e0c995f08a461a4b6d995e05a46454b5f96da05bc0b18b5e89ff13fc6ea4723872200c4391815c9f33246c1e8892692230f5c488461b8576186a7cbc6310c393e561568eb5018e1c143878d1f0d663b842fa82f2850f171c22f83f108de19a43818705063e347c1fe86110c1a0a1c1c4869e9f270adc0d74f9183de0bc27c7c2bb0c5e187a7c6c4951b4e3d2a7c5c2711a593e26154828e8cd702543354ea78c763a9a352c18d0d4a07e271bce110b9a38da7c3c6b3050137e616c8df89d1f138474749a39e2e268a75ec2af1d791e1623c87849b470b546d14e6385aa398a73cc2af1cf112a61a184a8935b0b3c4d64da188e636842484cb785661842100c0bd040131ae5b8816518d52dee71f88b28747144c266432b87460caa5bccb79068a2dea659ccb3068e32da0ddc1bb06493e162398d2096cb05840bb8b649ef304bc7bc4f8388d6188210fcb73043e2b745198f8182e62afa777c2cf06753bb67778eec9eff389c44c4f7d8f220f443c54eef9dde06040c28aee9ef70c5426484bf0bd610727bcc133036927e622b845513f126ce22b845513651a5615686949e2313ac2b04eff9e2237b2100c3f704013abe22b84551241347677f8892999311ac6b880751d75010e0218324837701240dd485988ae115442c40c788e63aba021c2bf018e010c0824c4188d20e925ecc0c9022508061008bd89857224c0f5889a89d324040f288ca864713a4191432b89d20caa4b1c27512c5309e02f8c4a822711d4664811296b70b3468e422580763b6210fc225043d2d5e237849096a72d6c6138b5702ce05fc5a94c2796b6061c0b88b5296af2d5c0b98c2696b72d6c615816302f62d4a615cc7502ca2df25adcc41185605bc5ad41bb857a010c02381ba9edb3db444d4f778b560dda7bac4e50e853dce22c845712e53da676488ee9c9f3da472749fb88b2115c4fd4bef838606fc5f74e4f9c9e23227b8c4bd0962173a775c12f026a3baa717c2ad1c5e3b827b7c89503ca226a775c4cb09723baa0d4c18d0b8e15040d44f6d9126078444a4f6b88ea0b34332c4930cca04524b1c26d12c53bfe71f88aa9dbb116422b8455142d340623a82cd1a0116f611885bd1dfe3b727b4c1e503d622b27b3c2ab055a230a6a4c2ad1a91393e0ef88b29a57345c68d818f05c634aa696c2cf1a5a38b2346c4c9096e175233ece4f0cfa07e210cc68d04313d960ef818d03953d8e09c88be99fb07e46af8e6693bf07dc34340dd81ba054c12d45638ac633f408249dd89de17424e8c9dd13a2277a4eec5c913b9027e511809f09993c3604380c10209002e0058f0c9ec303c408e4f5f801600240504de58292004c25a8208813f376400e809e8c4b04e4619419585aa179c0ca8de51c4910ce45a80bb0c4a36c2122c4330489041e23480c1020d3d766968d829a6f0ab41318e111a6e1d226f3c0cd1bcd091e160824693bb171c4ee4f5b82722f8a7acc1c718e53d3615482189a7314ec69c4a27808a06ca083c089020d1896736809c838b345c31281c4943b35c47368ebb1bda396a219c2b11a2e3d342198d4c8b87143c2e14687831a0abc3434a1b88be35ba4cec5531d991d5e15c8756932b265450e899d0a7a289a4caca1b0a72265250dca1b13353a9e1618ea69ceb006c00a8e749eaf0b0c1534f5589d61562511c01b002a027a4f4c5e50bfd006600c8013014527462e58a22939327a44e489d093d309c413389e8842f07dc10b4d51859e35427a9cd1b1a2e34aa7a8c6351c513d3e1548f4a832b11e40ca4f4d83ee178c0e24f4b859e0a3a7a4c2431d713d1e3548e319a2e38b20c5c5e305aa099c0fb810109023ae46d78e630eb6023c0c586991c62074a282c50509993d1614a82589e870fc41ff49c984d62722075c2e501d53d062de8e1d0bd53cfe17087209e7b1a64371428f84e20bca106c28f041a06926f3c2d50bce379c6c14f3b80823ce627281489e6f05fc6484f359abe38b2799c2c905e534ae16d8d2a9d930b4c7644f319bee39025d0c04917413cbe27085d09e5b01640514f2b8372) (ReplayFast.packedGroup 6 0x1814097858506623a6c275856103321cb426985471092215c1bb838d14a2060c5298227060a094452f83fb10d5134e02583af1d36016c4d386090c0a13ac2b081990e5a12fc269838d14a2060c0c2816d14a628a452783050a22297c2f98a6089a7012c1d78e9b00b6269c304860509d615840cc872d09a6012450285091b6e1ae4362472d800a2962284c4eb1d3600cc0188a4b0a122944113818314a51b161d780490dc20f6a198c05b134e012c02a85b482b70e3442b4055875e1824303812f09ca056c266885707160e3419880550716181c30286c50b9e2cba362c60510ea171c43543318c1218142ac81b790e2164456f415b89ca0ebc30486050a0e056c2ac8253054a0a7c0ea81b684a70e2c2c48a14836f2b2c56f8591038226ea0adc50709ca012430482a50c0e0a7c09785850a3e0cc41c5838d00aa2b2c56f81d5038226aa02ace9b04a5012e02d89a70c1218144428afd09ca012c57f85590b562c1a025c88515fa016c57d8609009616142c48ddd1601012e02d8afb13422c041d789a1160213ec02d81b7110a2bf42728afb134e01243048607025e0cc40ad838f0e5a295436280750cee0ccc561804b00aa141c7698a8d01b202824d0c88515fa139409786070c1215d628084cd0a6f003c0a484fd888634d20adc88515fa139402d89a700921824303812f06622b5c0ad84f30a02141c5808ac30a5a37ea0adc6090c0e18142668dd910ea21c429b8b070b4a2c0427d8575037a07040ad8ac28663285450288570a3e13320dbc88515fa016c57d804914d60ec419886c3036e2b5a198c0530c0e0ccc19884f309fa101c2f48b04836f18240db8ea3160214042bd85a5160d221656b8183030a05b45748a371586017401b888489eb014c1d884f4910b12bc58245098c12181c302812f1d3613ac52c84cd0a3e156219cc6090c0a0ce42ac44bb80623eb219cc5ab1641094e2d58a6284a30e2c1c68a811d36292a0a8ca3f030a2b7a02dc05b04a2054419c8252876b0ed434f433982a23efa129c5f915ed016e02d815114590946128805b1f762c9a128c1510c0e18144d08af503062b8a0a8c33900b627740a88b27167a08e4567816d15c5054619c805b02a22ca41288a45030a2b92128c04908920a7c1b880f31f3a2aa20a8c05b0092054402b80fb14fd015e02b8afc82a308e40a88abf030a03f451842398c0e14447454151809205440b68ad71d3e03ec53e415188920a7c35b8db509fe101c0b9816d0bda28cc54c825306e23e7202bc31d0d6e12ec6da823909e614442848ac9164a015c27f8677080e05442f642398c0e17a42f5840704a213fc5644151847215cc0a84339910a03ec19c4885910a016c7df8b2a945b0124224829f1dda0dc40798fc2910b016c2fb8ad51dda05b41b88c4b1581105e3028634844f01141134241965617cc59f4121910a159c437405b86de016c29485b118a2141c569816b15cd016e09084e5065a1824152860708920a7c226803b06e63ce4292822500e2016c2948c4b03ba37642d88503083a28b41208ae682433ed462740498682048420b8a870cba01241a484f71f4d0d265458349068e2bea545ca3b068628da024c12106822a1c32e8049082e28e457c834f16122a2627b8b14950f0d0462a841700920a6414f89a7150e2a2418084f7894a13da544c605162a16c431b4a87882e269c54383e3189d2a1e0908417134e13dc7d345258a02149227bc60509ed269e2278443074e3a6c1d244f78b6218d220bc417024201247e04417824201241a08c5503e73eac51c8345146d05062d783008243012401d81f302423ce420b81411615105e0908ba100763ce40f9805d082e13dc57e4417868a2b7407e841689ef2b0c0b68ad682430a7c0f9805900b6017400b80490c120a9430382a3025e04845368ac5151e13dc58584e5099a074c56c8503037e097c5898243118d13de0f9804902830174562817101fa2baa090c1f300ba04841a284f704c205c414c82a3158603e40a044f785320a8c07e80f915d205065f28230824307cc14f80590892016c090805d00920a94151844d03a6050427b85030a02097c20e8a2d04822b845338abf0e562a22120c29f0546097c224812104822a1c0b48a8a84830904532816914d109065818ac115a22b3420582410386269a581c72b02d22bca516c44317923b1a27bc29f054a074c224812114e22b74548841704fa2a840888f6e882f2b240b48aee82830a7c15281f300b201740e980170c12181c09784cd09ca050456e8d591c9d07ce01d81f286730a64221810880930d040248c27067101a615282990286052427581b8809301a4282804915fa0d4e282812f09e20e8c7e5404980d20d4c20b8b591f4613dc2fb85f31f5e27740248b1c89ef1124188812f0886182422784f10b862d640248b1e882f181c2578417160912be2fb85f315d22774581439f966e17cc599433980d20e7c51b42ef8be6290a034c2ef06a204bc03483a30682309c11bca3102da28ca034c2ef06a20d0427784eb0962134c183823717ce012c034806b00be28b45188a3f148628ac27b8fb7148214b40e3833908973ee45224339825216ec12184af08960542177c50506820ce451e805f17ce141419c8a3d06221824227860708920a7c22182a3025e0e8c2e184cd1652142c07980fd1522)))) (q (q (ReplayFast.packedGroup 6 0xa94303829f025e2c8c57e8a3d1d3613ac52c83a3099a2b741c68ac90a162c940ea81c106c226a201bc049006e016c02b8b2508920a7c1b0864d1d562a8202bc04908920a7c02b8b0106c219347d84057853e0a8c02b85d700d3097407980fd04b1015e002838b06220f0c4d380490c12181c09780690a1613342778057159e0d8407c871f14f5015e0b6817100ad01a6566816d15c1016e01b83110c12181c0978a3d1482142c26684ef1486014e2f9844a806f014c519800500a628dc1c58a3d0b12159429a83c3134e0a9414f81d10b6a26d404b81d51dda019401b89dd05de2912029c0050b12159429a83c3134e0124097803b00b601a42da80530101025e2b282a5053e076462389b503860942040c05f0b12159418882a505320a7c2218081012e0764623816d1585025e03a802301760422040c535054a0a640dc8a55071e06844cb4069809200141e189a70b12159429a83c315ae16d4029c38b00a5016e00285890a6a2bf41c58565000a0f0c4d380490b6a014e1b08a08800b0004002805b00a601a404b8b0a80d313942828a3906e614940408b0e80a7016c002800100a601a4585412989e614042818507161e2c4c562852d0b7604a431e406980022a22029c00500b6141456e816b00a62b2202dc069000a0774304830500b62904285857b0b52291a182c00114720124224829f01e60dc47ce8a9c83bb01a4002800103ba2c3c7e28ea116290776002805302a306147c04069800a01a40ee81511466014c7c041dd80022b620a8c00100b62b62040c03b0aca0124152829f18963b645628a6d03ba071c4654069800a054402d8069030a28da034c00502a2020426880490e4609040c28a29195e290c03485f304722912120c5151dd907460de81c1188e28c20a8c001030605b40c28aeb158a084451c4081800202045868ad902a22c2c0e88a39030605b45758ac5042312b4182832683a3054458581cf830a2b620a8cad909d61824303812f0b5a3a4c51c816b158a141c2668ef50f321ec42b38b0e810304bc2828081164613ac1d18add159205ac04bc05b147902060978081074613ac5f4835d02a102060348abf02e6016c519406982da0614518805b86ba309a02acaff09d612bc7d9405386b22fa2002c0011612141458b800500022c242828b17062218242278449088604bc27785c313ba3e92025c6090c0a3c42002cb1d0be63ee458f40018002016c0028031962e00c458e8adb030a060c0b68a3b15da2b1c2568dc280632b6c0c2818314760c14576400580b600044d384e506721394000804b00b601243048607025e2c640028b1b09f614b401884cd0a06141c58f8ac700a6295c27e8f3a80a704a426b830909761adc6da863d0bba13fa018c4e50a6d0016000805b000a169459040058c123772000c6090c0e04bc002800109ca15d2001c6090c0a167c2ac4001809600041c5838d00062c8c74d8a5880070014025800107160e3400180311d3616845314031809600041c58adf02a2060c0b68af1159612b418280290be62cba001c05b134e0cc40298b228003001402d89a7065a0124000833100aa2c8c0188add0a66165c5648a0902d2000c1bb405580020014029c06900631824152829f0af6029c28681d28003001402485850062000474d8a5900aa01a452440018b0a0014025804901022c8c56e800114e214cc564816b02d228f4001c0fd15dd000626b805307620f6c25486e10dbe000c10886b91b6a073c00080970956077c2a14081800a1614024806900aa09445338185030628ac53484ad060a29dc2f98a7480d314cc0348abf030a060c51880fd158101a60b9816d02e228cc02bc0fd15a901561d8871509e900c6002804b00aa00c42c2839f0092181c56f8add14ce135c25d85330d6e2afc6da817302e213fc5198ad5080e0c1404c8dc4806301540258585073e00c403e800500b601242dc8057030a13640c1816d0d76196436383db07ba122c2f780810a6614340e88a691dca00ec13b80688103020456540578c0e2c8c53884d7097614cc35b8ac91b6a13fc20385e101322ca202ac0050b42016c4d384eb000a0154569805702e63f2202bcad315ce05b451e804902da05a45778305044e2c9c1208a7f00ae2ca21cfc053076226e2128ca7114ce05b453240558c0e14cc2978857076229e2002c04b00b6269c3048605025e0154128858509a62cb474d84eb0ac229740cc8ae1071a00141d88a73081629042848b25030605b45798acd060a12b41cf45098b562ce2205c32d0c0e11242268185030205ac5928af3159a19842838ed5083a2a4c2a38b3708162172269c0550096012426b838b09a62904028802b1b6e1afc329806e89a714d4128805b0b6a094e01d84fd1e71094602a805b0096269c02486090c0e04bc1988b2d0716094459284e515c2165c4318a09099a141c566816b06ea2902128c04b00aa016c4d38331165a0e2c19680490a2a164c50a8a0907620ddc539803b04a212c40a38059054a0a64224829f15c206e40c18ddf1ec22bca128c51500b60cb402489a714120ddc224844d15c2060c0b68af3159a093c256841d15262cdc2058a1880ab016c4d3804b065a01541d782510092094c1988b230b1a282c1bb8adf030603f457843318c1218147aa425180b6269c025832d00aa0ebc02486090c0e) (q (ReplayFast.packedGroup 6 0x169c2cf8c4089a3048c3b344bb83d63c1a257cda705e5012e1e384928093012c02444ab8a9e283a251c45908ae21a224fc47108ea1f4a24ece191add119e2348d46889718bc48a84b70992399445a4419896e13242e74415800a2ed2205c311090e036c7108f7a87f7172c6a143e588d60b14507861f07c90cce233833287cb154475d43d987b232cc5be43df89120dca1eec5511d890ea616783a887b70b1408643d996f20d2c1a88cb087530aa47a38f4a874730ec616816b16b90e7e0a785e318e230bc0bb8b6a871f0ab4722438d8562352c70843738c0a11ac6a3436583fe09e438b42138b8e084a1b0c3c713ad0a8e16c8da0841f083c6a342138b92205a107c2a3053200141b2820f000a2af41878b0704262a0a107c005157a0c4458a829f061e03e407780fb1f4e2bdc556820f1f3a10841b04365846a03ec1174363897e132443c85e916850d8625f84c90bd22d0c40d435d86260c5459f845086b31c141a9cd1f1c210cfe31383399b3e123a199c313061e245a12ec4630c0a0c4c18a825c86630cc41dc83af17750cc663d83b117790cb6685855a864f0c9c43185410fe50c9e29c853b0fdd0c860fb8de6860b0b7c6e042ef9f26057a12ec48508a109661738d84849b068c1264253877221c2126c3910fdd090619483fe846f22042e5881e84270fec1098816800308dc00084230422131425f885108ca0934120857b1092159c606424d90a2131425f83110af621242b38c04848308444288313062a09341208450849b1214128400188ca08dc1268c1106223024000821106260c5422884850846094642487cf07620ebc700424d80020542121c4611c9500de2968d80800308dc30584b7062213241878001155a2a7454a8a9f006e2a941d7886b0b9e171c55340378b4a00da11bc211046e1e2a120c849098a12fc1214237898a12fc1ef83e5046e218c42b84650482090e2bd8567154908de30583df098a12dc1f28559046e0c3c2a085390fe621c4160846504820a9400081b484830f9426284bf0af60c4400b8313062a007412184511812307424283b901422eca11bcc191546090a108c24104220c4454e8345046e2a82108c1510421090e1898315093a128c2284211842203ca120c30f153605446004171882a05c211bc341043f12fc25b852684230c441878c01068630220eec4bf096e14820e8c351170d03ce0798a9f02a230420e7c2e7023905c625f84c90bd10546250849b1a8d04a6238846f10dd03ce2528499093e2ab46a340979bb2028a040c3fb064101b6126836280d30ae46c94055856614ec22c861280a7135c25d404b82f201240be8c8e809332e40ba8c98806f2a840bc8a988063146c28e8a108057118c77c400580020d940158005006100ae000802786d23152002c00500020dac015400580020014013803706a600047d18b0b0a0e2b640b58ac4806f009c00281cf00022e84013812f09e20e8c28a8036804f00045d080270452001451c8a430a0a014c51e4027800a0004278812f004e28e428283a3046e28f2013c005000209041a98ad903022baa002c0011f4601242838eed000213c45d08229009618241878607009237447d185110a0e001402a8dc4800b00145918b251d36009c52c4055830a012e3048001061e181c27880491ba23e8c283800516b228fc51e8a411f7a0ebc49885530df501260008fa309e201a40248a330a1e164451e85011481012603480490b321644025800100aa3e8a024c0690b0a00140008fa31742012456f8331070601b401b8adc80db2afc2c286050a022b841d78ae707b2122c31a406980023e8c024806900da2b7455f850115c20ebc33b86c30d8e02041ed406d809200047d1806900da025c02ac50100a9025e02880011f4613cc024816b15922b341d783330d861b1c748808187060da432e406d854a0a7c5198a31147a14040ea8a41075e07044d5851f137501a611b8515000200dc5d0405787620ebc539404b95c205ac566403780da0a9414f8eed030a087a015cc550001001600086fb16b2113c22185350786022c1d44001825e000402b83a3099e01ac289804b0a0a00dc002804900d22bf4015838b1b6e1afc329833f08322a44027806e80d304bc0008057074613bc01b818515c617cc7dc8ae480af00dc000850502a23f2a02ac16b1591012e02580010a0a00dc0978add15be05cc27583a3157d012e0008505062200dc00283c3134e181c097818502d62c8c56483310096144c2a340018002015458581cf006d015601b800115f200ac00283c3134e012409784e500aa2c3426b838b1b6e1aec34980690332020458780570b0a36ea040c5891c1501a60008af9000a0154586838b006e00ac02484d71b6e1adc27283070c12181c0978cdf1772003c266850702522b14588816f04522baa01bc001006e14141298a3880af18243038501099a218c2d28b1480ab000428280050786269c19885ab162900de0008037147200045858ad900ae015202dc3b314d9015e0008b0b15b2015c0c18aea80af0004108405582da2b1201bc12f006e015c02a8a3f09d60e8c11b4055800204bc02a80050786269c0248449053e0a8c1b0825d00d2016c0798f9d0bae0e3454289ed152e090c554405b8092112414f836101e63e745518e9b1499015e01b8311000a0f0c4d380490c12) (ReplayFast.packedGroup 6 0x2e8c64b8b4b04a62f0201bc30f098a12dc02b855d00e2025c674831102820ddc01b815119e6185c6a3815b197617dc0b8802882b7050430b84b70576132436081088283015c03880210c6a05020a8c5f90be632ec01484ad193605b463c4141898a12dc2ae8504812f12dc02b84bf0a45015e038834101d6131425b800f061e00742258561011a025c0a3802500ae2e3c5b88b4517062e34076c4d70e45015e26284b70ac205dc02b8c9a812f0dd402d40718042128c3d5405b81d6131425b85b70b6a18bc2b040578f221edc2a0876c806f112422184bf00ae00dc1b784f701da1604107403780ae0a6414f8605098a12dc02d809700ae110c1888017001e0c4c18783ab028200dc1a08070806f0e0c00280eb061e00dc5808ad7156a2bf42c3819f0fe60f843f6403781d6054426b8005164a2adc56e858b09b6067c01b4151800a005c0a88ab102fe37545194151800a05e40c28dd5145d05060028adf157205e45914097812e110c6ba40ed85320a7c2d88300812f003c00e808c80e301c40f9405b8282156a02bc4430c0a00843d580eb06220c4c18780ed074a14d402b8b1b1612016c53783b910ea1fc423984591cc1016e02b80ed061e00140128605098a12dc2218313074a156c14c84bf0992007404b8d930b562b6c0bc8b1680af131425b80eb054a0a64224829f097e005c264801d0f32015c0508097023a075412782fc80af03ac02b805a81db03ac188860500421eac26284b7001e0c3c00e8561011a03b45868b2d15fe2c6452d83af02b503b6007801d011a0014302830f01da05440128afb049a295a0a8c3c70f2103b643a88570a821fc2010c0eb098a12dc18880210c6618c4250849b094a03b42ad8243064e351c5868b2d16320ebc0db40ed856e008424d84a10c6218cc26284b701da342c2ac40ed9a8e02a615284fe8043119401040a381d60c446018bab0766301202dc0eb06222c3c02d8b088043131425b82b9021205440518021065a1562010c33106e6120c010825d002e12dc264802b0d820bfc16e80ed097e17c40544331898a12dc26482df1c520bfc2ad86c10055028e15c8109197e12dc00784c9003a0cc40a887b1002e00740518ec306ba1e64269849989321dca269c0eb1795126604a876686bb15a42b3880686630b7c71482ff011a1b041ae82428153140c05441518a16351c2428499090601a415c810901d616dc181830101fa2f2416e81508153005c25f815f003a02a407583111a0a339c5ef8bcf0e5632320a8c017003a02a43cc8017097e057c0a880eb0622134c38080eb062205940bb833118d1134e25f84c90bd203ac2818b4682a300945b28c6a81d7131425f8ef501d61eac0a8863309a5084e6af8e3e82a303ac3d5841f13261a342a18151122a084c42188811116144440f42138426150e07587ab1326108c20f882f1096204c42785118bc211e44d6421381d61eac4c9868d08ca0544109835d8932083e107835c82a303ac3d584651dea0c4418785a502a20a640f9850f81f20422109c0eb0f56264c3468311061e084c6698cfb06863392285c29f05320c021d3cc6702ce3242075c3a70aca143c07584730f221e0c22b851081d7143c0758ef5097e12dc00b800f0992142c16f85430f6e356415c8069035e16943cf85cf1c0605242e38c7c8a873bd4794850a8a2709ec338450f874e128e3c883c70f310efe14d8d588677333466c8347172103ae1d38ef50b52168c25183c30aca11cc07583391a4503ae2398513074e3bd42d485a309460f0c2b280eb06761344710850f059e0b54411433b88e6144c1d38ef50b52168c25183c3091e159438187051a2e1b543148623051a0b3c419883b106a0de475283ba81d711cc28983a71dea16a42d184a307861594777833b092620cc3e5828d05aa1c0c38288231a2e1b54311883506f20efc1dd868b011e1024075883a8a3f10f420e45138a260ad428f45138aca0e9c1e185431dea16a428985a309460cec1638d868a87144c1d38ef50b52168c25183c30aca150c239833b09260b6c38187cb1a2e1bcc205883a8a87159477a83a7078616a42d185131dde128e50784a28a3f3bd42d484c5097e364c2c145139dea168c2d385a90a26147c346861a8a6f30f462d816d1861147e25b84c90ba2003c181814904f608dc25f80171c0633fc645816718c5144e77a85a30b520e9c50783c309a2102c3cf87b70f4a0a1c3c8450b898a12fc2c144d380d2160a1d3c50b1dea0c4c18784d308d2144c62083a70b42327c67781791d360092289cef50a16159426284bf0b52168c2c18a0f00d21edc3cc878308b211c4288c2cf0a1f0ce43144509970a14245c4450b86260c3c1e1850b188114360478e008a17142c77a85530a6a0f0c19987b70a1a1d6468f84590c260acc3b6450d8aca348c3b3450b87863bd419985350aa616843ab850d0f6e116428586128a1b3bd42d087570e8e345c2b284730c520b3c3c1450b855a0acc3f54237842608da284c3451729141667b8327864e22443fb853d10d1140e2f1882a89ff00140da44fd85b636821a6c34d142507ce0f98f9689f70014152829903691346268878289eb1ec41e7879889e711641568da889cb1ec41eb878a89b33e641ea891083a30c4418781d117160d141a58b8283a30c441878cc503a23352269c313061e))) (q (ReplayFast.packedGroup 6 0x133c11c80eb16322c7458f85bb163600140128127060e14b427c863d0e3a057452b8177169628ea075c343069e02845f48a3881430a6422180f71696043201ac00515b62ac45708adf15ae2b8c5728127006a14b41c5830709f216ec3518d9518da02041a78a7d01ee28ca00ec001002e015c28386570a5216c4221844f0c0e182409884cd09c60e942d28be901422b6c5708ad9003a2b7c56b83af07162812050c0570a0e005c29482a50b4a0a7c0ec8159000a0a6432b81b5035e393a02bc0fd000a015c0508aaf02d628ba050c16102ee28c202bc005157e2ac40b28a32803b2b5c1a18ada802f001455e8017148e05dc573401781fa001455e8af702ea2b9a007c00109d614ba000c01d0002005c0db82cf01d61eac09485e3001e0324070811308aa20a2007c01d001e0c5418885d9002e147c69a400f8142003c2f1882500ae203a050c001001e04a405080f30242212402b8814824337e468c867481e7003c40080570ff50286000800f036e0b3c07587ab025202844258849102611541548da11a020ecc7c640a1800206dc16780eb0f5604a402b88171f421c0c3878d2b0d6612ec3f2405781d61eac0db81290552015c7c64001802e003c0db82cf01d61eac00081290f9e1f5c22a8fa1018e1c0c2ec82111a2e03843e983cb1bf21ef404b87c105523e3204bc2791851005e00b801d81d61eac0db8001093e34843af86db001e0b3c09480c7092a11641e18f7d09ca0ccc3db40178bc203ac3d581b702523e54445800107bd003e00780010252005c00e80a1012e1e62007c00f01d61eac000849f02520f0c1f0823709261c0c68b842102421e92007c0f3046e03ac3d58455001e18ec000842106c61224233423781d621643d542118002178c3e34121836e03ac3d58001093e386a079c1b7059e03ac3d5812908423ad46d087031a2e03ac3d581b70002127c70d812081d712fc264841f0bd2108c000812901d60c4410880f30f9e213c2f08daf109209441d98ce0806f0b9406c827916610006000840b084a08dc45a80f9058a11ac1c2800106220c3c34689150c4200dc2d78f76846f0004205800f025212fc25b84c90bd218e42e78c231842140c1b28236800304a4211800104ba08444294129897e1324094841f08ca264c34685e90486383c242825d0a06351c11b8b3c84871e7c094841f0f4a090c24081b7059a04a4211800713260fc42f08e2d135a1d6c6bc840d065e2052121c1291326107c0db87d70fb614443e0421f8bc226b2094c7ab036e0b3c00784d108161e94094879f0bc238b44d687590ef2347c1c28ea90f6d083e37486ce83e711e41f88455091e1c0c68b86ef0c4e188c206828d0769025e0758096838f171c22e8784836f003c3c141a387ae051e19c81f88283121423284a6806f003c31d4021811e068a007c0eb03e600dc0a3800f0f6200843cc83e90ace071c0a081b719f100de685803683e7003c3d8803700421eac0758017003a13d43cc80a11b121dcc24c856b178e0fa4234808b1ae9028e16e80a283bb11cc0fc41418bb23b040a0850283a30b647cf41c7806e03ac25f81c705be063c2898ed6838f00dc25f801705dd06de25f84c91d8217a20afcbc51eb232aa04fc2df1ac9003e25f84b7002e003c264844b03a207742f5815f036e005c25f81d103ba057c26485eb089603ac26284b7013e10643db877d0f3e178c2e38bcd0ee607cc63881c7195107ce25f84c90bd603ac0df81c30efa178c64241dd9f2600da0e8c037056e03ac25f801705be35940d78e02836f0b847608d590a0605243468237191231840b08cac83472fbc5d441518672079a0a3c03700421eac68584a2814709dc59840718dfe01c40ba817902c231d2038c3a702c62d8a01bc4bf0992028c76080370bd201c201bc0a31d8212fc26480370bd2050201bc0a31d82003c25b8147006e00840a8842506e20dbc5a9417183ce056e6cf866882a309f400784b7028e12fc26480a31d8217c4281868d01fa03ec0a888b5046d05465cd8c6102ca32220a0c27b01b2096a038c2e1097e005c701827b01b201c2051c00f096e051c01b83c300421eac0518419028208dc3db84590eda32dc3a886db1ce21f5c2398668828309f44f840a3857200dc007801d1ae211ac1c2808d07421a34310404985b21a9201bc049006e12fc25b8311061e028c23482b9021203e42918376814700843d580371f1e0c4c1878c410a6a39fc3db879f1a8a1df204bc097014630341dc8bac812f03ac05183af07622eba024c78b009205040ee809703a1050601b80f90e95025e01087ab07960f5c43840719e8a06ba024c03700921e2a02dc6450c250126189830f18820ae423480210f56042407c804900af0f2c3cc404986220c3c0e885ab067500de01087ab006e3df401b84bf096e149c26284b70092016c2ae4049809200dc0758311061e335c6788ccb19d20d1402d858f19350126038803701d614d404b814100ae074425b800f028e009407e8048828318bc2d9409780e2016c1934071806e087a02bc7ed108a14f44284037896e003c0388037028e009201bc4c5096e015c2ae8141141e025c02b807101d600dc0a88ceb02b61fcc2b387f082b7067c64c4151806e015c03880eb02a232740cf85950fe5054601b8311061e025c1bb805700e2161c3f981a3033e) (q (ReplayFast.packedGroup 6 0x27c1708a2304d2168401083a685cb0adc200426997e606fc5d941c1802a07043bf41d38c0a3d5a0e0c1e50edd027e6aa8131152e2ab40e085a107c100563b484c7098204c40998015025e074c04f83ad056e0c1427d81b30af6377c2d0875683a71dfc3b48131026604bc0f887ad07ba1ecc15682cf03a61d8c17381d50f2a159423e86290ec21acc17282f283a707c4098812f03a60dd414982e304c209a40b481751ef201c441685ab18610dd61ba8e8483a704c409981d503a6159428641c58bc607121d3cbaf03822e9a1b8c131076a0dc4639816719450dc60b0817919010b960ba816917c1058e3d68605098e1304265808d02c60d8c16f877b0ede15f42b482e50f4e18c42f58dcc85cb023416f876f03ba1d7c36d8759074e1d8c24081010c0a0d8c3bd82c7070a1e6c3ba81f70d0e1da4685878d07aa19a20b1c7ad02621dfc172876308661e9c212844b0ede0dc40b18d0b0f1a0f5422b8f6b1e323bba1b8c08d08961dbc3d6877f08660b9421282c506e21da41558d110f290dc6171877b0ec61e9c23a87ad058e04c4685878d1ef22fb41ea853506e1112e3d6877f089610ce3bf82e50ec622d405a808d058e12044c984330eea1e6c2e5844d0ede0b8c3bd85e30892359c313444d8efe1eb426384c1037a07a42b4857d194d0b963bf808d0f5a131c26084cb05ce0b943b7877b0afa07a42b485eb0bc632a2225cd7100fa1e9c22585350c76283a225c1dd0eb235fc23989af1d5a1da41ea8d0b0f19112613181f71e9910d62a88f7886e3166c2b281d7011e0dc411f8dae87bb0b0c1ee43ad85be0eb2219c4b90996264c2ea43a78c0a0e9a212c76308331e9c091877e881702542b583c9178d02867bc86570141100613e8eea87c304cc09a8aa5054d0dd63548d1b1a2e0dd21edc12308b20f6c1efcd7d16ad0f6e22c8ee0877311d412743759d323c64691419b833631921b9cd1f138908be23a84590921067e239862882f711ac1ed41638efe1da40f787ac806b067c13e84cb006a0b7426085eb02c605ec2f1826d192905ee09780350526067c09a822f0972132c2e7803505be39543d6876f03c61da20b1c19f006a0b743f382dd05be1ff40ef8293026a04bc0bd816304fa08ba0bdc4c1097204c40978c25187a0bec0388c330a4e05bc1ba8b5482c70b7426082df0ffa077c098812f02f605940b3816306e62ddc651837516910dce26084b9026204bc17d807116de0a661ba852682f7130425c8131025e31cc17d807118ce149c0bd837516c1067e01a82df05ba0b840cf87b90f7e1f0c3dd8131025e077c0a781391849067e01a82dd0ef600d4080819f058e1dd43b485e304ce07dc34386971c49067e01a82df0edd045e2b98095022d057e2b2815f038607045df40eb855e0404240818d1cc500d625c84cb03b2181414c80eb0ba20dcc18083ab0c0a131c0978abb15c6067c597803502f22c9a1b9c12f01d612e426581d90c0a17441b98abb15c604c40b08ace81d7076414c827d05f90286098812f003a03ac56e401d826204bc00e80a1156d0e96314858909250e8e1d183a518de05945ba43af826204bc1d78c3a876b04c40978536875f31640b68c2c875b04cc09a82b7054d0eae3d985c90ee90e9e17082bb1aa90e960bb816116d10dde26384b91a160b042ac8f7886cb1f7c173880c811b18141b2401b801a006c37e808c86e71f8c2e487f486e32d6c1404365858a35521b1c2dd03b30ae46aa400f85c6063c0ec82c1054e0814103800f0106021c011435d86ba244c48d435d87ae0f2c49843498bc623ea152c8a1078e227a054c005054a02a40d985a1046d0d161708e808683033413385e505a634ba118c1ff04f208c219dc5571d990cce1c9843507fd0cc619c8df880030b9c000432d862e116c202432785523e2a18ac1e10e910c4e2e58784862338446be8668807f0ae42328ca5007e0422187c087144e0412177c46f049d0a7e2e5840084ef0eb41d7868b0eb2188a01fcf9b007e3b0a12ec2ad1c7a0bd2129c5571d9509461948400801f063c0e98d53001e06ca000c4851bd6000408e41a18cd619d203fc2cf018d01d60d0807e807f01d401f80008477118c24282c5021232947368deb023a01d400041fd815a08ec0fe866301a1093e22a8490815f14c403c83808003000405740e38002038a126c0010ca1090e0008432813b000404e423980021ad211bc001134508460008e3a836f00042a3415d800215da074c00101d104a60008da4824f000426640238002008a02dc45908e6016a086c3f101e7117471b4017802e03cc086800515aa2ac40bd8a32821b00140868a3502ea28ba086c00502ee060455940f38532110c2874057883e17a201ac4df0b56156a00bc017006a015c56e800502ee2ada01ac0f301fa00d2079c10d157e03cc5198443089a112402e8e0d089e03dc6c840f382fe03ca086c16701e7001455840eb9562059c55f40a182f20584564405781fa28f201ac185000a05e4517401d800a05b40bc8aae802f000400b80050c120a9422786070532112414f844300ae04c428386610472133429486571692133c27185a50b6206d41d2801d006a02847ce8a9b1546001454a819f131605dc1c5839114762d2c52b40a18886113c1d280eb01420d245f48af881d70004221844f074a181c3048131099a) (ReplayFast.packedGroup 6 0x6c420641b7860e00ac2e28d8f030106c66bc875b0d5906662e3845d07f9060e183830d0616171c6d6843a82bb1bc40ae4181880610a4202417d831e0a5410281b51aa6010400e417582ea33441a38cdc82eb0d441a58cc682d710a4213815d8bc210320a2c2c508d6287209ac59d0e62348a099c2ab1f2104c622c8df703cd01361628cc880071ac436d86a91a2e0b3c2398459074a0132000c0030001003e001800e807f000c01f40e38006038a097c003049904a60018242813b000c04e4127800608e2074c003036d0286001815c80af000c074403580060842011c003025100860018126803b000c011401b9c0e1872001c02100060af400d4003806a00740ba8131025e000c03884cb0eea3cbc13783ab192500d61628021825e04cc098800300e205ac26084b90a4616ac0da8021003a05d43ba876904ea1892010c12f000604d4061822c803b1dfc098812f000601c40b58035056e00842d58f788007000c25c84cb026a04bc15f80c3070a3ba2001c0a100ae05ac0ba800303da20f40ef87ff028a007440881390972132c13f82e31aaa186440883af0b9620da0a2c0a102d6169413f82e31e2d02860b584c1006a0adc050817c80af05ac25c84cb02ee174402b84c1026604bc41f88110302195c0a28c3b027237a43f4418180ae05dc41f84b9099617440a28131025e30ec6378167194105f60b582fb03b105de07d88b480af05ac26084b90262132c097805716e6195c0bb84b909961754175417982723af20bbc5d107560e8a078c43d0239015e0bb82e904fe03c407b82e902d6130409884cb026a18e423281090526015c12f417781ee22d20bac1eb000505ae0ba80350332000c0b5417582d6000c0f5877e82d704c40978b7706e2130425c829882d3116423883cb0939058616c8d28828b172440840ed831a0732055ca13069a33bc1a88b9081032d7c63b8c4502ca2e0203ac5411be638fa039c5e1004d01be75487471a2e38d202ec45d00a7372c35640518e9a1d4c34886b31c91006e15f80c300362762027c271071d013622c825c807b0b9c0e9403380ba00ec2778414805f1cbc08e402d845206c2013cbf7005a2d3c0138072805b009c60a803d17ed00a6261855c804f009c5f8802917f605a45fb4029805203f45a74029804e2fc40b58bf6804f05845a7802717fe01d45e8803317ee00bc5d8804d00521afc329806f02ee0d1c5f5835f180d00a65fb802d009e3a24014404f82c22d3c016807517a2141c0138bff09ae0dbc5a48c1f01020c740bb8391068e2fac5cf8c07008201ac0e0402f805a05845a7802717fe01d45e8803300c614cc1ad8c1b180e0d1c028806f0c9e1ae418e8c1f005e00a40bb80ed17d62e7c02081c0805f138401685071d2900b60b08b4f181e00b40b08b4f0cc22f5c027802717fe0d3c03a8bd1006601bc32786b9063a307c747802f173e32bc055402f804e2ffc017805317d600a411481450aa2157a0b0c1bf17d62fdc0ba836280eb01d407c8b4e80eb01d45e480ab82c22faa03ac0f9169e00b60bc8bfa804f009c055802d00ea0dac5a7417983022fda03ac02700ea02ae0558c1482c305dc5fb4075830a2fda016c027005a2fec03a8beb02fe03dc5a7407589e2089a016c17d0059009e0138bf6807b060c1b14027804e2fac278803d00ea2d3a013c02702f2305203ac02700e7061460a402797ee009c6038357174a2fc40b0802d98aa2faa013cbf7004e2ec45e881c3181e196c1b38b9f005a075c5f880730cba0c145f540738cb62e7c039836709c60e0c1ce80750051075e32d8b9f00e60d9c271816117d63a7432e8029070601d603a86550e4a14947518c1a83870cd41b4802717620ec40e184e31899070e5d88bf71836070c0eb88ce804f08340318bf105e6009c5f5420d86462fac5fb820d17e205a40b58364866b140419a4365969e0d8e07e8bfa86470bcc5f88bf7060b0db40bb8b4e85e705845fb42ed88b2172439e8d6e85d70b147c142e584f617b2134c271001908ee2398e1a810300cc040420d800a314a0e0c005176d0236046823a837f00145e940af873602ba0ddc2671b6505b623c8da282c70c8c0dd415f82463402087c1ef1a71027e141820c803f1bb43814015831e2672006c4af0921000e3b4800302be058a001c09f002a1da40df82c1001a007c00181c10edd000e3b781331ef2154c25c8131001a007c087842505ce35540ea80a915a6000c0b68b2a821f3de429a8553021e12e42658465132604242e883ab016a09a417282e305ce1f0c3df87c905da183c3a6869108910b96006801f1aaa02a459f4269907e21943ef887d06ca0bac6c2845b0f0a221a087c10f083239d4232899305c604241d580b50f6609a4176860f1c861dea134c8311022208422f87868383364c16f80a9075906fe1bb8768813f027c3b4415f858610d204fc1e50efe0adc7bc80210aa214d40de813102be1ecc3bd81bf0eae288c04f859f06e106fe31987a71a8a1e6a0afc36305ba0c042d5801c8043058c1bb40158ed200540e082b71ef200842a88162813f057c5e581bf190d008615b8f79026604bc0d9808b05ca1dbc01082dd098e12e404f85588043131c25c85590a6a04c4010880d0ff2200c3fe82b108be184c3a38d1b1a2e09a45f987570f763d2479042698c66079c40540218262))))) (q (q (q (ReplayFast.packedGroup 6 0x62c03688f8847318cc03441d9800607644a0422f85be063c7668f530a6a3c020ecc45911ce06de0988d6f11f2347c0db41c388b20b7c240818f002a3d4c4918703009624b2001c003132624f2001c4810006250430281d9127e39a448481c3117a18fc68588f912463afc381870f1d6e3e1a0e1ce6912120b6c0e18f0683b3000c4a08605057e0b6c0de890903860a04783826b117a18fc47c41c38d621b6c7d08934837b18bc0e14003837a24fc734890900061a520dec0e508b206f424082db0f4216140cc890909e60974717869509aa1aa468d8d171d32189c31485bb09f20ecc12a41d7856a18cc0e1c27d0e89066616d8e270226031c0cc88f8837f345c68d82c1011624b433a8f2711a624fc2a98d5282f3342c45e8271043a02d4393807d03d605e20dbc8e70eb2199c35587051d323d3c117808f121224f415c82dd1a4615941808633127e349436e88d31b1222f20ccc5d90192028a0c0cda71e6505ae03e80b502f5011e162804709da06dc0bd415d81be35c4044c0850112007209dc4e109be0baa072c15d047205ac3d180e50eca3b0412f8780808f011c5a6813b05d505ae0cc823902ba1e8c0df816b016a11cc08081810f3905ae2398307061a0c2c45a88411d821cdc20d87e108a611a403e810110ce1a7c365816a833308e4174847303320c3418581c303ae22d443f8455134a18e455541d788e602d43ce8307061a1154120824e838708e40ae81230f4606fe3b28d8505ce070c0df8770838722d43da41bf860e0c3405a879d0f2e11540df8df8836f0cac175418388e20d82072c4750202060c3ce40bf87ee039405f873482bb06643d4815d03861e3c0ec88b5016a1e7472681b683871ed40e181d7047211bc3c781d9060e0c2c24789d70e0a1dac36682c113aa0e4a11cc1990f5107661e3879683af1ed406181c30f3a0bec3bb41c38332116422f885e836304bc078416b8dce21ca0aec16b0f6a06c422c815c836306644468199140e20740d8887a82330b9c04e81188363117417d4181860e0c341858455060905ae2348d35116a02d40b5815d053206c422a82d505b2070a0b5c199060e0c2443d881d0b9605740b582390301070e41387d5025220220e0c45907be35ba0dfc2430eb103c617080f10e6d06de183830d06160cd20ccc199038611e40df82bd08ca00fc1a641998386070422e845b08f206fc15e8309061606640eb81d910ce00fc03481b70fa2201437280950ae61b541e041d9857a070422e81991f1e1ed20ebc8731f1e21520ccc1c108ba116c0df8199057a108c18381d710e6215415d802b0e1a13b466641d7838611e40cc82bd06120c2c0eb86e50daa0ef41dd808f0ace3b0c0ec87dc83af070c0e0845d08f2066415e83090616075c37a86490776159c0db888e83af070c184816a838706fc0cc82bd0382070c183834708ca00fc39b82b90fb202d40eb845b08ba216c444861f005621b40ec85c50dae0c7c0c041d783860af401f87d90202119439b80b503820c1c186830b060906fe15e803f063a06fc0e181d70fb10c760e081bf08ba05720dfc2bd0c62070c1a5888883330af40e081c3033211740df8631111200fc1a541bf8382066422e87b5057a00ac2e282bb0332114c0e0845b0386108c18383090e6e02d40c086e50dde06fc0b5885a837f187c3c4831d0f2d06660cc82bd0c62070c0ae888903ae0c8a0aec15d051a0a620ccc3c30386108c0cc884d08ca129c24281bf0f9906661e18465094e12142368199069b0af40e08307061a0c2439b82b9016a317c1ff86e50dde0d3420681010bce1f120ccc2bd0382070c186830b10da1f641e683c50202220c42d843b1f1e1ba40cc8888869b0c3418584790d3d07060e18877038206c43ea434b83621f820e0c03f038220e21a3c1c308f21204191c03f0fb10bce28c85fa82bb0c34184830b08f205720e1c2f306460f0c15e84830f1e1e74230803f094e1d94318810103861ed2179c32307860af4241842305e6119475887ae86470c8c15e8307061a0c2c2328cbf0e6e01f405a879d066b116c107c393041e0ffa191c3350dd61b243c782bd08ca120c211830706121e241aa851906461eba19ac79d057a119439b80b5060e0c341ff818108ba171401587b4864718cc1f184a683330c1c186819883b311fc0ec42bd83821e02114cd2307663a620e0c1c1064608a43cb41c184be07043d782bd0c5a1ed215ec3e308ca129c24184ab057a22220e0c4650382108c183830910c2219c16782990c5a18146b888b5141e216c0578713090611442088cc68647108c3c4431d879a1eba114c3cd08fa0c24185822880030b046c680830212021c00042fb860e0c34708820d8b9a36fa0e0c41f041a0e0c15e888305f60704444862d060e264c45a8de3103203ec1388cb4860b30fc1ff42fb857a21da106c58507060832179c3d30792211a106c2e90f2e11f410642bd859e0a6618683090bc238b423c8f08844f1a2c113425f83821e72126c3c91bc1090e18f83fe84731bbc372420d86120c2c3cb87810f5e0834114cf270ace1b62113c7591c59084639c85fe841b1e5c3c783c90f5d0766184830b0776159c3d741d7820221dc0e1c48103050706183830d0b8e11746df8ea8837f040423d830d06120c2c0aec68b02b9060e22e8182836311ec18683090bc2) (q (ReplayFast.packedGroup 6 0x11fc45a8d711cda0b1448a8a0f07ca02d403e85c509ce264429a854500ee38742ea82710046006c14481e111a60b8c47c8e630bc6066a07bc993000500264a080031326239c0158909055a0b3c1388009114a121470788f903ee03dc46981c50d52079417840f78bc60b9c496811d1aae032479e875a801303dc4a080031326239c2e4802b121209c416784651a160b0401a8d8d1246042449a80130012117c05a838d1c22388c3a381f71a2e23e4691856503ca234c0c782e3046d03de45e802b12122504001899311ce09c4167893503d60e32016c53b0cf900ae0018cbf1b16049c4a086310cfe00ac7408303005a0b7416f822b11f2234c07b82e51c3a05641cf41278006362c05a89931cfe24d447388f90b9a11743c340758bc606ea007cd611259000e49e800300ea234c00789090246229417381271282181445a8e6d058a04a41c280bb013a046409781931cb60a9c1118c49122a0bac2d08d62824f24b4167847308b2049c45e817711ce09c42e481eb071d05de50383611245049e0018123114a24b42398d0b024e248c49a88e701630f1c188408b81d205f2007c93d0572022c4a0800f11ce04c40d788f8801f022c49e807511a6003c45e82df05720c040bc8634811724f403a88d3001e0e14794893f057224b41e7856711ce22f42b1813903da35ac61c802502760dbc292400f81162504685892308ae11cc49683c70386003c247408b85be05dc6b64075927a11cc00181991212048c452808b12820ab405888bd031a078403a88e703ae23e469b893483af36c40478d5b125901d64ec8a0700fa01d449140b18006048c452893503ae239c0588e1083af342c49182d91de234d44ec843d010604bc08d808f125a06f62b983c71bfd022e1c288e7055206f445e81e104e21d2404586a8837b24d422a84731a16248c49681a59bf20f1c19c4199927a11cc0cc893f03ba1d643af8d1f0db606944a0845900aa22f46858e731245069649e8199127e07743af86db08e6069445e8d0b12460f543348934834b24f46b8807d033224fc0ee87591afe06340f1838511ce0abc09c81a4833324f40de88bd1a16248c22b8ef31282070c0cc88e6838711cc68188f9126a171c0dfc26d1c2d06f6239818d02f2239c15781bd12821c8417082dd114a23e40808e62837b11640ccc0b11add05e60bc8941031318bc115830282f30acc68188f9126a038e6eb8d5f03cd02c63a3808b9a2e37e44964003800611f4496400380062294045893d01620d14484808d05ce234c071893f029a0aa41c288e681c7000c452808b127a02c404682e711a60d14484851701c622f20a6c2cf03d2343c0fc40e3838624b2058c003114a022c49e803f12122504707814d11f1022e0de808b0162038c45e8909127e122c496818908ae3a9c49140e381622424045893f03321ac436d824f126902c6045893f037a11ac00188a505c21cdc6ba8e6d02f2342c04189231d7e1c0c68b81dd03ce234c47c818f01c6074c058811882f324b445e81d90ace0f3c17c87090e6607b46a7408b83b224b40de8003114a075c2a882eb037e242404588d305ce0f740c781d30676088449188e702f2012a0ebc1d703b3115449a41d7800622940de81bf121222f449681c311a60b9c0eb8923078e3bbc2b2814483af06f400188a5116a02ec6b88e6d0232021409741c3859e0aac6fc81e11a1d06fe0018f3f114906f64a081bd1f2a2422045c18b011506f649a8459036e0ac471388e71a0623e20dbcdd71afa093a0ccc1ef04ea0a020c5c3c70ae63bba0c4c3cf0ace3bba0bcc70f0d663d3a045cd0b124501a66be804a8007000c46981211259003e3828def11cd000e0018069001e22f40cc800f117a3ca40c4400f811605e449f800f05be0764740893c82f30b142a883dd05d630d46a9408b811622f40c5808b117a0b140de8188811718140c7863f1cd20cec47c890902f2145c49e8eaf1c4d01a6001894100d222f4045819983da24fa045c8bd011606244738239127a11640db408b8116062e49f81ef1cd22422045c08b031307ac484408b83ae24f422c819880d32504001806911ce0ac40c4893f001e063c16f8f530e8e399c491808b045e32fc22c893c83132504001806911ce0ac40c48909031623e46998e111269062e0c782db05c63d4c354828e8313070c11c893c80d30b042408e691212053447c806902f307c449f414d855a35346868f3280d3063c171863f1dc6080c27d815501d1003e0f889088007120416d800311ce01a448482a905ea1aa435586af1a36345c6bf868f0cf63c8474c86270c52032404785d90aca05e44a0846b058a003c49e82710bc623e438c8153029a062401a88bc801f000c034890902f2250424082db11ce0aa417a86a91a2e18a42b28d1b1d32023c79080c90c4e1abc33d86ab0d1e35fc162846b0c0a176413881e711f21c640a681530312003c45e4189827206242f9821d1e363af20bcc2db11ce242415482f50d56347c3548179031622f20bcc8e712120b6c15482f50d56347c3478d7f1c7e248c2e48178831706fc50d892280d3000c0c580690c5e24fc120863103b224f2120c8e7117a0ae409c856317c5076616f8481031e0cec7a989230e063afa0c5c2b90006239c4a082b103b224f411c893f03161b7445e418b85be063c77186711532) (ReplayFast.packedGroup 6 0x5d606f80d502e9073e50089d30b8e273a0bac1cf1ae100ce6858eaf02ea00cc021848b1d6a1c3c359827f051208b4115825f1d5e3ad438786b30e06345c6fc8f4f11c50a262f1807e84ff0e14019422d9e9e236a0bac1751a16240c22b80330086122c71388ef04560a220bacd0b1206115c01986050086389c477863f0511058e090893280d323cc47b88db11ea01a470840bf92420f1c4954097920e243c70888dc8067108405f848b0c72342c76e80431b5611cc14c84910e061c1468d8d171a3e0a3c75c8f210bb2032414d827f02c6030c6d582c104f208c404b81ff04b608b47b88033188e2d240ba8d308537389c4778f9511fd02fe047848b0c72342c76e8043053202fc13fc55f04fd0a6623984910e061c1468d8d1f1d320a3e451889b1d5222aa05fc043017d0a262398907120624140ad88c884ff373c610425f9e9e231212ac45908aa24ea0b1c2c109da058a0bac1750a11090e38786b31f1105c606f8170839f020c0e7422b8582063c1718177045618ec48a8a0f0aaa1752115c55107ba0bac27785d4837f15446a940db922a0bac2a8863a817f342c1c28edd1b0a0b1c6d580db090e070c05f8d3513b210fc041801d00ca3bf406340ab879e2282021c0ab091606fc0218e29042308ac31a4043837e0b04685804302462434483890307aa051c48788b51ae20e1405a807d04222372021c1bf0582342c021889f1152228c1ea8147115622d46b88385016a01f4108889684830dec482422b8a2639a416f81c3031e22d46b881d3043702ec0ea42118b96115424584730c7619a450787050a6a39ba0dfc0ab008606fc3388e690a263bcc130821b115623fc6e7822b0bc6084210dc0ab037e39a42898ef30086097c338826108e6086c11587471c22236c6e78e168457144c1608e6905be070c0c78d171a46159476b84b102923c940d9421b912e04c444c41bf8156063c1158123120e06fc48788b5070a0f742a880b511ba04dc17585cb09de17542e081d305c623bc0f381f704ce1d64347821a837f08ac09189071a16240c05584730b8e090469a84430c7e06fc4774241920e237418883d108422402115c043058202ac0c78d0b1136227c451822b1d5222ac1c285511e560baa0b8c0d50039051e1ea84570b8e14e46dc874d0e9e1d4437486d10db6123c218842f072a1a2470940ab81560b0406082410156342c021825508ea05c4779827f028e234446b866905b61c0c68b8d61119d051e68580ab02e23bcc13f804304aa11d47578243028e24e2121cd0b015605c4779824304ff108426c4243815605c4779804304aa11d433487031a2e34941214171815639fc0b8825f9276239409888f682e3010c05582551cfe11d40b880ab1cfe097c47688ff0b9601d603a81e684bf010c0558e7f1a16097c47083d104db1084003425f8842001c1e8813111e505c612f831102e223fa12fc17111b5097616b8095037909566858eaf113e225412a8ef3115211cc1024255912e342c75788ab1ade1d1c68b8e7f08e6353444c42439bf224c2120cd35070a030c13e820113b210fc21e8083003a037c07f805f083a08d61df85bc845f09cc28d8d3e84571d4436d88a1044b11c41e38668816311c405840ab808602ac110c12311462254685889f08e622840adc3c702b637e2055c0431a16226c46482d7120a025405541c59206243c1888057878e2412021c4870582010c173818f023e047404d830f00ad010e760804280f7020c03d84411a1102ae4648903037a2412021cd850536070c6d580db1a160b0471084870916010c055827f017e0e1469a80c313b218e421f8083084200741f38065083a3c2c11a8e9b1eea16e2055cd85053636ac06d82c1044a010c6d58e211cfa122c6c2829d090e02ac1158638815708842af822e808736ac7108e7d0916342c31d81c504fe0fa421080fd09b2010c2948c9f015613a20e2cd85053a0a6c6d580db0582121c0e28225818603fc11684210449071668582c104420714117cdcf16da330a115cd0b058215442358d7105d60bdc0da808309de0e046fe422188d635c45078915015e15546fe420583ba0f5419c40779da201dc15380298446312417584b50051075611b8d63189101b6036817701420752101c62d095507ee077871a83b3172c301408d85ce023204fcd7f013d051648a82eb0b4205120ebcda71d69073e043801c804315542a4802082a311cc0a8409d85ce063c16081c3005e046404e812f088e047a017c0d3017600ba0e2cd131e550186149806083870b0478641bb9be21be20d8cd5f1c21066e04181b08333146c139860282fb0acc0db41798bc63ea2060c0c1010e106a0bbc6071b350006232800081cb0394702415981ca1a820abc0e50c81049e04780c90e3503de04e837e809f02d410e402b9a2e3ae42ec8d1b1e42032412d815319ea081404440238b92013a007ce7d02ae019c19e40098a3608741398e768007000c015890901ee239c1548009127e008c45284851c1e23e416782630bc6003c3ad87610d321acc3718eb30192073c46940238056242407b88e7059a002449f82a900461d8435981fa804700ac48482cd0012003c49f400981ee239c001802b121224b40048e0f11f224d423e85e3135900260018009125a145c45e862d0056242407b88e70552118c30288a50202))) (q (ReplayFast.packedGroup 6 0x2b4321415f84aa11d40af8f67012a24ac0db8932835f09fc355416188b211544bc41218242287a0a7c3a105d502ae05588a881e31d6c6bc8e3881532314043c00b010e02a422c8a07112a040423a88cd11a203c40198e7f0006231c14380cf070e3512078c8cd06ee22b200fc01f16ad02a6043800b01e223240918a0712ae254c054895481e3021c7ca88c8810f0e1446c400b810e002c4628b671191003e1c088d68017002c04388dd01e20adc170803300060bf40d7826105ca236c00785e11dce053c3ad8c710c8e03f46e4860081e3002c07888eb067e021c46e8ec1000611bc457818d03ba15a43ad81611af2023c6d8833d11b603242f38e0911c903c6005808711ba3b0400182e10572239422a85e11dce1d643ad831f1af2382406480f1023a0cf405a843d06b63a5c7c788ec867f078c45741dd83ba23aa0bcc1e302f1002e0438b670015089636d86d31a2a123a005c385140e27ec23982d9001600cc00180450bc20cfa005c0c31d8e10f43398385140e276423989fb008a002c6d58003091e1c0c3828d171a3e360c11289e2872315cc034438f8b8a1e121c1c4710796123a1bfc26b06fd05e623985690a7a39aa0adc5ed02f2009a043c087118a0e140ad4381879e233a0e5c45511a1056e04388d9055a34d421e88d10ce6038c4634087810e238c2388df90ae61d6c3ae87611af21a0c35988e502b6072c4708d0b115d0dfe2f28d48810f0e14043423f96ae38c4381408786fe00cc0018a07010e09e402b81e5055a08fa1bfcf67140e276469a843d0ce6015c0058dab000601bc11f837d83c222ea005c00b1bd9015e499892900ae24ea11fc06f1a5a09ac47b41cb88e60b2c0f0818d02c2023c6d58db10396039c00188db047a08fc704437b8bce360c37b8e0886ef060c4674087818627647638087010610f4097811b1e5a03fa1bacd8311ed0a565038eff13b1069e1a0869b13d105ce1578e5902e503962b6857101c905ce78a81a682cb05945ae8c5902e630b20b3c295016505960b2816702fe2da20b2cc7f02ca2e4a1b8c9d11985033e1f880cf1c71085e15485e3042e359c690434b85b60d2a1b7c64b03b10b4669382d082db0abc0c6816c86db0b6c1ab41bd837a1d62021c2c508d6394c021436b8bc236cc773416d8ae605b21b4c68f0d56039a0fec1011a2e00e475c85db03f90d9e2a585d486cb09e40994363859e3d72099c1ff172d03163598271026502f605e80c5003904b62358d35141e2f5448a412b825604b401c436188f217846a08d7b1bad0a161bc857305090d5616d81c685e317241588052850b116c2f083f10d3a18aa141c37908fa040416d82268427084c71641eb83d609d41784249820226120e6c18d03c212041aa412784d61c443b086b30eba1a0c3ad86990bc63acc1428283039a049c124424d86f2159c126435f9c5a1d547a142f38d5a17843ad864705e50d6e2e38d42844f116c113435788b60c4a1a5c56906f20f241a543558ae602540b0434d84e2039a1a5c0951bc10c161e4847f060901b6792806c852f0a5c0c98ed0844f0fc411343478bca0bb20d6c53b00aa37c40d643458ebe1b6c144848e85a70b4c2f2840e865f279419789e0827b1d1c09e874c8677253c0a3894c83170f1c0c541d788ae075a03fc5e100fd0cae1ea848f0e061c1468b86d50656241219cc8fd03ba231a19ac0b5019203c2195c3790ace35746b083bb08120a3434543239b060c8a039c5ed00e50c8e7738950863b07b47ad4185830a2d7218ac2ab055222ba187c48b1ea10c3619c837a86172dec487430985c6374a045c005011506462398457092101b60c78d99032200140364307828e22ea168c2d1029e3d92182c1e3031a0b5c1bc856b0d090bee22b86db0d4e3972161c573181906f616c89de809711c4025415d85b206f2025c457009503b60f180ec81ab03540ae41bf858606fa17cc033000509de23e827685ef0b0c2a88620853b00cc45b422b8d6605ea112c9eb1c7e260a0c5c2d7045505ee16581e11e0d052e22b818a81cf0aac18a40a99d5235f41124069926215a4467405788e6056a022c0571205010e0a58045008205ea019c033008601a4714408b831e022a034c0331cfe00cc03480431d8239a416f818f056e039c6e38f5f01520a9c1048211896a12f40c7829d1dad039e019804300d239a416f818f056e36242bc85a101ce35cc0da80411bca3c3a034c0330086122c10840438066010c728803305f23bcc01982b70086317c03442d585aa0bda021c033056e0be40d7862f04aa010c17d8d59058e3684713830191ea15cc46342fb80660adc17c81af0c5e01a6021847304aa342c713825500d223fa17cc04300663b0421080a5091614a41ae83eb175a302c28e8d3083a3115c0e842f785b2231a151c56905450b764a38d2511550af61be88ce857704ec29040218c0a283c235801b004109ee13d825a8117054c04582a6853b05242d081b481cf0b7c0c782b701ce0a9c2bd85a109f5022e10381550115028e2de80a2853710f45fc4299896a14aa0dcc5e3138d06ce0c782b71c5635ca0c8c1b909d606ca03dc19100f508ae04a822a83a30f540e8428f91e20f44479403d831e00f2144c289079e0f1c493428992620f5448f427f9a3e0a3a12fc8c90cea2412116c933078e24a2115c4750cc9) (q (ReplayFast.packedGroup 6 0x36ac001800b1ae201f42f688bb1242234416a88f7015a02140bc85e7168218bc49c408591760214468402f805e00a4005800f1256234449d8df906e61d62017c0290016003c23988bb125623446fc87610d660364001802f079e24e47c7834d120d03666b8807d116a02d47608e21010b241c06c88f6805f37e43af86db0ae6123c112842d011e36c40564029801e034c01c8019117624ac49081831275006606982e70c0a22d42358129058a02ec7688193054e320c0a28028801f003c00c800b005e02140018dab1c42023c23980e302620c44210828e81c724cc46c815d125102161f8800b08e60214116821f05620d840798335038900be007804d1b56000c6d888b5016a0064005845501ea0b546c18301033d0066007825900060064239802f0bc2087c0e282b901c608b46b482ec81c711cc18881f3126500be01c88af11c623840c188ec803322d473680ef005d003e0718dab01a600642348d850526042c044805900c60424760800f001600e4245855f0c72172c6458b9d01f605bc66140e3801e034c005846908e6115401c800307e2172c10f80e30e6e02d4079878505b22362071c0971e062322042c47308aa0c4446c8331126501ce03485730ace235a007c0d3001e000c7608e2100e62324459890511de15cc0be4073801e000c45a80bb1ae202246d580651c42121c0838085025e02d416280d3001611cc22a803901c6123c1e180f70a9e3bdc7a084210afe01ca07bc42106b9038e22a87030e0a345c18f8f850bb210741f7829e801f03dc45a80b501a6002c22a81031f1e038c05c800e81eb03d43ac40e388e6115407141038172232207bc0d3001611cc10f40d3820e00bc06980f7025d00be1738119023a02ec017844502cd038e071848e81eb0c7c1fd40e386520fea06cc18d03c20aa4131836901ce112435585c51afe3b3c17540958b960252066c3a911c9031e3828045091d02f6131836281730b6418940ad91ee06f41ba409b9c42000a04ac26713d10206133834680cf172c133836a80733b6c01c404184fa376a01ccd35087a082c033800b05ce03d41c2820b00ce002c50389d91a6a10f4173811f1bda01045a580390ce6122c31c8f23052a3dc4701808080cf00e41c28a07012a11cc1528066810f0aac0f54067817a123a01cc2b5041609f40568a070136182c04a820b00ce021c01c840708de39fc05c80c7054a123a05cc15f1295019e305848b00cd026e13e82b50416026c056cddb0015026e0568095801a02541c28123121e241c45982b301c60d944774095870a082c24580670072021c16b8a071cfe025401d81171255025645888ff042623ca033c27d01360c0a01dc0cd06f500de1e7856702690036105800d001600e42378385006e05840818490806f0e1412a820b001a021c01c8037017209e40ff838508de1244387803b0d661c5c0bd85c507b6230a01bcedb041609f4006808705ae00e47438113012a0334061803700ce23d205cc0d908aa02e447b40d985ae11bc089849101b20334387822b11dd040e3818d171dce021a06cc2d70226033445840c78e061c1468b8d1f018e38fc4b28d8312e1031e4b38d8312f502f613f8704806f2f6407f400d870a003401b8e69016700ec23a889a80cf030c15f81ff04f23c4a006c06704aa09d4006406781860afc1748067006e30ac05e82e9016502f6130896303fe3c4a033c38500ce09f413080bd08ea34d4503845309221c1468f800d0616240a05ec06704fa098401b8c2b0166226a006c475059a3d9c00640b3835e0a0204dcf1d0c71019e78e8133070a122c31c8b5117fa030c07f816f030e2fcc0338c1680e7310414d833680770564487403785ce01cc0ff80d9006e09e42a6825702aa36143398db1088a026c05e80ff0166046401d8df5046501ce1738d8500e6000a033c0671b3901ce203807281733b240668d1b0e062d5c21482d2814725dc02a894c80b7345c19140398006031c054800b0146016c08280390312030c4ec807d056a09f4019825d05ae0404499818b117100e60058033112602a4005818905b2276403e80c304fa115c15a82e9031a22ac71f854100721d343a788a3024a10e421b81030dd21b442e3866f072e384c32f8319017104160b182d7020209f415a8033070a030c4ec807d020a251c460818b831a00e2082c03303160414183418b8066230c182893282c7276403e838500660ad4455833b020a22a202dc0c70146068401980a90016064422b818b117202a422b800b0322062c1c2805a807300e471f405b80b6058a01cc2b30a8200e20c8c033031206443828d1f1a390686063827d09160e1473d40a3818e281c13e82b5070a030c4908929053a0acc07188f303fe0384051405b8f260acc02d412188ea06a42158455024224ac2b583cf034106a616b8e87012a01a427e417d85b20b440cf415f9bf21d6468f88931df6228a082c18d03c606ec02a40398e8e1d3c01c868103ea3b7c0d540c78006031c08280a905f20e14091815e820b281c0be890300660afc0618105070a01f4459830b0a821d4402282fa82fb0e144874159916605f448340c7940e02a400580ad070a3dcc44f8033057e030c082807d1eda228c0d48892815b0e14455405b831a0b5c23a81010922044c71380c71b42016c38185df0bb615bc29f803902b2) (ReplayFast.packedGroup 6 0x48446b81cb05790366486890303a22322065cf691135031e0918896801b342c00640bd88de0c4205bc45505de0fc412840b3921e03bc48340ad8066009203ac0750005026e17c8024812f07044554091923e045c479407f855e01fa040c12f023501d6237849c80ab0aa40f28b7e805f07dc017404f9a16009201cc45d06b500861608020806f11e44cf401b8c0e006a015c1c10005009601288bb004a02442e58075005639fc4584025805600dc01c88e5004a012c49d81311cfe23da025c2b9116a35c43178f29016a01f45078c5f11a214d44c688f6804b00dc01c88e51272009436e893a804b00e4021803712722394025831d116a35c475780b5091a04e400480250b8a053a025c0371272003c451892b08ea0f3c1864037809e10840158037000611bc01c80550b0a1154007809701360c4404081010166012a040c0811cfe226204dc2b3112e373c02940979156026c4764055815a013c01c802b00aa040423a84210572000c05b8097021a02d420d807d035902de22a88eb1df6051c3a688e10dd211a46cb835a815b013c2108039006e23b402a802b0006026e04980bc812f11541f8810d062202d405680ca80ab11540078039012e0acc2e380550e9a1d3c3a886910d021b6c04d88a90a7639e204dc4550136258204bc037001e22aa01bc02b131e00da043c897112a263444c40378072013c00788b5016a025c01b80a3116a02d40434037818e23ac28d803711c5025e44b88a9010b172c004404f88aa003c01c8085000e227446f8475055e172c24881b70e0a2474347804f11690216015800f0072025c06c80b71b9e021206ac64703b1021623a80d500ea39fc04240d588aa0c440a880bd9cfe23fa05bc45511da373c65b87510db60e0c47140978056003c01c88b51ae202d403e8097016e3e3c05e88e0816f22d405a8d7100fa025c22a80e3016e22d405a80bc816f23ac47083d708ea123c3818d17116a02ec6b880890d5a02dc75c8151000602a42ec88db01aa054c13d40e3817a225a06cc897115605a445040cd915600ec47f40cb8e96249a063c1ed11d5026e04d895c816f11cc15181a3000d02ce1f880ad9c7e1d1c4af80ac810f11541fd86ed0dc9012e08083f108de172c16d86ad0bc21e143ac875b0ebe02dc18f8d790db60ff44cf840d0cd2032c13b84a88057012c459804b018e003c0598087019a012c01589f9018e00e4239842109221c1418f88dd120e24042e583d1062e0cb40b58614810f031c025802b13f2003c04384910e06345c00180390d5a021c24887070c8e000c4ad89690b96178413985fe819b00ac0258902818f012c063890f0056240c0c18904818f00ac0258d71001e22d405a89030072031c0668906818f241c48184570006021c46e83fb063e031a068ccd30cf2318a05ec5cb04e614741b7821c8127172c13381a6810f11bc23a896a80ff06340ef80d88097024c043812300fe02f402582cd0246090a05ec07f0121024e03f802b116d012e02588b8812300e4457408780fe003c449407f80fe024c22b80390122048c04386b10db6012c4714087859a021a03fc07f0126003c01c889703ae3d3a03fc093001e00e444b827100fe22ac68e85410b921d343488c2b017901fe007809300fe22d46b888a3019b02d403e809704d902f609c8172815b083471f409788ae0f4418b80970e0a123c218842f041d025e366831f0665024e049802b1d5e00e404888e0812700ac007889e81230aac1668123015901fe001800f08e600ac01c8eaf00fe048c44b8051843e228a015c0911166003c048805100720334239889b11ba00ac4878459012e1d1c3a886db092602f4482402b81260b1477b85c511360b6c38187051a36345c3478e991e423ae46918e2d03ce023c06485d90aca000c477825f0e320b8c0a98d71043a00ac04480b504961cfa066c00f012211cc028890d113609043af86db0127093c4834091812201440078893117611d4166824f0072090c457409181c60aac0288039019a101c0488093077224aa049c70f0d661ca474240918072024404980d10d51024e23a8039049e024a068c0bd0929024615587030e0e1c3c0c086b30122024e7a788e4812311d41668d1b022a345c0cf83b71f0a0404155812b0122024c17a8e85092e115434f83f507e60344331815701ca0c6c09f8f4f03fa17d42fb819d09b9033600186ed0e060bbc06640ef86b20bba071c051001e00e423988971e9e1ac436d824f1145014600780511166048c44940a38842000a028c051014600e4083814301c601f4483890f11ba38443a786810e9a191c34885cd0272157c1398ebd1886180c07e818481c723744878727012e241c05a874d0b9a27ba051c0510072028c46e8905001e22d448380b508aa172c16d878501c5028e05180518246003c01c889701de22ac1558c2b027209bc028807d11460aac708838d0e9e0a2c61b40518e4e228c05a85cd00a23842077c123114211cc45a88a3016a11542e5821f01c7000c210800707061c14347821c8147003c44d40558072015430880a30b9a258206cc1f704ca072205ecd1b1a2e08a2056c47504d1026e23889da810b23d41e588f0805f09940ca4029855202f2007c00f005200bc042800b11762484468893b05b204c4109809b11ed02160078029005e013445a80b51b62)))) (q (q (ReplayFast.packedGroup 6 0x9444a847b005d00ae01580251156011623d803d843e24ea015c03d08ca00ac012820b0c5a145c6b88915141e02bc27385d50b7e11b4193821f06f900f60058025114e11ec01dc00b043e24da015c025005611e4017c21f11a100ae012847900a200f423d8027843e24e2012c02b004a009c46c802b004a009c15c80330c66317c01d896712ea15cc017403b857218cc62f88ff022e24ca019c00b1289009e15c8f8f0c5e317c013889508f2040446688cf11a2231c1bc845b019d009e45a82b90c5e317c6b88a0f1de614d405a807d0416009c0438892804f040415c862f18be101c2f688b5122a088c3028d71141e065c15382c71de63e3c23c80910066012c2f08285004e01fc47a40339172045c45840258056009402280330076270c4df89590b960bcc21189b0807700ac0128045006622ac022802b004a00cc6bb807d1a16040423c820b128e230c16e82af03c61d646e7803a806711a40198736808b00ac012800b08d21cdc05a8d0b008a27044de808512fd01160058d7700fa342c4538101001611e449b8943117e07e415781e30b961d6401dc049013e0daa012c02b004a362c05a803b008a26fc4ac836d136d011601580250076362c05a82d9008a25cc1ab8978808b00ac012803b008a289450b834b144101162e5827306d500ee6c580338c6203ec18140258016251445a80b5001624dc46a8025124900ae0158033001a080c48740339a163a34052889b014e23244828073178500ae48788b5001f02d4007402588b602e2007c90711360db4481400d9216002e005800d001e0094019800302460274451802b00de22aa015c02500160274015400b808a00ec00580251a16013c46788d101622332027c0251a16011422c8033000611bc027892b034a2482027c03b004a0b04022800b0066000c708810d0e8e02d468b81091b0637e421e867311e9011600780250066000c11d80250066003c1748d0b1d5e000c237848b0eb21d7c18f86db091e08b405f88b51e0a036a01ec1e9064d00ee006800f04420092015c00d001e048c01288a30066000c2378385043e031a007c02b001e009401980030386342c01d8069001600f405a810d017e1164012803300e900f60cd841a807700ac0078045004a39fc7348d0b0066000c027805700b60094019800308de116401e88970076236a01ec3f11c2200f43a3828d1c61013e012803300060adc6ed82611cfe39a4685846f08b2123c38187050e0e345c68f864706ea384414381b91c8d01160128d0b005600cc00180451cfe015c027805b913e00ec4794057804a342c05f404f808a00ac012800f1cfe182c019800308de11641f8804f0152015c3ac831f1a3e016c2e28dcf04fa34ec6ac405b87fa0e2c3064057804a00cc7738002809f0fc4708803d0e8e040402d4045804a00ac0078033000611bc22c8e7f091e1c0c68b8375017a3b9c054402b801e0094027809d120e342c01980031136040401d88ef008a00aa027c0251a1600cc001846f08b2240c46481a5120900f670885cd027900ae01280330006241c1f88d0b12060b042378459017a123c46e87030e0a030c4ec869f1a3e08c403e85c50c2a0e24306400f801e00ac01e808b00d22364027805681170094019893b000639fc066403d921e00ae0158ef3004900ae01e802b00d30274012402b916a02d4235889b120e0b6c015403d91920b6445a80b508d6241c015c455004a00cc17b838f0005003e015803d128e11cc027800f1dba24a410288d8807b243c015c02b004a35c445a80bb009e0e147368e7f007a0b7c0c781d503a500f6012803300063abc23983451b060ce2015c90d08e6009468580331d5e240c19580028043172c0cc4005818609e44c080050611007e0c782e302ee02840c782e302ee35940aa808b01d206d2007c30f0049003600f800d004a026c04e802b001e39a40108896801f0034012809d091618e404d846f004a09542488703155a003a015c01f001a009404e809b012e008616d8255047d007e00f800d004a026c0108605001a009404d809d04a6003c3818eaf1d69003e0068d1b1a2e003c31f86ad112d007e00f809b001a0094010c09d0041007e00f820b058a11ac00680250aa20bdc0c78f2a803f122c31d801f013500860278eaf16ae1c0c012800d05be063c7a98e7f1efd007e48a8a0f09ce082c2ea85c11c3a039417787031a36345c012800d007a063c01082e3001f08ec065400d8136003c203800d1cfe056a007c00f001a02ac05b8024801f013c00689b308de0a2424987031a2e122c1f480a7181a01a44648f2711ad0036007801f001a002c760802a803f013c007800d00160364077860b016624ac0a58920801f0034056800f1d82000a007c04f001a02b416c80e3001e3bcc00f40e38916029c1f4828907223032056c00d015a036617c800e815b0034056800f009e02dc4878929029624ca05bc00d0016082c23582f70b8a02dc45a40ad809e029c239800d0016122c06c83e905120aa40a682c3126100360068895001a0b6401282f9047e115c685889e803f3b7411f400d801a0954056801f000502ae05488d101de2362006c0e301563e3c006854f05d6171401282f9048e02de05a80b701cb23941d4890681c702b400182db1d5e08fa055c47301c622a444a81f90ebe1b6c055849481c7) (q (ReplayFast.packedGroup 6 0x23dc1338e330042109c78f8976804307dc13382190681006e00d897d12f2259c23c85cb0a3609cc69e401b8d5a1d6c34c8647068223f401089f2801f362c16f863101f60bfa004c00f04e2002400d85c908f20b3c72f401b88f2087c008802f006e24ea004c47b001e09c400483210075003e004800f0562172400d801111de226c01e80d308be240a00dc6ad05e21d6c22e86990682279a007c02b004e002600d80090056383c017800f0b9209c423d82cd1cbd003e008802b05c6003c70788ab002200ac171800f0089006e0158e0f1136015c008802b00120b8c487800f88ca0b1428b82030c5a0a5c00d891506ce283a004c5e1080e00242f6800f0c1618dc2e4855f1a0d003e01a80090056012c0278947001e24ea027c271064223fa025c011011a00bc138832108f600ee10f88f6806b00240158027802223bc4878267011a0c8444d400f802223fc4558095059202743a080c5118500260048027001e01bc49c400f801e009e01580090c16157c31b81cf1c1e226c013804f13fd009e6108e0f05e6108c0034009801200ac7078027006a14444bb4027801211ec01380358012003e0f88326801300ac707800f0012280c4b689ff1ae2172c01a4009801e00ac707803b12de25a44a488b50b9602d4004403b807600aa01ac8b5017639b4008840700960224028847b00690146171854d01ba0a841038099046d012e01588b501760b14302801105c6119420382971da204b40bb807907f2126c228403b920e172c17984231201003e0158e0f08ca0b04685800f021100d6130803a8057002c474800b0022101c01a82b900a200ac7948ddb13a2157c2f6804b04c20174030856300b604e463040618022014404e806080bb002c203804b00c627da02dc00b0562261c4cc85cd08ba00f2015c02b006a004415c805d0ac60144032800b0c16274402d855f0966265409c8c5c805701740288011006a0b7c015806581a60182031c4791c29018600588fb126e024c453402b801600ac09689448057105c31a802b116901760288011006a0ae416f818f018238a40d9841700ba0a9a009c0131b8e3c3a02ec18f0c6a086c45a405b80160ac44cd8999045e375a028ce7f006900ee2f082db1cad00e6005894301a6229c166810f1a1622fa01bc09d003100d60058479006d004600880351326231401a8993002200e401f8d8b016a00ec44b88e505ae071a01dc039006a00fc4c9801111da225c74188db022e238a01cc03500a2383c01c805b002200d402882cb1c1e264c47688db007623ac0f481268073182c02d82ad006a264c00888db007209ac45781e106c5016e01a899300222372028c051006a264c00888dd00a701bc4724051806a264c00888ed112e2374080847b05ae23943568759063e014445781cd11c5014645a80b51a16145c47088eb044e116c0ed81e906be0e2470f4039806a264c00888ed08ca0b04685810911c2373c47280b508be18446de8038807b2fd4308403580162354008803d00a6004401e8051005200d2029c2e11ab2009201ac00b002200d2028c00b0ce610f469a88e8807b002c49b803d0016229c47d80f11c8100a60168029001900f673f8011007a009415f80c3046200b42e282d908ba003479a8ee0807b002c01ac025070a2512016c00b126d00a6005837f11f5009600588e8802300b4468802d004a0044014837d00b900962038025005200f4707803f0022182c10585ed0bc200b42af81cf13ce26244fe8b3b02d900b6012803d005200b423284850e1601840844011804a00a401e8465007e383c242860b04160b0468580350386042400880d70102018c032805100a6016a02ec2b11f15016e49088f708be098c12240538bc209c46a44051880e17b42af81cf0bc232245ee8ce3084603ec197823d198100f600588d50052002c01e8ee68093384449b403d8eb20d4c49b403b88ca12146b88e6d0c5a145c0a089150732283a015cd71058a11ac03b40298016009401488d5007e234428888c8805300940158465007600a401e82c5116a080c28b8e9703f500f623c803c805300a4685803b009200aa014c03b005611940128e0f080e17b42f080490582042405380b508f201cc59a8029135a2482014c4790596014401481e912720a14498405186ae23da024c025007e012201dc025005600fc70788ef00ce241a015c00b004a251423c802b006f00ec485402b80160b6423c8937116a02d449785730bc2172c31587590eb61d7418f8d790d06350c01b845b0192249419e8d0b1f1e023c45f80ed12850096012802b005f11e40284025805600bc01240499d1a0c9a017c2710b9211ec158821f00a61ab422f876112421acc68588d101ce22ea015c02b1146009402d802f009100ae024805b057200ac3198c5f004a013c468892b022e23da02dc89b004a015e483804f88ba0bc2024c20b004a0ac4005860b13a20124453404b801627d2024c00b00ba24da017cd8b005b02d4086402b804a00ac44a88a9114611e40d881f8805700ac012802d1192362c46880b506a900b60158025005e32fc6c5807d016a11ec0248d0b0562043449c802d11750126158810d127233f4490402f80560094483845d121a11946b7810d0e9e02d4340870b021201f41608e8d1166063437c402b804a002c2e48943126e08bc70840258056) (ReplayFast.packedGroup 5 0x14544748009001e24dc06a874c8023001c45a813b1cda008435e8011122a283c70e82bb0b5a03ec0094011800e004417585ab0c75004600380211c3a04ec2934007803603f400580230042005c00280010006157c4e88011184233fc5ce800706a205fc06840119c42096400880148037008c00b80090035008e00b863880333d8c0124017916a03ec00588b5017600140218d710002000c01180191c4236ac00889c9009a022402c8016804722d407c80010006001445a80bb0042011c73680431ae211ac302800900460f642098079003a01ac5a94023800e174a010c0010145006e005855f06e1005e6198f3716dd004e004800b196a32f45c0834f12310046005890b117e078446a4009801623a4138890a800b00140048e290ce239fc16082df031e030400080031d82107c21080fb002e22d431a82a70422004c10440098002000c20f800b002200140608001000610840048ef31cfe157c4e88a0d053205243a1807101fa0592004c00b0002000c00284210012157c4e8801a8023002c002800913a2157c060800100063b0473f80a500f605c4008401f81be03e402f8109087e147a008c00b014a0d244538011179a04445ee401b8182342c00080031d82006a004c0051de6342c000800308420fb476080a5014e002200dc00b064a0fb40188529182633b4667800706860d3c66d8b991725005600588e911aa242c4a288fb1a6e24da008c00b11aa229c336892e801f002c47480491289002600588d5124a250c453840b125d00160008003083e002c0048639000a02740c782c111d2242c4a288a7125e003c13885c9002a249422f8d6f0e8e345c6ab8d230abe23ec2b28cc305c601b2007c00b000a00244a288e912160b3c4a18039124a117c0f880228013002c006800504a600040018175013a0b0447488a7055209c4497847f01b6171400483dd037e04dc2778083042e007c47d4009801624bc23f82cd124a18ec4a183e9079209342b38bdb02223542002c00b11d22354485892f1bf21d8435980548003000415f8011008200044c98009006600141b28028800b00240008993057e00440c78005005200ca004c385000300440158009000200fc6c580b5001e23b444b835511c9000601080010012014c4764001804200ac0008d0b040600244758315115e07bc13a8d2c80030024000802100360b3c47688e1042622ba00dc02b001222d405a84230035008600488dc8037238446f88e5059e0c5c22d835e8003004401580010012006c471889711c2239423b82cf0491006e4ad89cb139a0a0c4e7400980120044015800f1b1602d411c803f1cfe006c15885c9021a))) (q (ReplayFast.packedGroup 3 0x7407f8235003d003e23e800e802709e400d400b8002107c0014009804200cc01288b51ae202d403e8009002e3ca400a800b000a0042005c2af0032099c0fb81ed0a3604e414882150a6a1a3c175873b0b8a002c2fe4009804a00140088009002603ac00c4021805a1174012801900123cc400940099d82002200dc1ff0002030c15f8385000626042de80e104b603fc2108c4a8017002c1a44019801623ea00bc00b11a9005600589428027002c4534011801622fa007c00b125d00260008002800f0004001841f000a001c004800f0022002c62b855f13a200646314011801218e4007c0f91169002600380110016) (q (ReplayFast.packedGroup 1 0x40084007801e00140198019001a35343ac8d1f1d5200b2002c3850007001c73f80088003030415b800500020e1406189d904fa000c041820102e2) (ReplayFast.packedGroup 0 0x580010026000a000c007005a0014019800f003235343ac8d1f1df6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22465 : (runProg 6 (evenMask 217) (s22465,get4 s22465 0) p22465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s22465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R Z5736 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),(R (R Z7452 u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4668 u106 106),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1468 29),Z6216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7622 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4849 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6556,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z7844,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨(R u20 Z1006 20),(R Z5436 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1920 u103 103),(R Z6838 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1342,(R (R Z5821 u103 103) u106 106),Z1342,Z1342⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z7487 u64 64) u80 80),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3209⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),(R Z6328 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2473 108),(R Z7675 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3593⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4869 u8 8) u72 72) u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1737,(R Z6628 u64 64),Z1737,Z1737⟩,(R Z2675 u124 124),Z3813⟩,⟨⟨Z1111,Z5521,Z1111,Z1111⟩,⟨Z1966,Z6951,Z1966,Z1966⟩,Z2868,(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1370,Z6016,Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z7516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z4809 u8 8) u72 72),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6408,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2514 113),Z7730,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩,⟨⟨Z927,(R (R Z4892 u8 8) u72 72),Z927,Z927⟩,⟨Z1818,(R Z6709 u64 64),Z1818,Z1818⟩,Z2754,Z3864⟩,⟨⟨Z1155,Z5577,Z1155,Z1155⟩,⟨Z2003,(R Z7110 u88 88),Z2003,Z2003⟩,(R u113 Z2928 113),Z4204⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4607,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,Z6096,Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z7564,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3422⟩,⟨⟨(R u76 Z548 76),(R (R Z4829 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1582 93),(R Z6480 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z7792,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3690⟩,⟨⟨(R u20 Z990 20),Z5243,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1853 108),(R Z6806 u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2785,Z3886⟩,⟨⟨Z1203,Z5653,Z1203,Z1203⟩,⟨Z2068,(R Z7398 u80 80),Z2068,Z2068⟩,(R u63 (R u60 Z3005 60) 63),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4395 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,Z5757,Z1304,Z1304⟩,⟨Z2203,(R (R Z7460 u64 64) u80 80),Z2203,Z2203⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u78 Z291 78),Z4687,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1473 29),(R Z6248 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7630,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3555⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4853 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z3761⟩,⟨⟨(R u20 Z1011 20),(R Z5457 u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1930,(R Z6855 u64 64),Z1930,Z1930⟩,Z2843,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4488 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,Z5956,Z1348,Z1348⟩,⟨(R u45 Z2298 45),Z7493,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z4780 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1501 29),(R Z6344 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z7683 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4874 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),Z6668,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2679 u84 84) u124 124),Z3821⟩,⟨⟨Z1119,Z5542,Z1119,Z1119⟩,⟨Z1974,(R (R Z7070 u80 80) u88 88),Z1974,Z1974⟩,Z2874,(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4560 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,Z6032,Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z7531,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335⟩,⟨⟨Z512,(R (R Z4815 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 Z1554 29),Z6428,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z7742,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩,⟨⟨(R Z933 u84 84),Z5211,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,(R Z6779 u80 80),Z1825,Z1825⟩,Z2769,Z3874⟩,⟨⟨Z1169,Z5593,Z1169,Z1169⟩,⟨Z2033,Z7165,Z2033,Z2033⟩,(R u60 Z2959 60),Z4210⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1418 20),Z6128,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7569 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3463⟩,⟨⟨Z556,(R (R Z4833 u8 8) u72 72),Z556,Z556⟩,⟨Z1606,Z6496,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨(R u20 Z994 20),(R Z5261 u106 106),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u108 Z1858 108),Z6815,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u63 Z2796 63),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z1210,Z5658,Z1210,Z1210⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7405 u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R (R Z3046 u124 124) u127 127),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4426,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1323,Z5779,Z1323,Z1323⟩,⟨(R u108 Z2217 108),(R (R Z7467 u64 64) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z315,Z4716,Z315,Z315⟩,⟨(R (R u29 Z1483 29) u61 61),Z6272,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7637 u88 88),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3566⟩,⟨⟨Z729,(R (R Z4859 u8 8) u72 72),Z729,Z729⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6592,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),Z3765⟩,⟨⟨(R u93 Z1076 93),Z5469,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z6862 u64 64),Z1943,Z1943⟩,Z2850,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨(R u45 Z2303 45),(R Z7500 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3306⟩,⟨⟨(R u65 Z440 65),(R (R Z4801 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),(R Z6356 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z7688,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1787,Z6684,Z1787,Z1787⟩,(R u113 Z2713 113),Z3826⟩,⟨⟨Z1140,Z5549,Z1140,Z1140⟩,⟨Z1984,(R Z7080 u80 80),Z1984,Z1984⟩,Z2883,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4576,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,(R Z6056 u88 88),Z1395,Z1395⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7542,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3353⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4819 u8 8) u72 72) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),Z6444,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R Z7758 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3675⟩,⟨⟨Z962,Z5223,Z962,Z962⟩,⟨Z1834,(R (R Z6792 u64 64) u80 80),Z1834,Z1834⟩,Z2775,Z3878⟩,⟨⟨Z1193,Z5603,Z1193,Z1193⟩,⟨Z2041,(R Z7200 u80 80),Z2041,Z2041⟩,(R Z2994 u124 124),Z4219⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4636 u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u60 Z1426 60),Z6148,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2384 45),(R Z7576 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3471⟩,⟨⟨(R u76 Z599 76),(R (R Z4839 u8 8) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1628 u64 64),Z6516,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),Z7808,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3718⟩,⟨⟨(R u20 Z998 20),Z5279,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u108 Z1862 108),(R Z6821 u88 88),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u63 Z2804 63),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R u20 Z1219 20),Z5668,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2084 45),(R Z7421 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3051 u127 127),(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1330,Z5803,Z1330,Z1330⟩,⟨(R u108 Z2224 108),(R (R Z7482 u64 64) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3197⟩,⟨⟨(R Z325 u8 8),(R (R Z4772 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z6304 u80 80) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2466 108),(R Z7661 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3575⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4863 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1730,Z6612,Z1730,Z1730⟩,(R u60 Z2645 60),Z3774⟩,⟨⟨Z1095,(R Z5489 u106 106),Z1095,Z1095⟩,⟨Z1954,Z6879,Z1954,Z1954⟩,Z2859,(R (R (R Z4020 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4527 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1360,Z5996,Z1360,Z1360⟩,⟨(R u45 Z2310 45),(R Z7508 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6384,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2510 113),Z7706,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1813 u103 103),(R Z6700 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2748,Z3858⟩,⟨⟨(R Z1145 u88 88),(R Z5560 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z7091,Z1996,Z1996⟩,(R Z2892 u88 88),Z4194⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4596 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,Z6080,Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z7554,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨(R u76 Z544 76),(R (R Z4824 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6460 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),(R Z7775 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩,⟨⟨(R Z984 u84 84),Z5233,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1849 108),Z6798,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2781,Z3882⟩,⟨⟨(R Z1198 u88 88),Z5613,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2052 u8 8),Z7312,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z2999,Z4231⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4652 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1442 76),(R Z6168 u64 64),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7607,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4843 u8 8) u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1632 u64 64),Z6536,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2586 49),Z7813,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3733⟩,⟨⟨(R u20 Z1002 20),(R Z5296 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z1873 45),Z6829,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2820,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u29 Z1260 29),(R Z5718 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2133 u106 106),(R Z7438 u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3067 60),Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1287 93),Z5748,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u44 44),(R Z7453 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u78 Z281 78),Z4679,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1469 29),(R Z6232 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z7625,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4850 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6560,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R Z7848 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩,⟨⟨(R u20 Z1007 20),Z5443,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1924,Z6840,Z1924,Z1924⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R Z5845 u106 106),Z1343,Z1343⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z7488 u64 64) u80 80),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4777 u8 8) u72 72) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),(R Z6332 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2475,(R (R Z7677 u64 64) u88 88),Z2475,Z2475⟩,Z3594⟩,⟨⟨Z787,(R (R Z4870 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1759 u106 106),Z6656,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2676 u84 84) u124 124),Z3816⟩,⟨⟨Z1114,Z5522,Z1114,Z1114⟩,⟨Z1969,(R Z6974 u88 88),Z1969,Z1969⟩,Z2869,(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z6020,Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z7519,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R Z4811 u8 8) u72 72),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1535 93),Z6412,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z7731 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨(R Z930 u84 84),(R (R Z4894 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R Z6712 u64 64),Z1819,Z1819⟩,Z2757,Z3866⟩,⟨⟨Z1158,Z5582,Z1158,Z1158⟩,⟨Z2030,(R Z7114 u88 88),Z2030,Z2030⟩,(R u113 Z2933 113),Z4206⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1414,(R Z6100 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2358 109),(R Z7565 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3424⟩,⟨⟨Z550,(R (R (R Z4830 u8 8) u72 72) u103 103),Z550,Z550⟩,⟨(R u93 Z1590 93),(R Z6484 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z7794,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3691⟩,⟨⟨(R u20 Z991 20),Z5247,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1854,Z6807,Z1854,Z1854⟩,Z2786,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1205,Z5654,Z1205,Z1205⟩,⟨Z2070,(R (R Z7399 u80 80) u88 88),Z2070,Z2070⟩,(R u63 (R u60 Z3006 60) 63),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z5764 u103 103),Z1307,Z1307⟩,⟨Z2209,(R Z7462 u80 80),Z2209,Z2209⟩,Z3158⟩,⟨⟨(R u78 Z293 78),Z4688,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1474 29),Z6252,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z7631 u64 64),Z2435,Z2435⟩,Z3559⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4854 u8 8) u72 72),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),Z3762⟩,⟨⟨Z1042,Z5464,Z1042,Z1042⟩,⟨Z1936,Z6857,Z1936,Z1936⟩,Z2844,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4492,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,Z5960,Z1349,Z1349⟩,⟨(R u45 Z2299 45),Z7495,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z4782 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R (R Z6345 u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u106 106),(R Z6672 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z2680 u84 84) u124 124),Z3823⟩,⟨⟨Z1120,(R Z5543 u103 103),Z1120,Z1120⟩,⟨Z1975,(R Z7073 u80 80),Z1975,Z1975⟩,Z2877,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4564 u106 106),Z88,Z88⟩,⟨Z1388,Z6036,Z1388,Z1388⟩,⟨(R u109 Z2322 109),Z7535,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩,⟨⟨Z530,(R (R Z4816 u8 8) u72 72),Z530,Z530⟩,⟨(R u29 Z1555 29),Z6432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z7743,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩,⟨⟨Z934,(R Z5214 u103 103),Z934,Z934⟩,⟨Z1828,(R Z6782 u80 80),Z1828,Z1828⟩,Z2771,Z3875⟩,⟨⟨Z1170,Z5599,Z1170,Z1170⟩,⟨Z2035,(R Z7169 u64 64),Z2035,Z2035⟩,(R u60 Z2962 60),Z4212⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4624 u103 103) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u60 Z1420 60),Z6132,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7570 u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3464⟩,⟨⟨Z557,(R (R Z4834 u8 8) u72 72),Z557,Z557⟩,⟨Z1614,Z6500,Z1614,Z1614⟩,⟨(R u113 Z2555 113),Z7804,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩,⟨⟨(R u20 Z995 20),Z5262,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u108 Z1859 108),Z6816,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2797,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R u20 Z1212 20),Z5661,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7409 u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R Z3047 u124 124) u127 127),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,Z5781,Z1327,Z1327⟩,⟨(R u108 Z2220 108),(R Z7476 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z318,(R (R Z4769 u8 8) u72 72),Z318,Z318⟩,⟨(R u93 Z1484 93),Z6280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u64 64),(R Z7640 u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3570⟩,⟨⟨Z747,(R (R (R Z4860 u8 8) u72 72) u103 103),Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),Z3767⟩,⟨⟨(R u93 Z1082 93),Z5471,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z6871,Z1946,Z1946⟩,Z2852,(R (R (R Z4017 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4520,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1357,(R Z5984 u88 88),Z1357,Z1357⟩,⟨(R u45 Z2305 45),(R Z7501 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3310⟩,⟨⟨(R Z455 u77 77),(R (R Z4802 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1509 29),Z6360,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z7691,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z6692,Z1788,Z1788⟩,(R u113 Z2714 113),Z3829⟩,⟨⟨(R Z1142 u88 88),(R Z5552 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R (R Z7081 u64 64) u80 80),Z1987,Z1987⟩,Z2887,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4584,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1396,Z6060,Z1396,Z1396⟩,⟨Z2329,Z7543,Z2329,Z2329⟩,Z3359⟩,⟨⟨(R u76 Z539 76),(R (R Z4820 u8 8) u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1565 29),(R Z6448 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z7767 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩,⟨⟨Z979,Z5226,Z979,Z979⟩,⟨Z1837,Z6793,Z1837,Z1837⟩,Z2776,Z3879⟩,⟨⟨(R Z1195 u88 88),Z5606,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,Z7207,Z2042,Z2042⟩,(R (R Z2995 u106 106) u124 124),(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4643 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6156,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7577 u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4840 u8 8) u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1629 u64 64),Z6520,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2575,Z7809,Z2575,Z2575⟩,Z3719⟩,⟨⟨(R u20 Z999 20),Z5283,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1863,(R Z6823 u88 88),Z1863,Z1863⟩,(R u63 Z2807 63),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R Z1225 u8 8),(R Z5691 u106 106),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u45 Z2089 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3054 60),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4448,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1331,Z5807,Z1331,Z1331⟩,⟨(R u108 Z2225 108),(R Z7484 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3206⟩,⟨⟨Z340,(R (R Z4773 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1489 93),(R Z6312 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2467 108),(R Z7662 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3579⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4864 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1732,Z6616,Z1732,Z1732⟩,(R u60 (R u20 Z2646 20) 60),Z3778⟩,⟨⟨Z1096,Z5499,Z1096,Z1096⟩,⟨Z1960,Z6881,Z1960,Z1960⟩,(R Z2864 u64 64),(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4532,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1363,Z6000,Z1363,Z1363⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7509 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1530 93),Z6392,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z7707,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨(R u20 Z897 20),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1814 u103 103),Z6701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2749,Z3859⟩,⟨⟨Z1146,(R Z5562 u103 103),Z1146,Z1146⟩,⟨Z1998,Z7099,Z1998,Z1998⟩,(R u49 Z2895 49),Z4198⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4599,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,Z6084,Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z7556 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩,⟨⟨(R u76 Z545 76),(R (R Z4826 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6464 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),Z7784,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3686⟩,⟨⟨(R Z985 u84 84),Z5236,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1850,Z6800,Z1850,Z1850⟩,Z2782,Z3883⟩,⟨⟨(R Z1199 u88 88),Z5615,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u8 8),(R Z7376 u64 64),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u63 (R u60 Z3000 60) 63),Z4232⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z4655 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u76 Z1445 76),Z6184,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2395 45),Z7608,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3512⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4844 u8 8) u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1639,Z6540,Z1639,Z1639⟩,⟨(R u49 Z2587 49),(R Z7816 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3735⟩,⟨⟨(R u20 Z1003 20),Z5301,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 Z1879 45),Z6830,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u29 Z1261 29),Z5723,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R Z7442 u80 80),Z2156,Z2156⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4387,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1292 93),(R Z5753 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u44 44),(R Z7457 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u78 Z282 78),Z4680,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1470 29),(R Z6236 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),Z7628,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3543⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6564,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R Z7851 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨(R u20 Z1008 20),Z5444,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1925,(R Z6847 u64 64),Z1925,Z1925⟩,Z2840,(R (R Z4009 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z4476,Z35,Z35⟩,⟨Z1344,(R Z5848 u106 106),Z1344,Z1344⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),(R Z7489 u88 88),(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4778 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1497 93),(R Z6336 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2478 108),(R Z7680 u88 88),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3596⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),(R (R Z4871 u8 8) u72 72),(R (R (R Z798 u8 8) u12 12) u14 14),(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨(R Z1760 u106 106),Z6660,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2677 u84 84),Z3818⟩,⟨⟨Z1116,(R Z5524 u103 103),Z1116,Z1116⟩,⟨Z1971,Z7029,Z1971,Z1971⟩,Z2871,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4556,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1381,Z6024,Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R Z7521 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3331⟩,⟨⟨(R u76 Z499 76),(R (R Z4813 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6416,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2516 113),Z7733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨(R Z931 u84 84),(R (R Z4896 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,Z6723,Z1821,Z1821⟩,Z2762,Z3868⟩,⟨⟨Z1161,Z5588,Z1161,Z1161⟩,⟨Z2031,(R (R Z7117 u64 64) u88 88),Z2031,Z2031⟩,Z2946,Z4207⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1415 20),Z6120,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7566 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3460⟩,⟨⟨Z551,(R (R (R Z4831 u8 8) u72 72) u106 106),Z551,Z551⟩,⟨(R u93 Z1591 93),(R Z6488 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z7795 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩,⟨⟨(R u20 Z992 20),Z5249,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z1855 108),Z6810,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2787,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),(R Z5655 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2073,(R Z7400 u80 80),Z2073,Z2073⟩,(R u60 Z3009 60),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4414,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1309,(R Z5770 u106 106),Z1309,Z1309⟩,⟨(R Z2210 u44 44),(R Z7464 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z296 u72 72),Z4703,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1475 29),Z6256,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2450,(R Z7632 u64 64),Z2450,Z2450⟩,Z3563⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4855 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6584,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨(R u29 Z1044 29),(R Z5466 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6858,Z1937,Z1937⟩,Z2846,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1354,Z5968,Z1354,Z1354⟩,⟨(R u45 Z2301 45),Z7498,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3304⟩,⟨⟨(R u1 Z420 1),(R (R Z4799 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1504 29),(R (R Z6348 u64 64) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2498 49),(R Z7685 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6676,Z1765,Z1765⟩,(R u49 Z2682 49),Z3824⟩,⟨⟨Z1121,(R Z5544 u106 106),Z1121,Z1121⟩,⟨Z1978,(R Z7074 u80 80),Z1978,Z1978⟩,Z2878,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4567,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,(R Z6044 u80 80),Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z7540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩,⟨⟨Z531,(R (R Z4817 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1556 29),Z6436,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R Z7747 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩,⟨⟨Z936,(R Z5215 u106 106),Z936,Z936⟩,⟨Z1830,(R Z6787 u80 80),Z1830,Z1830⟩,Z2773,Z3876⟩,⟨⟨Z1172,(R Z5600 u103 103),Z1172,Z1172⟩,⟨Z2036,Z7170,Z2036,Z2036⟩,Z2965,Z4215⟩⟩,⟨⟨⟨Z141,(R Z4627 u103 103),Z141,Z141⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6136,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2382,(R Z7572 u88 88),Z2382,Z2382⟩,Z3465⟩,⟨⟨Z564,(R (R Z4836 u8 8) u72 72),Z564,Z564⟩,⟨Z1620,Z6504,Z1620,Z1620⟩,⟨(R u113 Z2556 113),Z7805,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3715⟩,⟨⟨(R u20 Z996 20),Z5264,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1860,(R Z6817 u64 64),Z1860,Z1860⟩,(R u63 Z2801 63),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u20 Z1214 20),Z5663,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2082 u72 72),(R (R Z7411 u80 80) u88 88),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R (R Z3048 u124 124) u127 127),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4440 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1328,(R Z5792 u103 103),Z1328,Z1328⟩,⟨(R u108 Z2221 108),(R Z7477 u80 80),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R Z3183 u61 61)⟩,⟨⟨Z320,(R (R Z4770 u8 8) u72 72),Z320,Z320⟩,⟨(R u93 Z1485 93),(R Z6296 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7641 u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3572⟩,⟨⟨Z748,(R (R (R Z4861 u8 8) u72 72) u106 106),Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z3771⟩,⟨⟨(R u93 Z1083 93),Z5476,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R Z6873 u64 64),Z1948,Z1948⟩,Z2853,(R (R (R Z4018 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4524 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨(R u45 Z2306 45),(R Z7504 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z459,(R (R Z4803 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1527 93),Z6364,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R Z7696 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6693,Z1789,Z1789⟩,Z2734,Z3830⟩,⟨⟨(R Z1143 u88 88),Z5555,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1989,Z7086,Z1989,Z1989⟩,(R Z2889 u88 88),(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4591 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1406,Z6064,Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z7544,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R u76 Z542 76),(R (R Z4821 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6452 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2527 49),Z7770,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3680⟩,⟨⟨Z980,(R Z5227 u103 103),Z980,Z980⟩,⟨(R Z1839 u44 44),(R Z6794 u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2778,Z3880⟩,⟨⟨(R Z1196 u88 88),(R Z5610 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z7285,Z2044,Z2044⟩,(R (R Z2996 u106 106) u124 124),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4644 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6160,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2386 45),Z7582,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1630 u64 64),Z6524,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2578 49),Z7810,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3721⟩,⟨⟨(R u20 Z1000 20),(R Z5290 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u108 Z1864 108),(R Z6826 u88 88),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2810,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1254,Z5693,Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R (R Z7430 u80 80) u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3056 60),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1333,Z5809,Z1333,Z1333⟩,⟨Z2241,(R (R Z7485 u64 64) u80 80),Z2241,Z2241⟩,Z3207⟩,⟨⟨Z343,(R (R Z4774 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1490 93),(R Z6316 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,(R Z7663 u88 88),Z2469,Z2469⟩,Z3589⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4866 u8 8) u72 72),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1735,Z6620,Z1735,Z1735⟩,(R u60 (R u20 Z2648 20) 60),Z3810⟩,⟨⟨Z1099,Z5501,Z1099,Z1099⟩,⟨Z1962,(R Z6882 u64 64),Z1962,Z1962⟩,(R Z2865 u64 64),(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1368,Z6008,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z7511 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R u76 Z488 76),(R (R Z4807 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1531 93),(R Z6400 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z7711 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨(R u20 Z898 20),(R (R Z4889 u8 8) u72 72),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1815,Z6704,Z1815,Z1815⟩,Z2750,Z3860⟩,⟨⟨Z1148,(R Z5567 u106 106),Z1148,Z1148⟩,⟨Z1999,Z7103,Z1999,Z1999⟩,(R u113 Z2921 113),Z4200⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4600,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,Z6088,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z7558,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩,⟨⟨(R u76 Z546 76),(R (R Z4827 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1580 93),(R Z6472 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2548,(R Z7786 u64 64),Z2548,Z2548⟩,Z3688⟩,⟨⟨(R Z986 u84 84),(R Z5239 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1851,Z6803,Z1851,Z1851⟩,Z2783,Z3884⟩,⟨⟨Z1200,(R Z5633 u106 106),Z1200,Z1200⟩,⟨(R Z2056 u8 8),Z7395,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u60 Z3002 60),Z4239⟩⟩,⟨⟨⟨Z247,(R Z4666 u106 106),Z247,Z247⟩,⟨(R u76 Z1451 76),(R Z6188 u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7609,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3528⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4845 u8 8) u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6548,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7835,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3737⟩,⟨⟨(R u20 Z1004 20),Z5308,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z1880 45),Z6833,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2835 u127 127),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1278,(R (R Z5725 u103 103) u106 106),Z1278,Z1278⟩,⟨(R Z2157 u44 44),(R (R Z7443 u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u60 Z3074 60) u64 64),Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),(R Z5754 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z7459 u80 80),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u78 Z290 78),Z4686,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1471 29),Z6244,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R Z7629 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3550⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4852 u8 8) u72 72) u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6568 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7852 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨(R u20 Z1009 20),Z5449,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1927,Z6848,Z1927,Z1927⟩,Z2841,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4487 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,Z5864,Z1347,Z1347⟩,⟨(R u45 Z2297 45),Z7490,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4779 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6340 u80 80),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2485 u80 80),(R Z7682 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z6664,Z1761,Z1761⟩,(R (R Z2678 u84 84) u124 124),Z3820⟩,⟨⟨Z1117,Z5526,Z1117,Z1117⟩,⟨Z1972,(R Z7069 u80 80),Z1972,Z1972⟩,Z2872,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4559 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1382,(R Z6028 u64 64),Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z7523,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨(R u78 Z502 78),(R (R Z4814 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1553,Z6420,Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z7740 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨(R Z932 u84 84),(R (R Z4899 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,Z6746,Z1822,Z1822⟩,Z2764,Z3873⟩,⟨⟨Z1167,Z5589,Z1167,Z1167⟩,⟨Z2032,Z7148,Z2032,Z2032⟩,(R u60 Z2958 60),Z4208⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u60 Z1417 60),(R Z6124 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),(R Z7567 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨Z555,(R (R Z4832 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1593 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z7796 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R u20 Z993 20),Z5256,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1856,Z6812,Z1856,Z1856⟩,(R u63 Z2795 63),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u20 Z1208 20),(R Z5656 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7403 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u63 Z3018 63),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R Z5772 u106 106),Z1322,Z1322⟩,⟨(R Z2212 u44 44),(R Z7466 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z300,Z4715,Z300,Z300⟩,⟨(R u29 Z1477 29),Z6260,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7635 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3564⟩,⟨⟨Z724,(R (R Z4857 u8 8) u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),Z3764⟩,⟨⟨(R u93 Z1070 93),Z5468,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z6859,Z1940,Z1940⟩,Z2847,(R (R Z4015 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4516,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z7499,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3305⟩,⟨⟨(R u65 Z434 65),(R (R Z4800 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z6352,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z6680,Z1770,Z1770⟩,(R u113 Z2708 113),Z3825⟩,⟨⟨Z1131,Z5546,Z1131,Z1131⟩,⟨Z1983,(R Z7078 u80 80),Z1983,Z1983⟩,Z2880,(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4568,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨(R u109 Z2325 109),Z7541,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6440,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2522,Z7756,Z2522,Z2522⟩,Z3674⟩,⟨⟨(R u20 Z941 20),Z5218,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,(R Z6791 u80 80),Z1831,Z1831⟩,Z2774,Z3877⟩,⟨⟨Z1186,(R Z5601 u106 106),Z1186,Z1186⟩,⟨Z2038,(R Z7172 u64 64),Z2038,Z2038⟩,(R (R Z2993 u106 106) u124 124),Z4216⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4628 u103 103),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u20 Z1424 20),Z6140,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2383 45),(R Z7575 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3470⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4838 u8 8) u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1623,Z6512,Z1623,Z1623⟩,⟨(R u113 Z2557 113),(R Z7807 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩,⟨⟨(R u20 Z997 20),Z5266,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u108 Z1861 108),(R Z6818 u88 88),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u63 Z2802 63),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z1216,Z5667,Z1216,Z1216⟩,⟨Z2083,(R Z7419 u80 80),Z2083,Z2083⟩,(R (R Z3050 u124 124) u127 127),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4444 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1329,(R Z5800 u106 106),Z1329,Z1329⟩,⟨(R u108 Z2223 108),(R (R Z7478 u64 64) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3196⟩,⟨⟨(R Z323 u8 8),(R (R Z4771 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1486 93),(R Z6300 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7652 u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3574⟩,⟨⟨Z750,(R (R Z4862 u8 8) u72 72),Z750,Z750⟩,⟨Z1723,Z6608,Z1723,Z1723⟩,(R u60 (R u20 Z2637 20) 60),Z3773⟩,⟨⟨Z1091,Z5477,Z1091,Z1091⟩,⟨Z1949,Z6876,Z1949,Z1949⟩,Z2856,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4526 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1359,Z5992,Z1359,Z1359⟩,⟨(R u45 Z2308 45),(R Z7506 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z479,(R (R Z4804 u8 8) u72 72),Z479,Z479⟩,⟨(R u93 Z1528 93),Z6380,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z7699,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨Z883,(R (R (R Z4884 u8 8) u72 72) u106 106),Z883,Z883⟩,⟨Z1791,Z6696,Z1791,Z1791⟩,Z2742,Z3854⟩,⟨⟨(R Z1144 u88 88),Z5557,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,Z7087,Z1993,Z1993⟩,(R Z2891 u88 88),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4592 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,Z6072,Z1407,Z1407⟩,⟨(R u45 Z2331 45),(R Z7545 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨(R u76 Z543 76),(R (R Z4822 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1567 29),(R Z6456 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z7771,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3682⟩,⟨⟨(R Z983 u84 84),(R Z5228 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1847,Z6795,Z1847,Z1847⟩,Z2780,Z3881⟩,⟨⟨(R Z1197 u88 88),Z5612,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z7305 u80 80),Z2047,Z2047⟩,(R (R Z2998 u106 106) u124 124),(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4651 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1440,Z6164,Z1440,Z1440⟩,⟨(R u45 Z2393 45),(R Z7587 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3505⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1631 u64 64),(R Z6532 u64 64),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2579 49),(R Z7811 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩,⟨⟨(R u20 Z1001 20),(R Z5294 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1867,(R (R Z6828 u64 64) u88 88),Z1867,Z1867⟩,Z2817,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z5700,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z7432 u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3061 60),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,(R (R Z5819 u103 103) u106 106),Z1335,Z1335⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7486 u80 80),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3208⟩,⟨⟨(R Z347 u72 72),(R (R Z4775 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1492 93),(R Z6320 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2472 108),(R (R Z7666 u64 64) u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3591⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1736,Z6624,Z1736,Z1736⟩,Z2660,Z3811⟩,⟨⟨Z1108,Z5511,Z1108,Z1108⟩,⟨Z1963,(R Z6944 u80 80),Z1963,Z1963⟩,Z2867,(R (R (R Z4024 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,Z6012,Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z7514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨(R u78 Z491 78),(R (R Z4808 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6404 u88 88),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2513 113),Z7725,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨Z902,(R (R Z4890 u8 8) u72 72),Z902,Z902⟩,⟨(R Z1817 u103 103),(R Z6708 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2752,Z3861⟩,⟨⟨Z1154,(R Z5570 u106 106),Z1154,Z1154⟩,⟨Z2001,(R Z7106 u64 64),Z2001,Z2001⟩,(R u113 Z2927 113),Z4202⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4603,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,Z6092,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z7559,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3413⟩,⟨⟨(R u76 Z547 76),(R (R Z4828 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1581 93),(R Z6476 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z7789,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3689⟩,⟨⟨Z988,(R Z5240 u106 106),Z988,Z988⟩,⟨(R u108 Z1852 108),(R Z6805 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2784,Z3885⟩,⟨⟨(R u20 Z1202 20),Z5645,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2067,(R Z7397 u64 64),Z2067,Z2067⟩,(R u63 (R u60 Z3004 60) 63),Z4246⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4667 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6212,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z7620,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3530⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4847 u8 8) u72 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1655 u80 80),Z6552,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2591 49),(R Z7841 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3739⟩,⟨⟨(R u20 Z1005 20),Z5426,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),Z6836,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),(R Z5734 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),(R Z7451 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22465 ok22465)
