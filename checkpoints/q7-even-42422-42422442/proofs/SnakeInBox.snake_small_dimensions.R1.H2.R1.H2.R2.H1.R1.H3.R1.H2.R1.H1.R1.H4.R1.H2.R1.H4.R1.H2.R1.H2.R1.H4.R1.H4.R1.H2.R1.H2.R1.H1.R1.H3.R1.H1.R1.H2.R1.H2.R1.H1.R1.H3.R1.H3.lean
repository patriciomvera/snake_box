import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s14025 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8560172030501967134728) (lf 1106053) (lf 1106053)) (lf 132504104607917) (lf 1810643) (lf 7527046284777389129752)) (node (node (lf 95118293049477) (lf 127553416003606) (lf 95118293049477) (lf 95118293049477)) (lf 4094074909) (lf 16175145161) (lf 8855392004271011168284)) (node (node (lf 118208171532435) (lf 8707836070477622345764) (lf 118208171532435) (lf 118208171532435)) (lf 963880284776317062) (lf 16577896681) (lf 9371954890327439704108)) (node (node (lf 7046897703) (lf 134156257230956) (lf 7046897703) (lf 7046897703)) (lf 131955422757064) (lf 3449251) (lf 139651667968076))) (node (node (node (lf 4630814725) (lf 129751499767816) (lf 4630814725) (lf 4630814725)) (lf 64324987297813) (lf 1843297) (lf 8855301930079440338968)) (node (node (lf 95668115988614) (lf 101166210285606) (lf 95668115988614) (lf 95668115988614)) (lf 8523341855) (lf 132507057823917) (lf 7527172388865490616350)) (node (node (lf 10330428896601853558792) (lf 101166881374256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 57729796874309) (lf 1720444884563640382) (lf 8265006135112823734324)) (node (lf 59926403915789) (lf 119311307415701) (lf 1008913529116033048) (lf 9372026969911710318676))) (node (node (node (lf 13355786375) (lf 8707691942095406694412) (lf 13355786375) (lf 13355786375)) (lf 1107989974287171734) (lf 1892515) (lf 8265096191712208519192)) (node (node (lf 29139004497941) (lf 129754720993336) (lf 29139004497941) (lf 29139004497941)) (lf 1441187619047669808) (lf 1144046262788374702) (lf 9371909846634584522782)) (node (node (lf 120958896808076) (lf 134152767569976) (lf 120958896808076) (lf 120958896808076)) (lf 128106595131529) (lf 3178789) (lf 8855446060660679245876)) (node (lf 61026049777679) (lf 135804116164759) (lf 954862087988478004) (lf 7674521149379438624776))) (node (node (node (lf 900803497552822404) (lf 7969669061156398088212) (lf 900803497552822404) (lf 900803497552822404)) (lf 516157) (lf 15369543845) (lf 7527082315773431414812)) (node (node (lf 6641530511650192507012) (lf 1900648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97926681115943860034904130) (lf 7852679253) (lf 8265042159511796252716)) (node (node (lf 88255274414894044026257412) (lf 9076734941847163109446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 114912724033677) (lf 3178821) (lf 8855355999663247949896)) (node (lf 4362477615) (lf 123709622509781) (lf 1144046257687216240) (lf 1114120)))) (node (node (node (node (lf 1597573) (lf 8560181037701221892104) (lf 1597573) (lf 1597573)) (lf 131954281685166) (lf 15101305045) (lf 8855211858086892765208)) (node (node (lf 774704907278172292) (lf 107762206408726) (lf 774704907278172292) (lf 774704907278172292)) (lf 499741) (lf 16040943819) (lf 9371954881531346681884)) (node (node (lf 7895918115861830975622) (lf 129753378816036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1646665) (lf 16577667257) (lf 105564793733166)) (node (lf 7046897701) (lf 14430150867) (lf 3441021) (lf 8855446073854818779212))) (node (node (node (lf 13221568645) (lf 8707529812508821061644) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424759956) (lf 123709823844560) (lf 7896107267041817853976)) (node (node (lf 5435940873) (lf 101166881374256) (lf 5435940873) (lf 5435940873)) (lf 17114341567) (lf 1080994218401956012) (lf 112160789856286)) (node (node (lf 119309428007049) (lf 129754184122416) (lf 119309428007049) (lf 119309428007049)) (lf 57729259970569) (lf 3187075) (lf 8855337974269622157364)) (node (lf 90673421238059478307602444) (lf 8117540287063797563540) (lf 900827138461597726) (lf 7674476113383164837896))) (node (node (node (lf 11208417415) (lf 82472901722126) (lf 11208417415) (lf 11208417415)) (lf 3825639449) (lf 8929278100447367282850) (lf 9372026936926361485336)) (node (node (lf 86321931657363) (lf 118760409858116) (lf 86321931657363) (lf 86321931657363)) (lf 869299194305118384) (lf 13577312605488510795824) (lf 7527055302971760164908)) (node (node (lf 12751986838) (lf 108864805060676) (lf 12751986838) (lf 12751986838)) (lf 8560262138234951729288) (lf 3391789) (lf 8855337980866691924032)) (node (lf 131403519221927) (lf 1108004270019068054) (lf 954873083104755784) (lf 82472499068936))) (node (node (node (lf 9597722763) (lf 114359142055956) (lf 9597722763) (lf 9597722763)) (lf 1564861) (lf 15638257863) (lf 7527172387765978988572)) (node (node (lf 7822230220957683957892) (lf 1998964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 117111747322053) (lf 16443547829) (lf 7822338316140471222316)) (node (node (lf 1026915284114751620) (lf 127556637229126) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8707854109071898083468) (lf 3391821) (lf 123158724870216)) (node (lf 401453) (lf 123709622509721) (lf 7379400274593406222360) (lf 8707610875103090622472)))) (node (node (node (node (lf 1597575) (lf 7969930263337716285448) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 14832803997) (lf 7822203197156533583896)) (node (node (lf 1171471) (lf 91270471270436) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 7584194667) (lf 7822194193255813709854)) (node (node (lf 48929945346069) (lf 9002893904764476096550) (lf 48929945346069) (lf 48929945346069)) (lf 40136939708425) (lf 135256306548920) (lf 8265060175009817395246)) (node (lf 1400875) (lf 64327403610181) (lf 3359103) (lf 123159664394326))) (node (node (node (lf 11074183301) (lf 91268860657676) (lf 11074183301) (lf 11074183301)) (lf 12819308711) (lf 106994141370981130044981282) (lf 112160387203096)) (node (node (lf 1225023082331226124) (lf 127555160834096) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 12819226783) (lf 69826572574767) (lf 116558836432926)) (node (node (lf 972878684850651272) (lf 107764488110136) (lf 972878684850651272) (lf 972878684850651272)) (lf 57730333745161) (lf 3457297) (lf 9371864822732938641460)) (node (lf 130304007577765) (lf 9003002018649834291348) (lf 963877533244899358) (lf 81372987424776))) (node (node (node (lf 4899151881) (lf 129751902421006) (lf 4899151881) (lf 4899151881)) (lf 1515701) (lf 6778560549) (lf 8264852999531353325596)) (node (node (lf 99516339658901) (lf 118760544075846) (lf 99516339658901) (lf 99516339658901)) (lf 106115490054320) (lf 132507057856689) (lf 8264952087519248678956)) (node (node (lf 352291) (lf 8560262135479863541828) (lf 352291) (lf 352291)) (lf 1679437) (lf 3350935) (lf 123158187999296)) (node (lf 8781505959783715651726) (lf 48934106603593) (lf 1144026466477916236) (lf 101164197019656))) (node (node (node (lf 909820592747806859) (lf 1212436) (lf 909820592747806859) (lf 909820592747806859)) (lf 1564843) (lf 16040911015) (lf 7822338307344378200092)) (node (node (lf 10268893331) (lf 96768029491236) (lf 10268893331) (lf 10268893331)) (lf 7822338331541218279556) (lf 17114783987) (lf 116559775957036)) (node (node (lf 11745419399) (lf 8707836094666878156880) (lf 11745419399) (lf 11745419399)) (lf 7583965261) (lf 3318163) (lf 9371900862525073948744)) (node (lf 7583703085) (lf 123709622493385) (lf 9371648634557661675544) (lf 7674674271766769500168)))) (node (node (node (node (lf 1335443) (lf 8560262102494514708488) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 794655) (lf 8855247886883911794712)) (node (node (lf 783713206178758790) (lf 114360215797796) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362592303) (lf 7315497005) (lf 95668115193886)) (node (node (lf 31337759285257) (lf 8707836071577133973542) (lf 31337759285257) (lf 31337759285257)) (lf 57730333745223) (lf 25502318652) (lf 9371909855430677545006)) (node (lf 11611234443) (lf 119311307530437) (lf 810737553325326360) (lf 139653010145376))) (node (node (node (lf 4765048839) (lf 118756651761676) (lf 4765048839) (lf 4765048839)) (lf 855785096216887446) (lf 1876163) (lf 117657945423896)) (node (node (lf 14161191059) (lf 108863999754296) (lf 14161191059) (lf 14161191059)) (lf 11806208975238779568176) (lf 132507192058031) (lf 139648580960286)) (node (node (lf 1279055281468375052) (lf 8707836081472738623544) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 128106595147913) (lf 3440925) (lf 7896161325630509187124)) (node (lf 8707709976289488486540) (lf 119311441748167) (lf 1144008874291871788) (lf 81372987424776))) (node (node (node (lf 110511187370117) (lf 7969732108252646506510) (lf 110511187370117) (lf 110511187370117)) (lf 106115288703129) (lf 15638241445) (lf 7527055294175667142684)) (node (node (lf 99516339626117) (lf 127557308317776) (lf 99516339626117) (lf 99516339626117)) (lf 1630403) (lf 16577896691) (lf 7527172396562072010796)) (node (node (lf 1466531) (lf 130855037943876) (lf 1466531) (lf 1466531)) (lf 114912724082885) (lf 3473729) (lf 8855401031261475225664)) (node (lf 35737416622125) (lf 48934106505241) (lf 16107724912) (lf 118756383326216))) (node (node (node (lf 5167751181) (lf 9002983966861419020308) (lf 5167751181) (lf 5167751181)) (lf 4362575917) (lf 16175145191) (lf 123155772080156)) (node (node (lf 10268893319) (lf 9002893903664964468772) (lf 10268893319) (lf 10268893319)) (lf 12027736542807803314182) (lf 16577781975) (lf 7896161321232462676012)) (node (node (lf 3825524773) (lf 9003074076237361938520) (lf 3825524773) (lf 3825524773)) (lf 123709085556937) (lf 3285391) (lf 9372026963314640552008)) (node (lf 7583834161) (lf 15101272265) (lf 9371657641756916432920) (lf 101164197019656))))) (node (node (node (node (node (lf 1138821) (lf 107761266884616) (lf 1138821) (lf 1138821)) (lf 105564995961004) (lf 1810635) (lf 94568200896536)) (node (node (lf 112710479093893) (lf 1228822) (lf 112710479093893) (lf 112710479093893)) (lf 499765) (lf 1080992019110461640) (lf 8855401011470265925660)) (node (node (lf 10671546503) (lf 9002983975657512042532) (lf 10671546503) (lf 10671546503)) (lf 1035937878814244998) (lf 16577896633) (lf 9372026947921477763116)) (node (lf 7046750217) (lf 131956429430988) (lf 3187075) (lf 8855392030659290234956))) (node (node (node (lf 9463472261) (lf 134149546344456) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 193520556769360) (lf 9371810764144247308312)) (node (node (lf 783713206178758790) (lf 114360350015526) (lf 783713206178758790) (lf 783713206178758790)) (lf 1581247) (lf 132507057627309) (lf 109961766567966)) (node (node (lf 10330573028832560971784) (lf 107763951239216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 44535120437257) (lf 140204243271870) (lf 109963242962996)) (node (lf 90671650296583557193433100) (lf 121510330671253) (lf 1144003925751349272) (lf 9372026971011221946454))) (node (node (node (lf 10134610055) (lf 107761535320076) (lf 10134610055) (lf 10134610055)) (lf 1515577) (lf 1925315) (lf 8855392002071987912728)) (node (node (lf 46731190542357) (lf 1507384) (lf 46731190542357) (lf 46731190542357)) (lf 1441187618913452080) (lf 1144046262788341934) (lf 8855446048566051340318)) (node (node (lf 990895282651824268) (lf 7674737355146901635140) (lf 990895282651824268) (lf 990895282651824268)) (lf 128107668971721) (lf 3309861) (lf 9371954894725486215220)) (node (lf 91277957943850287122169870) (lf 135804116066455) (lf 12886237248) (lf 7969669054559328321544))) (node (node (node (lf 109961364447366) (lf 82473304375316) (lf 109961364447366) (lf 109961364447366)) (lf 499755) (lf 7449927751) (lf 8264952078723155656732)) (node (node (lf 7822122132367603810436) (lf 135255768875116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97926681079912863791333380) (lf 7852679221) (lf 8855337969871575646252)) (node (node (lf 125906229502117) (lf 8560262136579375169606) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898132676) (lf 3260741) (lf 9371864833728054919240)) (node (lf 62126769446959) (lf 119311441764505) (lf 6346382606463792283672) (lf 8707601867903835865096)))) (node (node (node (node (lf 1138823) (lf 9002902895471056437256) (lf 1138823) (lf 1138823)) (lf 131954281685164) (lf 15101305037) (lf 9371720692151699734552)) (node (node (lf 918820095354028164) (lf 7674737329858134196246) (lf 918820095354028164) (lf 918820095354028164)) (lf 12953559221) (lf 16040943787) (lf 9372026939125384740892)) (node (node (lf 1253401) (lf 134151425392676) (lf 1253401) (lf 1253401)) (lf 44535120453701) (lf 16443449529) (lf 8265006131814288850990)) (node (lf 7046733833) (lf 14430134419) (lf 3473789) (lf 9371954907919625748556))) (node (node (node (lf 10000375941) (lf 82472767504396) (lf 10000375941) (lf 10000375941)) (lf 9002839869819446395028) (lf 15101296856) (lf 8265042148516679974936)) (node (node (lf 5435924489) (lf 107763951239216) (lf 5435924489) (lf 5435924489)) (lf 1564847) (lf 1080994217999302828) (lf 7896125284738862252062)) (node (node (lf 972861642219094152) (lf 7305793459875714990136) (lf 972861642219094152) (lf 972861642219094152)) (lf 57730333810761) (lf 3514795) (lf 7896125296833490157620)) (node (lf 97318390292621) (lf 9003002018649834406036) (lf 10940039198) (lf 78074452492296))) (node (node (node (lf 13355901063) (lf 90169483231246) (lf 13355901063) (lf 13355901063)) (lf 4362543129) (lf 1876069) (lf 6346391615862070296604)) (node (node (lf 99516339626131) (lf 127556503011396) (lf 99516339626131) (lf 99516339626131)) (lf 106115624304824) (lf 132507192074449) (lf 8264925065921484406828)) (node (node (lf 12751986830) (lf 7969930296323065118788) (lf 12751986830) (lf 12751986830)) (lf 8560262142083443769480) (lf 3457325) (lf 8265060184905422045248)) (node (lf 131403519221903) (lf 1108004270018969750) (lf 963880277192015907) (lf 90169080578056))) (node (node (node (lf 13624254603) (lf 118757188632596) (lf 13624254603) (lf 13624254603)) (lf 1548467) (lf 15638257831) (lf 109961632350236)) (node (node (lf 7822230220957885309060) (lf 2015350) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 125908377247941) (lf 16443416757) (lf 8265060173910305767468)) (node (node (lf 1026919682161262724) (lf 129755660517446) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1712209) (lf 3424597) (lf 131954818023496)) (node (lf 7583703085) (lf 14564384969) (lf 85772107743256) (lf 9002758780282980319240)))) (node (node (node (node (lf 1204363) (lf 8560226073697495678984) (lf 1204363) (lf 1204363)) (lf 16308936883) (lf 14832738461) (lf 9371729699350954491928)) (node (node (lf 3154370575) (lf 96768029491236) (lf 3154370575) (lf 3154370575)) (lf 12685058205) (lf 7584194637) (lf 7895981169550786134046)) (node (node (lf 31337759301641) (lf 107763280150566) (lf 31337759301641) (lf 31337759301641)) (lf 48933703852103) (lf 135255501242552) (lf 117659421818926)) (node (lf 3154485291) (lf 48933972254741) (lf 3383707) (lf 131955757547606))) (node (node (node (lf 13221666949) (lf 101164465455116) (lf 13221666949) (lf 13221666949)) (lf 12416508055) (lf 1892581) (lf 8265060162915189489688)) (node (node (lf 1225023082331226120) (lf 130853695766576) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 17114325167) (lf 140203907735787) (lf 117658348077086)) (node (node (lf 1279055281468375052) (lf 9002902921859335503928) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 128107132035271) (lf 3408153) (lf 117659824472116)) (node (lf 103915728511117) (lf 65426915254343) (lf 1080971123556745246) (lf 6789068426640514777096))) (node (node (node (lf 598025) (lf 130851414065166) (lf 598025) (lf 598025)) (lf 12953526425) (lf 15906709733) (lf 6420241642551826022428)) (node (node (lf 117108525703317) (lf 127556637229126) (lf 117108525703317) (lf 117108525703317)) (lf 565315) (lf 132507057660081) (lf 8855247897879028072492)) (node (node (lf 1351843) (lf 118760409858116) (lf 1351843) (lf 1351843)) (lf 59928820162629) (lf 3375425) (lf 131954281152576)) (node (lf 8781505959783715618958) (lf 48934106603545) (lf 14362894422) (lf 107761266884616))) (node (node (node (lf 1155085) (lf 7969822183543728963604) (lf 1155085) (lf 1155085)) (lf 1466539) (lf 16577781959) (lf 7896125283639350624284)) (node (node (lf 118207768879251) (lf 8707691955289546227748) (lf 118207768879251) (lf 118207768879251)) (lf 8412634141899923931268) (lf 2023667) (lf 117659287601196)) (node (node (lf 15503581351) (lf 9002983999846767853648) (lf 15503581351) (lf 15503581351)) (lf 6510223433) (lf 3539297) (lf 8855401035659521736776)) (node (lf 532529) (lf 15101272277) (lf 6346391613663047041048) (lf 7969822176946659196936)))) (node (node (node (node (lf 1597587) (lf 118756383326216) (lf 1597587) (lf 1597587)) (lf 31339638464533) (lf 1040471) (lf 7527136356769936703512)) (node (node (lf 86871016292486) (lf 118758262374436) (lf 86871016292486) (lf 86871016292486)) (lf 4362592287) (lf 110016382146554406048989228) (lf 7379508364282998194206)) (node (node (lf 48929945329673) (lf 118758396592166) (lf 48929945329673) (lf 48929945329673)) (lf 48933166964745) (lf 25502253116) (lf 8855446057362144362542)) (node (lf 15772000427) (lf 119311307530389) (lf 900809545872900120) (lf 139654083887216))) (node (node (node (lf 9597689991) (lf 127552744914956) (lf 9597689991) (lf 9597689991)) (lf 1107989974287270054) (lf 1876131) (lf 123155503644696)) (node (node (lf 14161207443) (lf 114361557975096) (lf 14161207443) (lf 14161207443)) (lf 11806208975238779568176) (lf 140203907735727) (lf 8265096195010743402526)) (node (node (lf 103364630315148) (lf 118759604551736) (lf 103364630315148) (lf 103364630315148)) (lf 119311039013061) (lf 3473693) (lf 8855392017465150701620)) (node (lf 8707709974640019669132) (lf 135804250415315) (lf 11678277678) (lf 82472499068936))) (node (node (node (lf 83572078723204) (lf 107761669537806) (lf 83572078723204) (lf 83572078723204)) (lf 12953526453) (lf 15906676901) (lf 7895990175650529263644)) (node (node (lf 117108525670533) (lf 1704016) (lf 117108525670533) (lf 117108525670533)) (lf 1663171) (lf 16443662547) (lf 109962706092076)) (node (node (lf 1351717) (lf 134153572876356) (lf 1351717) (lf 1351717)) (lf 130306155323595) (lf 3506497) (lf 8855446067257749012544)) (node (lf 3288719405) (lf 53332287332425) (lf 17046986878) (lf 127552476479496))) (node (node (node (lf 42334217805837) (lf 90170020102166) (lf 42334217805837) (lf 42334217805837)) (lf 4362575901) (lf 15638257865) (lf 131951865233436)) (node (node (lf 118207768879239) (lf 107763145932836) (lf 118207768879239) (lf 118207768879239)) (lf 12027736550504384708614) (lf 2023655) (lf 8855392013067104190508)) (node (node (lf 2617548809) (lf 129756868477016) (lf 2617548809) (lf 2617548809)) (lf 132505178579145) (lf 3375473) (lf 117661435084876)) (node (lf 106114751783085) (lf 123709622395033) (lf 6641602569237720039448) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 1204357) (lf 7674737322161552801800) (lf 1204357) (lf 1204357)) (lf 131953275027628) (lf 1728715) (lf 7822194189957278826520)) (node (node (lf 112711552835717) (lf 7969822184643240591382) (lf 112711552835717) (lf 112711552835717)) (lf 4094009373) (lf 7315742763) (lf 9371909845535072895004)) (node (node (lf 118208171532423) (lf 118758262374436) (lf 118208171532423) (lf 118208171532423)) (lf 8486466154191170060422) (lf 16577798361) (lf 8264952088618760306734)) (node (lf 3825606693) (lf 131956429430984) (lf 3391869) (lf 8855401037858544992332))) (node (node (node (lf 10000343173) (lf 78074720927756) (lf 10000343173) (lf 10000343173)) (lf 6936804533563976614036) (lf 123709890961617) (lf 109961363914776)) (node (node (lf 1006739465) (lf 127554489745446) (lf 1006739465) (lf 1006739465)) (lf 12953575599) (lf 1080994218402152652) (lf 7896107270340352737310)) (node (node (lf 84122774184073) (lf 108863462883376) (lf 84122774184073) (lf 84122774184073)) (lf 57730333745221) (lf 17114775742) (lf 7822320306140008218676)) (node (lf 90673421184014633310388236) (lf 134704470204565) (lf 10940022812) (lf 9372026976508780085344))) (node (node (node (lf 11208351879) (lf 8707754992490189996044) (lf 11208351879) (lf 11208351879)) (lf 4362543157) (lf 1925283) (lf 8855401009271242670104)) (node (node (lf 46732801155093) (lf 108864805060676) (lf 46732801155093) (lf 46732801155093)) (lf 106115691389105) (lf 1974385) (lf 9371954882630858309662)) (node (node (lf 1302559) (lf 7969885260326791331908) (lf 1302559) (lf 1302559)) (lf 119311039013001) (lf 3457321) (lf 9372026952319524274228)) (node (lf 97318524510351) (lf 1108004270019068102) (lf 13423108168) (lf 8559964864919107715080))) (node (node (node (lf 109961364447364) (lf 96766955749396) (lf 109961364447364) (lf 109961364447364)) (lf 516139) (lf 6912794663) (lf 105563585773596)) (node (node (lf 7822230220957885309074) (lf 1933420) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97926681115941660810297348) (lf 7852433461) (lf 9371846803936382615596)) (node (node (lf 810742502000967812) (lf 118760544075846) (lf 810742502000967812) (lf 810742502000967812)) (lf 8707800064226900869260) (lf 3293509) (lf 116561655005256)) (node (lf 7583703087) (lf 123709622509769) (lf 6420169582758764707864) (lf 90169080578056)))) (node (node (node (node (lf 1204359) (lf 9076689871766028861448) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 15101304989) (lf 6641611576436974796824)) (node (node (lf 918828892453707914) (lf 8560181045397803286550) (lf 918828892453707914) (lf 918828892453707914)) (lf 12953559213) (lf 1071986469458493610) (lf 7379472335485979164702)) (node (node (lf 13745439023113) (lf 8707691956389057855526) (lf 13745439023113) (lf 13745439023113)) (lf 48933166964805) (lf 15638143161) (lf 109962840309806)) (node (lf 7046897673) (lf 8929188018558074372242) (lf 3506557) (lf 117661971955796))) (node (node (node (lf 11074117765) (lf 8707538819708075819020) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424645268) (lf 15101296848) (lf 8855337958876459368472)) (node (node (lf 1225005487863463944) (lf 114361021104176) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 1564831) (lf 1957999) (lf 8265060166213724373022)) (node (node (lf 972878684850667668) (lf 8707746009480191049784) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933703852041) (lf 3547567) (lf 8265060178308352278580)) (node (lf 130304007577771) (lf 9002984002601856041108) (lf 13087522846) (lf 78074452492296))) (node (node (node (lf 13356032135) (lf 101164599672846) (lf 13356032135) (lf 13356032135)) (lf 12953526453) (lf 7852630117) (lf 7526983236581629083676)) (node (node (lf 117108525670547) (lf 1605700) (lf 117108525670547) (lf 117108525670547)) (lf 106115624304816) (lf 132507191877809) (lf 7527082324569524437036)) (node (node (lf 104464276177038) (lf 8560226106682844512324) (lf 104464276177038) (lf 104464276177038)) (lf 8560262142083443753096) (lf 3359023) (lf 116561118134336)) (node (lf 8781505959783715651750) (lf 1777753) (lf 963880277192015939) (lf 91268592222216))) (node (node (node (lf 11476787339) (lf 130851816718356) (lf 11476787339) (lf 11476787339)) (lf 1548459) (lf 16577847527) (lf 7822320292945868685340)) (node (node (lf 1237015) (lf 8707610890496253411364) (lf 1237015) (lf 1237015)) (lf 117111747289221) (lf 1103514964915290292) (lf 8855355984270085161004)) (node (node (lf 8412526040113556504708) (lf 134153707094086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436448841) (lf 3539285) (lf 139651399532616)) (node (lf 4362477613) (lf 119311441666201) (lf 8264843990133075312664) (lf 91268592222216)))) (node (node (node (node (lf 1335435) (lf 8707800026287440527368) (lf 1335435) (lf 1335435)) (lf 1466515) (lf 794711) (lf 7379508360984463310872)) (node (node (lf 96217938911371) (lf 101166076067876) (lf 96217938911371) (lf 96217938911371)) (lf 12684992669) (lf 7584194605) (lf 8264916051025648255006)) (node (node (lf 48929945346057) (lf 9002902911963730853926) (lf 48929945346057) (lf 48929945346057)) (lf 57729796874311) (lf 134155989614776) (lf 123156980039726)) (node (lf 90068884478223274941366282) (lf 64327135043605) (lf 878288798956634136) (lf 139652339056726))) (node (node (node (lf 13221798021) (lf 108861046964236) (lf 13221798021) (lf 13221798021)) (lf 16577355927) (lf 1925349) (lf 8855355973274968883224)) (node (node (lf 1225023082331209736) (lf 1441840) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 17114325151) (lf 132507192090799) (lf 123155906297886)) (node (node (lf 156134677913620) (lf 108863999754296) (lf 156134677913620) (lf 156134677913620)) (lf 114912455614601) (lf 3424537) (lf 123157382692916)) (node (lf 8707709976289488486564) (lf 48934106488855) (lf 1144003926154002462) (lf 7969660047360073564168))) (node (node (node (lf 4899151881) (lf 1163278) (lf 4899151881) (lf 4899151881)) (lf 1581241) (lf 16443580645) (lf 7379472334386467536924)) (node (node (lf 117108257235077) (lf 1622086) (lf 117108257235077) (lf 117108257235077)) (lf 581699) (lf 132506789224625) (lf 105564659515436)) (node (node (lf 1368227) (lf 127556503011396) (lf 1368227) (lf 1368227)) (lf 59928551661581) (lf 3408193) (lf 139650862661696)) (node (lf 1450033) (lf 53332287348809) (lf 15033983072) (lf 108860778528776))) (node (node (node (lf 3020136461) (lf 8707691946493453205524) (lf 3020136461) (lf 3020136461)) (lf 104466222563498) (lf 16577781927) (lf 8265060165114212745244)) (node (node (lf 10671562903) (lf 101166076067876) (lf 10671562903) (lf 10671562903)) (lf 8412670170696942895236) (lf 17114783959) (lf 123156845821996)) (node (node (lf 1035923583015338118) (lf 9076843033735778336848) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7583965257) (lf 3162467) (lf 9371909869724328706120)) (node (lf 7583834161) (lf 123709622493337) (lf 6420178589958019465240) (lf 8707691939896383438856)))) (node (node (node (node (lf 7158066364012550996100) (lf 9076842994153359736840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64325255864357) (lf 712735) (lf 105563317338136)) (node (node (lf 95667109314694) (lf 127554355527716) (lf 95667109314694) (lf 95667109314694)) (lf 8523358271) (lf 132507057873069) (lf 8264952079822667284510)) (node (node (lf 48932092846101) (lf 8707908129171172032550) (lf 48932092846101) (lf 48932092846101)) (lf 57729259986953) (lf 208914994790460) (lf 9371954891426951331886)) (node (lf 15772016811) (lf 117112149942421) (lf 10939990040) (lf 8855401042256591503444))) (node (node (node (lf 10134560903) (lf 1146892) (lf 10134560903) (lf 10134560903)) (lf 1107989974287270038) (lf 1925351) (lf 131951596797976)) (node (node (lf 945853788350218387) (lf 118759604551736) (lf 945853788350218387) (lf 945853788350218387)) (lf 1441187619047702584) (lf 9372026984762366017710) (lf 8265105202209998159902)) (node (node (lf 120956816359564) (lf 8707908139066776682552) (lf 120956816359564) (lf 120956816359564)) (lf 114912455598217) (lf 3490077) (lf 8855401024664405458996)) (node (lf 8707709976289488437388) (lf 119311441748119) (lf 13087653934) (lf 6789077433839769534472))) (node (node (node (lf 900803497552822404) (lf 82473304375316) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416622745) (lf 16443547845) (lf 8264925057125391384604)) (node (node (lf 117110136348821) (lf 127557845188696) (lf 117110136348821) (lf 117110136348821)) (lf 1728707) (lf 16577880275) (lf 7822320301741961707564)) (node (node (lf 3557138469) (lf 7969930297422576746566) (lf 3557138469) (lf 3557138469)) (lf 114912724082829) (lf 3522881) (lf 9371954901322555981888)) (node (lf 4362477615) (lf 48933972287513) (lf 17047249022) (lf 130851011411976))) (node (node (node (lf 95118293049483) (lf 101165136543766) (lf 95118293049483) (lf 95118293049483)) (lf 532541) (lf 16175145189) (lf 139648446742556)) (node (node (lf 14429659287) (lf 9002902910864219226148) (lf 14429659287) (lf 14429659287)) (lf 118210990497927) (lf 2023639) (lf 9371909854331165917228)) (node (node (lf 7046750245) (lf 130856380121176) (lf 7046750245) (lf 7046750245)) (lf 132506252353741) (lf 3408241) (lf 123158993305676)) (node (lf 132503030849709) (lf 15101272217) (lf 7084324427007554584600) (lf 7674728314962298044424))))) (node (node (node (node (node (lf 1335429) (lf 7969885227341442498568) (lf 1335429) (lf 1335429)) (lf 1080969475564880044) (lf 14765670602) (lf 8264916047727113371672)) (node (node (lf 112711552966797) (lf 101165136543766) (lf 112711552966797) (lf 112711552966797)) (lf 499757) (lf 16040960235) (lf 8855446047466539712540)) (node (node (lf 14429708439) (lf 8707908128071660404772) (lf 14429708439) (lf 14429708439)) (lf 1035945575395639430) (lf 16577798329) (lf 7379562416274619760686)) (node (lf 3825508361) (lf 1080987069898653896) (lf 3416479) (lf 9371909871923351961676))) (node (node (node (lf 11074084997) (lf 81373255860236) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759972) (lf 123709823844560) (lf 7822320290746845429784)) (node (node (lf 5435940877) (lf 1359910) (lf 5435940877) (lf 5435940877)) (lf 12953575583) (lf 1080994218402152620) (lf 9371846796239801221150)) (node (node (lf 119307280507017) (lf 118759067680816) (lf 119307280507017) (lf 119307280507017)) (lf 48933166948361) (lf 17114710206) (lf 8265042163909842763828)) (node (lf 90673421238059478307651596) (lf 9003002018649834406084) (lf 878307491057238046) (lf 76974940848136))) (node (node (node (lf 13355835527) (lf 8707836057283482812428) (lf 13355835527) (lf 13355835527)) (lf 35737953542169) (lf 1990819) (lf 9371954879332323426328)) (node (node (lf 46732801187861) (lf 114362363281476) (lf 46732801187861) (lf 46732801187861)) (lf 106115557171377) (lf 62129856946281) (lf 7084333445201925619756)) (node (node (lf 10671538318) (lf 8560181070686570725444) (lf 10671538318) (lf 10671538318)) (lf 128107132035209) (lf 3326251) (lf 109964048269376)) (node (lf 97318524477583) (lf 972895731106496662) (lf 13423370312) (lf 9002686722688942260232))) (node (node (node (lf 2885787659) (lf 101165002326036) (lf 2885787659) (lf 2885787659)) (lf 1414164371881738282) (lf 16577798375) (lf 8265006121918684200988)) (node (node (lf 7822230218758660702340) (lf 1949806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97926681115943859833552900) (lf 16443662517) (lf 112161729380396)) (node (node (lf 1026919682631049378) (lf 9076843028238220197958) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707854107422429315212) (lf 3162439) (lf 117661166649416)) (node (lf 4362477613) (lf 15101272279) (lf 7084252369413516525592) (lf 7674593206973476683784)))) (node (node (node (node (lf 1335431) (lf 108860778528776) (lf 1335431) (lf 1335431)) (lf 1482931) (lf 14832804045) (lf 95667712540696)) (node (node (lf 918828892453707908) (lf 8560226081394077073430) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953559197) (lf 1941613) (lf 7527046288075924013086)) (node (node (lf 31337759301653) (lf 101166210285606) (lf 31337759301653) (lf 31337759301653)) (lf 57729259987013) (lf 135256306679992) (lf 112161863598126)) (node (lf 10920724719606016802824) (lf 1744981) (lf 3539325) (lf 123159530176596))) (node (node (node (lf 13221601413) (lf 90169349013516) (lf 13221601413) (lf 13221601413)) (lf 12416606375) (lf 15101264080) (lf 9371846792941266337816)) (node (node (lf 10035389090457404407816) (lf 118759067680816) (lf 10035389090457404407816) (lf 10035389090457404407816)) (lf 2089151) (lf 69826572574823) (lf 8855355976573503766558)) (node (node (lf 972878684850667656) (lf 9002893914660080746552) (lf 972878684850667656) (lf 972878684850667656)) (lf 57729796874249) (lf 3408145) (lf 8855355988668131672116)) (node (lf 97318390243469) (lf 9003002017000365523092) (lf 963859941058854942) (lf 5534689829625983565832))) (node (node (node (lf 204809) (lf 114358739402766) (lf 204809) (lf 204809)) (lf 12416622745) (lf 7852564549) (lf 86871887822876)) (node (node (lf 86321931657349) (lf 114362497499206) (lf 86321931657349) (lf 86321931657349)) (lf 106115624272048) (lf 132507057856721) (lf 7822230229749414133804)) (node (node (lf 303139) (lf 114362363281476) (lf 303139) (lf 303139)) (lf 1053954476615417994) (lf 3359035) (lf 117660629778496)) (node (lf 8781442908838841073806) (lf 53332287348821) (lf 13691805772) (lf 96766150443016))) (node (node (node (lf 13624270987) (lf 134150351650836) (lf 13624270987) (lf 13624270987)) (lf 1564851) (lf 16040911047) (lf 112160655638556)) (node (node (lf 47830836387863) (lf 91270471270436) (lf 47830836387863) (lf 47830836387863)) (lf 8412670172896167502018) (lf 2023543) (lf 9371864818334892130348)) (node (node (lf 1368103) (lf 8560262142076933308496) (lf 1368103) (lf 1368103)) (lf 6510223437) (lf 3277145) (lf 8855392028460266979400)) (node (lf 62126769446957) (lf 14564384921) (lf 8855139800492854706200) (lf 7231952413996934955016)))) (node (node (node (node (lf 1597579) (lf 9076734907762302648328) (lf 1597579) (lf 1597579)) (lf 1990835) (lf 1040481) (lf 8264952076524132401176)) (node (node (lf 96217938911367) (lf 108862657576996) (lf 96217938911367) (lf 96217938911367)) (lf 1564735) (lf 62129722466349) (lf 8855211861385427648542)) (node (node (lf 48932092846103) (lf 108862791794726) (lf 48932092846103) (lf 48932092846103)) (lf 44535120453641) (lf 208914994790460) (lf 8855401021365870575662)) (node (lf 11745468587) (lf 1531287650886656020) (lf 774708756306296856) (lf 131956428636256))) (node (node (node (lf 1543626759) (lf 114358605185036) (lf 1543626759) (lf 1543626759)) (lf 16577257623) (lf 1990885) (lf 9371864807339775852568)) (node (node (lf 10134659219) (lf 107764488110136) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 140203907735783) (lf 131951999451166)) (node (node (lf 156134677913612) (lf 114361557975096) (lf 156134677913612) (lf 156134677913612)) (lf 119310502125705) (lf 3391773) (lf 131953475846196)) (node (lf 8707655931444491223180) (lf 65426780905495) (lf 11544059948) (lf 9002677715489687502856))) (node (node (node (lf 110511187370119) (lf 7305649321597894688782) (lf 110511187370119) (lf 110511187370119)) (lf 1515673) (lf 15638241477) (lf 94568469331996)) (node (node (lf 117110136316053) (lf 118761215164496) (lf 117110136316053) (lf 117110136316053)) (lf 1614019) (lf 1085497268139327664) (lf 8265006130714777223212)) (node (node (lf 1400995) (lf 129755526299716) (lf 1400995) (lf 1400995)) (lf 1495254455284244492) (lf 3440961) (lf 8855392024062220468288)) (node (lf 3288719405) (lf 53332287348761) (lf 16107462768) (lf 114358336749576))) (node (node (node (lf 5167620109) (lf 101165002326036) (lf 5167620109) (lf 5167620109)) (lf 4362575925) (lf 15503777959) (lf 117658213859356)) (node (node (lf 118208171548823) (lf 7305793448880598712356) (lf 118208171548823) (lf 118208171548823)) (lf 8412670172895966150788) (lf 2089207) (lf 131952938975276)) (node (node (lf 3288653861) (lf 134154378182736) (lf 3288653861) (lf 3288653861)) (lf 7584096337) (lf 3342701) (lf 8855446071655795523656)) (node (lf 925745) (lf 14564368537) (lf 86871619387416) (lf 9002839845076273135624)))) (node (node (node (node (lf 2483134469) (lf 127552476479496) (lf 2483134469) (lf 2483134469)) (lf 64325255864341) (lf 1040415) (lf 8265006119719660945432)) (node (node (lf 95668115988618) (lf 1343524) (lf 95668115988618) (lf 95668115988618)) (lf 8523341871) (lf 130307900154029) (lf 8265006123018195828766)) (node (node (lf 48932092846089) (lf 129753513033766) (lf 48932092846089) (lf 48932092846089)) (lf 48933703852101) (lf 2089087) (lf 105565196386356)) (node (lf 1417261) (lf 121510599237781) (lf 13087473688) (lf 8855446078252865290324))) (node (node (node (lf 11208302727) (lf 90169349013516) (lf 11208302727) (lf 11208302727)) (lf 1107986675349635222) (lf 1990887) (lf 139648178307096)) (node (node (lf 1220629) (lf 127555697705016) (lf 1220629) (lf 1220629)) (lf 1441187619047702576) (lf 1080995317913796782) (lf 8855401012569777553438)) (node (node (lf 120958896808084) (lf 129754720993336) (lf 120958896808084) (lf 120958896808084)) (lf 119310502109321) (lf 3522845) (lf 9371909858729212428340)) (node (lf 1433647) (lf 119311441649815) (lf 900818892459933748) (lf 7305586267904576503816))) (node (node (node (lf 109960357789828) (lf 6789077440436839301140) (lf 109960357789828) (lf 109960357789828)) (lf 12953526425) (lf 16443547813) (lf 7379508363183486566428)) (node (node (lf 117110136283269) (lf 1769560) (lf 117110136283269) (lf 117110136283269)) (lf 46734412161093) (lf 2007157) (lf 7896107278036934131756)) (node (node (lf 3557072901) (lf 8560226107782356140102) (lf 3557072901) (lf 3557072901)) (lf 121510062301381) (lf 3547567) (lf 112163608428616)) (node (lf 401455) (lf 12691792317210438565960) (lf 1144031964036055126) (lf 134149546344456))) (node (node (node (lf 112710479093899) (lf 107762206408726) (lf 112710479093899) (lf 112710479093899)) (lf 4094074925) (lf 15638241481) (lf 8265096193911231774748)) (node (node (lf 10671546515) (lf 108862657576996) (lf 10671546515) (lf 10671546515)) (lf 1035945575462789314) (lf 17114783959) (lf 8855446056262632734764)) (node (node (lf 3825524745) (lf 134154915053656) (lf 3825524745) (lf 3825524745)) (lf 132506252353737) (lf 3482023) (lf 131955086458956)) (node (lf 132504104607919) (lf 14564270233) (lf 7379472332187444281368) (lf 7969876220142187741192))))))
set_option maxRecDepth 524288 in
private def p14025 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe32478c25b0595116e478892902cf116c0b34a4989ee1492523c28f144511c61be8470942710245094a45851e0b2a521c4990a39290625d8522947f0ff4217456b8ad60e5a4e7c171139d1276250849d0891160e1228582947b0a0c27285188afb13241ab857c857709140fa82ba947715ec28c4a398af6146a51bc45d05e515b629f856c946b03441144a1b851a07ec50d4a3387120f1a518c4df045128be1008a28945b0fa42154a2b817e08aa514c25f00c9289e1fe8a25870210ba2a3c371059d0d5e2a3835685930a8c12a82c894470a8c12a82ca88e711cc17f4a21818204d250fc2c904e206d206ec0dd027d1bde24c86f6943b0f9c2154a1b854a0b3250cc40d1341285e1f98a15881210aa509c3e1085528462398302869f0d3c20345338a6e14ca507c03102c9283612a8064941711640b349a5881a2692504c16702ca10cc0008174940f10340a0458780960c02129c2a304a60b2a0b4c459004f009c0b443398672161a4c6c0431319280e22f816688c3118450142238062117c111816a940b071c1024a03806a0bd21dcc3b9080d26f61d089bc898300cc2604579809615e2228c45105c52806234848293ff083c11e499d852226724fec4eb07590496092805a93f711840b541b984e206e24fcc34709aa120a4fbc46102d127d6013816493e7010419c805e93db01044f6439f80520d0402f436981a20a4c209813e86cb0d94201836887370e7c1cd43a588ea05d217bc3a505ed00e62b08567007127c615a814a93a700a422b82f293430a3c09f489b807e017a44bc4130279072601f81c890f7225c44d83b510f513061d284c0932f01041804587808215fa26cc03d00bd11de28a84d90a2511c6205842c839307242388174860b11dc182457f88d20c121d1c995074515a614389d28abf008c02d4551882626820b0c14f02c10b8616982e085cf0b4c17342fb8562265a16ac2d505f514fe2af853e832b15440ca45458afe1512298c57f0a61151e2c38568832b151c0ca49ef88de0bfa244c40d08510ef61f089e2845b0b64116416d82a605b217cc2dd077900e601c82f885b70b6c24449bd85ae26f24d1c2a5134526ee16b89ba869f0b6c1a7416b82a605aa0b3c15302cd05a60a9816885e30b5c17842f785ae0bda182c2d906090e3616e838c82cb054c0b249c185121462179c2d705e50bbe16b82ee878711cc1e1444f808a113a136c2af131106f61c483c4836f06dc13681bc932308244c7820a867f0aac4c8422f845e09d2120c029067e0902037c06f0139164e02d8003013912ae20984aa8a9f266415c43a39382101c05d838c873b0e8c1ce439b8736101a1e1c2d900960f0c182430385b2010418142678b26153c13349ed85b211a419c8302876313f411f43ad875a10041d849eb804a01824f4c4fd07950bd616b82f493cf104409e444f838e26da0cec19d04e904a6094806285cb0b4c227839105c926b602689ac93870e241e444c185ae1302120c127138508fe11f826f04812796000810885ff0b6417f422d808e0c0a115c22d04d608aa4f1c4090851278607b83c88757034c20883aa917f22fc433811b117922fe08c811f10d5148e27b8522831b27840c6889d030e22fa0c6c18b031a22524f0c7db0fa206243e549df91d2227c110887093bb1ec43ef82210f9500b60a9802d02c9276e1bf89d987f210ba4ebc3f1085112ae009807f0a5912a625584350951275621583450859274e03c82d10932069c2c5854b8afe152a0b6c46102d90e761ce840693a301a404449cf855608e24e6c0b70211272e1bb83710ef927260ab81990039271e15282c888cb003c22442f988ca0b5417c49c5841e09d22c0c15508e211221dec0bb077a0e322b5c5810ad5261e0a7898702c1160e14c82ba85c70b4c17145678b06159a4e1c03d00b9145e14185169383136c20349bf816e038a047c2b50a4d02360468003011d130e15684c2931313fc2924571853215c2168c2870932146a167c493131103ae154852681cb039400280ea80cb0b4413482ce80c701940008062937b00cc178448989120d3a183c04b060d13c62788524934707ec4d145358b0214d2183c2d9078611cc18349bb88ae0bba0bac15502e926e60aa847702e9148e1578522936f05542358174936b083c11d457184fa0afa2b2c5710ac915e623489b287270e4c313456f8af215ba180c2d9060126ce16c8302936311bc23b81cc935b0b644d649af88321bd24d6c4770605036e206855a819b036c066801c9357065c0e842c388220b0a4d4c40f075115262c38548934f104c4d2c28f0281261e2b285710a85163620989868a5714ac2c64993850a264a4d1c28d059126860418140933f055c0ac8274933b065c0dc499b8076017c001809a9333155429bc5870a6d265e04b814a932b0b6c16e84069327125428d4991841e263e0cb829104e915ee2c285548aeb0a4c068813e8abb0a442a6c209037114b60a0813d0526039a261c0f50291130622e82f48143130421e84c2813f027c00580a08a5314b42ae44318a5215d421841c3838615ec2c9854c931b02dc00e498b87120eaa4c4c4c90a3615f42c2c5870b0916462c98590930f021c2adc295028114f614c827b03b20afc03a855b026e14ae295853c930b02c44c1c5370b0e14ba161c0d3027d0b0616182610581) (q (ReplayFast.packedGroup 6 0x13661f783ca81a30a2406844b7841e08e2259c58f0a3911d602d855f004a04ea0adc4750fd90266128815a807700ec04c805a894300ec02f8099800602620c7c18f030e05fc448418f8f9a05e43e5415b82b6063a24dc03b0b2508a648787ed030e23ba0dac20f09ee08ea0c7c06d0ea105be15182ca82b70a4416541218016022a036c2b700d903b61c8893080db0cfc0368ac0810f12840da406d83e6021c03381f300da0944148827d053a0afc2ab85350ab215142aa8585041e107c55782270452056c05f863b009e092c0c7812102de03b41d88239055a106c35e44758fca05f440f406d8f32019c036821907fe018c04f8a990f56013c029862a88cb013c3e8444d84fa14621e3c0f70259035e27580d704550bf65618a6e84e7056c113424f80ee2612106c27b14dd019e12e806682a310041e3408783fa22d2033c15100ce021c547827d041a0a74127420d84320ffc0a88067010e082c1c2820c849f0afc2aa85850dea0b441b4877c841b2a3c1b48ab1139622b20a8c067010e2a3c13e815100ce021c105821907fe019c0438a8f070a083413982fd049e2a1c3d242fd8d86264c328427384fa0a6c232420d8dfe1b841ba88ac82a30a74232408782a2021c14e820f1442137c13e81f30a99074e07d82fd079505d62c589f682a3019c04381f3053a13c207ac2b3011e072c0a54067867e019a068c5850a6e290c28d8073091e2672043c7991482019e0338abd1526019c55e827d052203d414e82bf0aaa1614068871b150a1c440a880870cb905462c28537052228c4521851b04e612da068c067157a09f407a829d057e15542c2820d149a22d40d78aaf03a5021e068808681eb126c3cc40678936019c1078151154209f414e82bf0aaa161410784d9053a2a8413e82bf083e155429b8485041e0ab4022ca7101ea08f423a814d008a05d20a8caa104fa1c7438085710ad2064c2aa878b0a6e15240a8829301a212ca033c20f0936019c51084df03e609f4226829d0a9b28ec15f444d84fa1c7451d857080cf131424d827d041a1c7432e829d00cd058e148816309d2089a106c29903c20a44107827d057e2ae42aa41518e022974344406780ce07cc15f40678522067c2aa820d0a6e16145218a6f1382146c033844d02a113fe01d805e89e309f4232c465057d13665578a20810f021c55444b780e6123c2a6449b896e083c27f849a896f0abc10780f514ed11962aa853708c9126e24d86b489670894209815b149e050a24dc41d0f21121634a8a5d0ca1119637a8a5d0cf10eae09884d90259099e1f183890755054624281510aee126a106c5550aa628c41068266842308444c74097812e2ada06cc54b0a7501b604782b500da03621ffc7990e6a2a8c1ff8ab48377052c0348a9681b312dc2598291056a052c54b8a9b00d20a442508163037501b60a5806d152d032e06580d900390ffe157820f090213c429184f71556144c13684b3096e29cc11d823d07fe11942c0801b02112b0e4cc82be95832a2455ec1e103f21c6a55acab515792afe0248174957b08245564abb89ee29ca55acab50e692ae65188678956f025400e4ab5867e2a3c5484ab3892a1baa558ca8f0f1215a437f4aaf89be1462556c1f311692a361c18a8d0f2d2aae274850e9553104c0a14aa78aaa14dc52e40dd88260a4c06e8551027e0bec2558aa581960072551c2510e692a860f081ed0d952a7e4cc82c0953b07b42b44a9b856a052c54b899f002e01b42248213842609d20cdc275133e066c2244a998e2a024c35a4a978292052c021809c952b124c4724a93840e22d2548c20b11692a3e0fc81ed0dfd2a364e588da951707842b84a638932298a544c20911692a1e4c986888ad309f416885690b1e099429482be891b066c246434385260372099c2e9026a04cc05f834307592a16249851a9327264c2958a5c89f7092c1604173889213ec0b9823a9507125447244fb89e613ec2244a6380f2069a52dc293027d06d614881fd02c6065c0da44b980f2298a25ac4b5097211221c9c327072512ae00184aa89ff0abc27f4a358712296a510c293146906561408a2082a305440ca49fd850a27f2521c289026d1146010845093ef0a1c52140dd882203724e9c2a70295117614782c285ef117417b4341806a27da182c34113a50136026830482db00d40b64a8187ea10aa53fc2bd133227f2518c2890a6e161409a8a31138129f60618a7b851204d2099c36306ca101403983af017e04ca53cc40b06fa109a127c2ad041e03d41278a7789ee08f253ac4bb011d29ce15a852494e303d4156823894df01dc09b42f780660bda536c0011365119600884648727046c1c9446d88da12fa535c02300bd29a6144851a937301344dc4a6789ea0f12532c02502591b66235848285c7261c17146558caa01dc36c49fd80f604da06fc0df13f9298e0f4804f0169298615681070291297e07b8146835310141e441a58352098c0d24a5b87c6296a52ec28500ea04da1ddc38506c909c61dd840683a7034411541cf83a609c40e74a5181a6279a526c293149913fe27f8a5094b7034c1d44a5981f604ba52bc2b30a4d02f6064838b01792956012805e94a7097c522458988020f2212cc28b04b20b2a2b5c56b0b11294607e823c949f01cc0d14a4d81a204ea518c0bf1461292e05c892989ba) (ReplayFast.packedGroup 6 0x253c4bb893700420e44515c98705cd24de44c8977043a24da510c0251135271e283845908fe114c510891f0a0e1164229847f143e271c410491f927e24240bc891e9443287c0318820943f24240c3893e939f116423f85070a0a273c03189cd9276273448249fb88b2141c282893b120a061c0bc881b123627de22b845308fa11fc282810306ca262c1c249cf88b2141c282893b120a05e448d89cb139b061c40d49cb88fe141c4e3c505135308dc532889a832300340c8498b881610aa4a8c28d143d23fe47f811f064e24c247fc8030ff20c3408b880f07861f221b1c40f074e10141c2836291df25ec1c88956915b0a2c13782ca914709bc12c484f91fe0c3447d484d88120f844c541ef84fa07bc24a8a390aa120de23482fe8ad728f4272856a8f6f14a4160453d882e14f23d5c409150115f613d857c8f4b13f41e2479f8ffe0c8440c40d784ba035a2bec57d026d14ae20b8419082a1b02168c52b05a1012602489cc8f1f002c00080888e031bfc3ff8701103109be1378269044d1e2605c80e28e0f0a2c4e340cb819604fa37fc6ff12a20c444b14701861e201a37fc31d06522512361c27d0d851b1e22a8459044d1a1e22b82f484e70a74139464d850a29fa325c0770c9515361798007089115260f981df0e0d066e148819a815725744b7831d1021029e42688bb014e20ca054c0ab015220dc05287d68153029c05487a68157213c41280ab0f55151603c80750c99146e21f838c868307cc0ef81e90d8d09ce13e854c846b0a7414d86c4829b08d40a641678682059c016836480db01b4139417182ba1c8207cc0f902e208fa036c8ad00d909d62088a34846b08d413a413b8102033c09d42eb89ca031c3db406d80da0bac2a288b48407000c101406d85d61c040368465855215221c1c0030002026a176c0f504110bae175820900da0acc176852485fb05e445142ed89ee01b2175c70103f61e220b5c413019e26a2036c79900ce1cd413988ad00d904ce51e878e80db01b437f862b04ae04cc1c188ef126e091433382890e9504ce3158133048a1d42099c3510c561bfc2a2816b053a09dc15f86790aaa14dc2c2861f0a361464232848f09be04cc47a416b8c561d42036c6ff0c561514033875b0d0e0bf414e8277057e091430f85550f3e14dc2c281351486146c28c8465017e01cc24784df00da0bb4175816b04ae23d23c4c62b0a8a2a2217ec75b0d0e1e2414e827705f91bfe13988ad0c5615143a88679032a18ea315c3af04e51606060862a84e709cc2c082b71521116e0ae86fe82db280c0b3802d02da283c036427384e6160403389cf0f4a082c3ad86d702ba125422d47a58dea019c0ae89cb00e6269c3d249cf8dea273c0ae8067113e059c54149cf80ce1a1c37f807502ba272e41e802d113d224e0ae88929353020c09e490f84ee09e436848ad8b1a2a323e6c27d0a3502d61b680b48f4b12a447287a509262aca3d2c7a50dfd06561238a9f03291e5e0fc88b488cb119409a40138026003404e43af851a288a144c289075d1a7e01580e08477085c11d467f80260014045463384f60bf2315c0c50cfd187e1ff852b14791686123857d032915a627e8512897b10cc25e4215842a08f22a4c28d05991476063882689d3027c41244e7855a052a259c45902d5121622c81b688eb137c2884465844227021ffc281018e04d21fbc02501c10ebe04c852b150904ce3a8877d0f1e0ae420783f70aaa144428a853708ce11640998482806b00d44fd42af83fe271a139c0670e69071e002800d00b506d614484b31485064600080e28207008c44d406784a2019a036c40f06ce10141d7406780ce06440368219121e09cc27481030a3e27c424283ff070a06d4456879706ea1da20dac2b1038e06d2139c067032229d4081c067041e064408182b104e618ac2738293090a07b423a899f0ad20abc125846489cf18ac139890f090a07b430f824b118512164878750855f1684157863284e7243c28e419193521f341288067148226a403382ab041e01b42738799090a0a4c4c786950d3e0a1c36185690aaa15242c28275032209ca4c7c41f0f31121620f86950d3e1214143898e9353019c155828b11e11f36036820b0f99263e4cc86c28c3f0a1c30f85ed0c8e2a9c361490f80ce0a2c15282ca91df272c3cb47cd89d222d23d2c4990f111c6e26f8a2a8e031bd4380867889d32a3c36b81f10eb5139e0f982e983d21b5a0e6c2e91351040e08189ce82af055c0aa81cc82e7083c27484e702e51c064c9879681ff040c07f801c8b0307a40fb86fe8407000404e406780ce01b42c082031169019e12d80668aa309e415f42af86860a4c20983690aa212ac5528a5a84e70a4c35684130a32050426f807304e505be1578a4880cf05bc38080671186092c31d470182de1d4229ec41b0f2105be29e829302dd069603c849903491b2e01280e28d7b03640d3453d8cf21af438a853d0c551b0e14e82be8d7b1a243a841a38326068a139c27303451a261458a228cbb15ec4e0435386a611421b1c40f06c518ae03686f48b2703640d144b38a7e12ca2c0c1df03d21b2a2bec999057915de1b881e5096215f2299c5330245155e13d81368a8b07cc0fb875a8243157c01181208a3b019c3a844f1854e0b2a082c105029902661448a6e80db01b43a882a30131))) (q (q (ReplayFast.packedGroup 6 0xb8a06ac0d701a9037e27e84f70ee9035627e80d509ee083c3ba8163053a07bc36f40d589ee083c0b1841b0dca1dc424a82ea807f11f423f803f09fa13dc3b9841b0ef1018629b8a7a807f115c466815f0a0e116428080d5045611fc22b806101be0c341938391007e05fe27e8228807f295401f8041122a05e447e40df81aa14042838459014e141423e815f041e09bc482818501bd0186030830d064e1404283847f08b2035411584fd041e089c0bf845708b2208c510880e80c3116423e80d500c2035c27e84f70f3a106c3d040618a0a1404283847f08b211f422b80a701aa057c030826f041e058c125860903ce037e4c8892680c309bc3ab80d701be188402a84fd0eb20f6440d8061007a00fc25b415f85be140428384570a0a11fc23e893b02be1dbc076c0ed12810b7e283847f08ae141416f415f8a0a115c06a80df0a0e116406b847f08fa24ec49882e102be0e4a170c30d064e24d43fc804100c1057e20d84f70ef20f6432440d588fa035427e84f70e7a106c3a240d58a0a1404283847f08b211f422b80a701aa1d24122815f0ede13944a0415f848a25041c7824512760dbc47a815f05ca158c2b782e1070a105c1ef42e1882a28543bb40d58a0a140423e80a701aa0b84181850708b2115c282847f06de119c1b18505043a13f410d436f9262087447d430389fa1d644bf83d5142a1d6a170c5050a0e11fc22b824505bf24ec23382e11261086e22b8459120a23ec427832706721f9206ac5050a02141c23f845908fa115c053846705be0dbc3ab84e501aa13f43ac83d1120605e410d89cd1236288443c40d592760c341938933060603521b7c5050a02141c23e8457014e11fc16f8467048a0d8e49d82e1861a0c9c3fc830312690b7e16f8757048a24c216fc4e512a624bc1e8824509fa1d620c3c45b0e8105fe134826b0786013411c40d58fde0e443fb40a781aa141423e80a702fe27ec1ed898b0c5505fe05380d50a0a1404283847f08b211f422b82e1030e05fc1b782df06c50dbe03188f9125e05e44d4891086c7140428384590a0a11fc23e845705c2029c0c3806301aa0d8c49d890502f2272c48d436387a213f43c2417f8a02141c22c850508fe11f422b82e102fe029c0c38063114613941b1872f09320dbc3694363814e27ec1c8845c81ab1414280850708fe116423e845705c2029c0c3806301aa228c272872881ab1414280847f08fa0b840bf80a701aa18ac1d689fb070e0d8c4b943ad879e0e4e27e877281ab262c06a4187939a0dcc1c88393075a242c0c38940875b1f943fb81790fd608dc3e38117025e18b21c9c391061a0c9c40587e50fee05e44d687ea81ab1d8424c83af0dc5029e0bf82e108ae11f422c847f0a0e140428280a701a90dce4a7880281ab273406a8a150c560dcc20b8415070b1de427a877286e70dcc50a862b025e0f0c11b838504521f941c483a7081e0e1c1b187e702f21fc21c2c327063624ac0c388f6845308a43f281790ff108a61148803009a0c34407437389fa0e1447f864507aa0dca1c2c62d0ee60f5c1b9ca150c5503563b780531036035447f864281ab1dbc06a862b07aa13f43ce40d58fda0352053c17f05c211f423f8505014e18ac1b78a1501ab262c06a42fd880a100c1d340d58df612643c140a785c2114c23e845908fe141c280806311460dcc1528a53014e1cec06a81fb12a1035634086fb06a2057403a883e814f11fc03182a514a61084170845708a611f422c85070a0214141d680d5144613fc02f889b051a0eec3c7838506c6226417e80a686e711f42838a2300ca0a34102436f8fda018a0bfc3af02fe1404283845911590d8e1b9836f0ec10bae477898082ff1414280850708fe116423e845308ae0b8430c836302fe18ac40a87e282ff019410282a5148a05fc410806282ff05fc0728393049218b42f7864300a60baa1c9c92d10ea24e41c987f486c7141450a850508ae140423e845308b211fc3f4862b06c60e1c376881582ba2422376c6ed0dc60dbc02988148fd3141422b8501075a114c22c847f0a0e240230cc47d0a0a1404283847f08b2114c22b82e10e52014c30c83ad142a1fa4480c0251136247a3f4c7290e820dcc1c288148c33141423f847d05c21ca4029873b0fd22084031861907ba206a410c98b144d1fa6282850708fe116423e845305c21ca4029874106e60f6c480893912e2206c0bc838713ee24623f1c6e30df60f6c272897886a31e3c535417f825e08dc0bf87e30fea05e43f4417f86a2061c0bf88ec86a323cc0bd890c85c3141c22c845305c2287c410893713ee247a170c5050a0e11f449b8501089611fc22c845308ae273c17087ed06a1208e427891702f224d23f6c28d04a5117622b84590a0e23ec4988179030e244c4fb880286a312544c5862b06a213f420a86de86a31254315835107aa0f6c41183bb09fa1be21ddc3ad08ba03541dd878f00bd0b861a880630fda0b84411c49500a6200c3f287f9104617fe0108391043a28aa170c063092a0b842ff47ed80c612544a887ed06a21894170c04f05c11fb60fd80630fda0c9c4a7c8fb030e24c249bc9cf08ae11f422c847f0896141c2808505126e271a170c8030fca1fe4411802107220b8412489868fdb200c3f287f9061a05e440789b90fd924de24a8493144a0e1c31583771132) (ReplayFast.packedGroup 6 0x6fc2228441097e239c25885ab011e176a115c2ab0b7507be0bc889e82ef054c44f8155114e05dc45a4185850229ba0bdc38d069d04d6127820c81c70e6417c408987d20f1a00cc0190b8501860aa88a6803302241f385a5045600640f7817b01c60a44134808902a6262403085b9049604d2030c5a5011207bc0bd801901c609a4148801902a626240c281e700c106160c28a7913261782115c17b0b39016e26f805a843b162421341ef84a200620c2c5d1043a16e20bdc1550112006412e8158811305bc0c280190112090c0bd80e3052216940a980610496079c2cb406184e61b0c26f855500c208aa0c2c08902f6092c2d1417b8bb6107c261841b0b5d02262d28089003209740a984c3026a177c20e85b4811300642d28007002a0944071829102f616e403a808882f700642d28153026b0a7413d80e70e3604d20adc3e5085d039e32e82bc80b702fc426401980b6276c21d80070776056c1f982f50032039c22384ed001e01740a9817b030a01444ef8598830b054c3e987b113ba1f7c1ca85c082f7001c00c80e70876111c276859b0b7e07bc2e4415b800e003c4ed805d088a110421d8447085e0df41d383630b8a0bf40c2405b888210ec02d848307f20ec202dc3bb000e003c02d815502a6037e06f815b114a05ec44e43bb87fa0ec621783ad888210ec0aa8153113e229c0be817702f6238445a89f90fc10e9e220800f06fe26ca16ec29d147a15ec16e422588120fcc213415981fa0ec2071c007003205640a98227044a13ac07143a586f210ba044c0891065074620c898e814b02943f041a190960684428415784521fea04bc1d102ae025a045c00b0002022a1cbc2b102950e4e24c839080130ac4004438b87fa08c21b7c28f081a281c1b7813e82030e2c08083c886df00dc1b789d2872309f451c82be826b09ec09a81c880c302fc0304387853a0e1613b85a08013052c004814885af031c16b405780b2015c00e437389fa03f426c436f80d200ac0044367808e0c0209bc0ad130604da004c00913190d8e004854c81970024065419b8012066a07fc00901fd05ce004817281bb002406e40978012025a1a9c00909390d1600484b4819b0024066433980122722184c00908910076004801c860709444da42fd85fa1f5418687d285fb0c9c18d88c485d700a417842e7874a08f2172c7950e2612c43c9414f829e1c32171c01f09050b8643e87d105bf0434433418f800a27920bfc1ed0aa100260bf8009031d0b7613b82470579072613d81c885ab0a8c16a42d9849a26d2164c28d04020b2216ac24d13fd0aee15d889e85a703142b541ef818a0b5200dc8030036203a0c7c4170bb9026e061882680370c3c40f401782322182004cabb0011004607788828013106400b85b306ee063c2d381f90136165400d801111b600242d481ef079a0fac1a2842302121f842b9888302261eda0f7c09b03de0b720c7c2a9131210542d84017802e026e16c818e802f2aec2d68abb002e004404d826d003604241698849012629042de42dd8b2a16c41eb88de85b30fbc0f742d38ba603bc2cf42b385660b4a16bc3ff0ada0e5a091c05502450b56272886e85a712ec0e84135933204d211cc20f049a0a8c11c42d1854e23c2166c48109ad0aee3f0817b114d05fe0bf85d4855f07cc361426f89da1452118c40d085508be37f831b06620c9c4a34229861a0c644004221864a20220c2c8c911a20c443ec417f830a05fc21783f90b8d06160c2817f0b8d06161bc85cf06f2110c21c837f094a239424985d882ff05fc16c88d504420c340c288de80130b6446a817f06120044004831100be1f82110c2d905ae233418588d4843b0b444fe421b83fa2672076c28b01d9078e0f18570830b061446d41ef85b20b7453341c9853a0af20c7c4150ba50616212899482ff0b5c4664161846208ba01cc30b00720d4a0afc487097a1292092c03d0249053e3b684b10ed505361df85868207038c12c80e881db096c15740df82b6062c0c1889081af0a3410082cc814f029c2338482807f0aa42924037854e0522010c5071185007e053845708b211fc2838505003e0dcc4e6832702fd007e282850108a6115c00f895305a6035c01f8459089624144bf897b029e06140bc8021043a124c2488495124e246c0b081c90a82150c4be84fd0aca0ce4173896509c2118c218401f81ae00fc22b845908fe112c283850101be1254076895b11f60dbc0c281791246244c2278103039208dc42d884312b2222427e8037003e0ce40b089490a820ed4231856705a903b601f80df092a124c06b80a70a02141427e830d08960ce410d85ff12d9037e053845708a6255c186896b09fa0ce206bc2df014d03560c78895114205ec3e840a7807e1414280850708fe116423e845308ae029c06a8747087610e427b80d7055a1c8c06f81f5048a248449d8941127e23d40768493092a08843b887630dca21dc17e840f06ce0e9c01581ab0366082405c80970299037e27785010a0e112c23f845908a6115c01f8505014e03543a384fd0e4609f414e841b0b96173412282bb1262250449f88f50aa6138c24984910b2211442908561095e10c206bc47f09ee13f406b80df083a1a9a06bc41b083e1a9206ac7470432112c06a80d7049613f427b8629083618ba06bc931127e23d424984950042)) (q (ReplayFast.packedGroup 6 0x3fa10dc3d305a503ce079801881cf09ec07341d985320762108c49911c907660ec839283c30b7c44341d388a61212012c029004a0ea20e0c1a7079106ee27c82e2834f15e41e2419b917e1ec43e8811d0fb1066621f848282ef28041e5408188ee09ba038c01d010201c206bc19901ad058e19883250ff902161078251146100d6042803481e709b4079415986e626b40ac413b88ea1132080c275146e099a07ac1630335006e15e801a81bb03ec06e408180fa0202079c41914c2105c35c40ed87da074a06ec0f30039036e07980c90259001e1f6801d000e296206bc07d00e2100c2ad406987de02b452f80f709b204044f0804708020074034855a8103020400e40d180f2125c0d340bb89ba02ec1c6409d88160a4a00cc01902de130c04e40cd87ea278a05ac371048d02b614a813a8133020c4d34051851e094a022c2a704be13c4135804480870d5c35940198c7203b412e80d70032026402180b50de6014405681c10aa902b60f684fa80a3102c06e82fb072e024404a823d03da03442ac85310aaa16140288073019a02b439e87a305ba1e72056c4950f99014605680b100a20dac24483f904361dca05ac6f303da02d206bc01901b6010a068c2c10d8605da00cc043013200642c6867703e606541af40198086006404c80d101ae07f455640d781ea07cc06b40f5853a0a6c36040d19482034206bc27d057e15542c28793150a1dea068c79303761dea00cc0990086097400c800903e607f45208677032a034414e833f0e7d034613e8633057e1cac06885548033097404c8009008605bc0f98019059a0a74319877a8013103400440b581ea22d200cc6730d06006434240998086097404c80b503c21c4c54585550a6e0df417e82d901ae19da0f0c713016a010c0f082b7152502d604c825d08e2026402180ed0e2602d417280a10421086e1ba87668423078415b8209116502d62c68677011e29cc236849f09160adc54585550a6e155c039855d0611026612e8043013202d406dc77b153a1bca05ac0b50ef6083429b85550e260784361816f0f2902d605a80ec813b027435940b58ef608440f08a8b0ab214c433b80db13b601cc05a87668133010c15b825d0132081c3cb87928423196c0fdc2950055026604c81fb05121dea0fdc785058a1c5a04cc09903f61afc20f816f0f4507ee13e81f902de08442aa8585150a1e1c20f86aa837707e413e84930a8e0e4425682970a4d026633b840d052a05040dd82b505ca1e4c13e81f90a8e1dea021c63906ca1d3c12e809908e2010a076c6b302de027206bca5d14fa1be2021c25d0cee010c50b83530f1a07ec30f87328087026412e804302de027c05082e506c61aca04ec41f0f29010e20589d3006e090c0b78043142e10b404e80a105ca03941bc800310da017402b80510fb902663bd826104ba19dc06b80ed013214ec2a582c90de60d140f481a481af1dec04c80770a76152c06b816f0d660b2410d8097083e1c6210dc41f0df9035e153824301ae285c04680e50436209a130c67704ba0984131841f02de0b363d182890f0d098e35f82890d5509861218a1701ca21c410dc0c101861ce2109c4e50a2d070e249837103ca0b3c264826304c2070a0bfc37f0599025e0ed819302fd021e15884a30522065c0fe80870436084c0428096816b014405a4369930a290a1b2ca470e9d0d8e429835781261c4a123c09301620d5c297421195161b0c38c4177848e1cfa04bc1770422025a1afc33f0e650c26389873305320e1212ec79104ba2aec18443538f26264c379434582ba1cca184c4170f29097612e879085ab07fc506425d82de14aa0e0c53714ba19da0a5ca19134a1034075803f085a08c4035825d1496101a024c2d500920702015c40d140e04fc01582ad01fe01a40a542fd87e629e216dc09f10a907ee0fd825b0e0d0b1614c82c4810701fc041801c819b03344f3425d881a26844d280eb00d60e6a02dc5850a6e29ec02d89c080130a5406d807d027e0204004408984ba022216cc40d08590b460fc82c789260e42162c1e10c650af615e8955062225a215ec329063a252207fc0ff02910aee0338726806300c4259429387fa10aa02bc057052617a4063862685270304062866c80af197c30a80c30e49001e00380568013001c0044287800e0dba065c007019503fe00380fe82e7001c0b940dd800e0372115c00706a505de0038344819b001c0664155800e0c2200ec01d000f001c0bb415386fe10ba01cc2450c990056470817d114d003e204837f13ad001e00a8153113e05544538007001e0aec1d6817d11b6238426889f3073e239446a80391199005600a85d683df0de44ec406185f2101a00cc493053a0e4200ac061002a00640368377075a236a00ac1ef052a0054115899e83df082c030c061051a0b1c222843b094e05540a9891f092a16da030c99f058a01840a981ef118508f61be842c814b2154052883c842f13cc10b823c80d701ac1ae82da849f0bcc17a835f06b20e642034035836e00d41b2410d90e604343f9417384a205ca121c28b05a108a618d822882b3095c0ac4125804a04920dec3e10379070615182d881bb0da406e4173855605ca065c293019505fe1438a6281470a6c0bf4015898a090c0a28155114e06fc2228441001e005425f80a311ce070442a4243898a) (ReplayFast.packedGroup 6 0x64c18a8818832702ac0c0832b062620220c0c32f065a0602055c19301560cc418d895e83930cdc4cb414f880210a2073c3c508022872010c29d0392039c2aa84df0b0a008428a40c58e6e031434040a18142053c45941d787fa1452091c22903b2048c34b816f083e1c0a091c65702460aa41e683f303ae1a42154c9db02461a3432b80c10432042c217837d011a0674413883901ca0f6450986928247285c32b82190216039437880c113b60ffc29c8535055221ac1f38123083a1b7a154c9db07ba1b6a091c2490245076611482a9142e07641e983d90df6276c36e42a98cae0304124804f0a6629ea14bc4930dcd089e0f381ff00d905ce152828b041e05cc113429381aa26dc0c64247838e0fda08fc82910820474423411b848e01d432c411985c21eec08c885c802f046c00b811f023a1eba08dc7bd110a046c42f428789261254347427585261aba139c8dd076a234a079c0f30b010056079801484e303cc15d418781e6061a11ac0f3046909ae079860684d303cc3be426781e61902131c0f30ca1097607986ac849f03cc34e423981e61d2a0f6c0f30da10736079872c837303cc30b41a981e61c820b8c0f30e8505ae07985ec829703cc34a414181e61baa09fc0f30dad04ee0798666826703cc33a412b81e6198a080c0f30e2103fe079870a81f303cc31d40f181e61d72076c0f30f150376079871c81b703cc3704095812a03fa069c29d0af9028e0458a6a810710342ba801c8043008409d407f84d206e2012c0f30cf10076110801907de08c40798751044200641f7823104420064136822100322984034822100320fbc06d80d304ce0e241618a5104ea028c0e6826b005e01fc041801d01ba0104012850309b1036e07980db0d2a1b1434e86bb03da03e2051c0f30ea209f426f80ed01461462076c0f30d2a2a7435640db814603cc0998734810705ac095889700fe0372012c41101a60e2452883e3004a040406d812d01f6020a075c0f302e21b5a06bc0f3029502b6079890e80fb03cc174407181e61da2034c221003201a405683ef052a13f407e80f10b1201f40a040698442006427e8221003201a404f8221003202b406b80dd07de16240d48295027e01c40768158819f014c0754071819e03240384155891a05520a9c3fb02a5028e079858f0a52028c37a406781e6019a117c0f30e6908862618220845303cc37a42218716107410ac0f30d69084607980930e29079e079871480db03cc03641e581e61e620a1c0f30ea100b60168a0f0285042601e8108827b09dc12281f3057102f60168a0f0279007606e80bd003900e60f3803902ba099403d40818102066427641dd84ee07742c1407b850a01ea065c34301950786079870483b70cec127400782d6269c03f8006812f097c04b40f989ca09ca078c25701f20aac078801c83b3298400c41c382ba068a0cec25d0a8a1a3a065c4130956032a05ac701016a08bc114822083030c5c4b14173833a05ca0bec18102f9005e00b87c2836b09442b441b185ce08e20d6c07700ea1b320c0c1e10232044c431417d8f921fe408787b88047008c4e8417990e20e544664175876e2352078c0f10429057e2a5817481d703ac0af416382c605f40c48179123905f6483818111d9058e49e88f302fa2432075c1ad02c603aa0d6c31f06560cb44004193902602ac18c880482bf1e7c408415780660bca0a5c69502ba1a7204bc3ef025d01ce13d81ac807f0f845194015802a052c164814b0c76005416a863102ae0234039803f083e057c04b85e50bea126412181b5142e1834272861082bf178c2f98243142e03940af409793b6018c3d38499012e014c2f44157850e00fc20f85f6812f0a140c98156807f025c01f863e812f01cc2f58a430a76152c30780970c05055e0ed8262829718ec00a81b10296187431881c303b20a740ab85eb03e618ca0ecc41f0385052e318814b0c39075e27282d6829718ec0d881cf053a107c0a585f503e618cc0fd85e48297073c20f814b02af0a540ab41cf82de18fa0d8c015036218c40e7861c80d701ac17f41cf8c0612640e1829d03ce0e420e1ca410c7d06c6318860f0c3a076430141ad87fe09142a7407b80f6164c4fe415f8bf614743024157805617da0a5c2c50bd503ae4a6896f064e204a035c36700d502d6380822f02ad01ae23789ad039d005631d81d7002a12a4035863515061802035c1d7002a12a4035407380f201dc2f1406b952a084430440158c6218f42498a1b016a00544d28287007e01cc2fa85770bf1005650d8493002a01ac07584b111ca057c47340eb8512179200ac8e5051a03ac1548465090e0b2c0d881ad094a058444f8453002902d62498a1b029600fc4d28073016a23940af88e70962183a05ac61303ca02d20a5c41f051217c42f280eb012612b40e1406b851217c201fc03f01d610344d2814b046210b4035827083af05bc0eb41e385360b420ebc1d7056a191c31186370c9209f4542858f0a52078c30982d1053617e40048296856b187415a863c83af18fc31e82b503ae186a15ac631053a0b420ebc2890bcd068e0eb81a281e7105407941eb83d6224a14bca9d0c150a4e24c869684df0aac4e2426393fa01ec35e42618122139a12ec0790c95091e03b80790ca508f603b80790cad01c619c807081a307c406840ff855a)))) (q (q (ReplayFast.packedGroup 6 0x216444c80cf10ad01160ff80448087080409d8132807708041144027948e009c099821902ba080413584c50245009e0998219002608040138167113d00de03a81a301b22972013c1330432004c100837b00c6014c3e5816d141e031c3dc40138026019c26281ff0402291c0468085004e004c01b8133047a057404d40378246011400a4013804e08040428a47011a00dc009803b13b6015451f8014807708f43d489db0229004e013837f010a0804523808d047a055c00a89d303fe080c00987ab054e0964074837f07fa097c1d5403793a607fc01b837f01a100de01b89d303fe10bc093849a804f010c1008085148e08f404681370f4e080401d804302d2009c22f80d704ae075a06bc9db00c500ee01d8201010a291c11e808d107d026e4178a09141627d4418883b03061e9a021c201148e07fc04f808d030900ee01d8a47008500ee06b813704020214523823d011a07fc0a9801502ae1e9c1bf81c7007610bc41283f101261ac4365809b0c9d054e100808d02e504de027805302a6005206bc20100ce035c52382270126021411e808d03fe13a2057c053015d02160ad8015026e08040ff81d50dce013c523808d0cde0a1403a80850d52274c24d87a682b709a426181ff013e1aa4100813707160234049866f0dce01d4412413783fe1c3a042c093026d010e0bd8015040207fc042808d044e055c1bf815b002a013c3d3849b038e274c4128109008620ac077869882f708040ff8085011a089c0b9c15304be28fc1fe84d51072144c41d80e1016e20d450887a682af042c03180550f4d03ae0fe807f01d504664cb811911a6237405e88ca8233055c07081191189055e46880bf1191054633782d10cf5051621789d5066a054209cc40308550496139888080430c9c010411b8652008208cc3250041014e0298020822b0db4010411386ea0082088c3230041043e1908020821b0cb4010410587b20082081c31d004103c618d802081c30c6401040db862e008206ac3150041033e189802081970c4401040bf861e008205ec30d004102ee1858020816f0cc401040b5865e0082055c24d0325029e1068138812b02541cb40a5878202ea050c45702ad027618f802080cb270c1c481a680931b1c5554031806204941fc804900ca0d2402b837905ed019618382550a25012612a8514806301242838237024a1a2401880d480930954092848107f2144411180a1134601244e98065140a0352024c1ef01420a9452289a3011a049405b8049013a0e0c052404981420a945228049014e03941fc8511044605ca053c3bd066606f2024c18f0091028623d8abf07f21444111812501a902761528a53142e040a024c0b7148e01240704089850e09d2042c11b047a1b22038c1ad02f5005e00b80710231005e00b810d022204543d9407d819e0d340104071821e045c08987b480d70ac44d8807d00d608b4082405b8182030c367405580aa008202bc34b0156008200dc01b0041014605a80208057089c0df8063030e081403389f5028a1284015835109a620940d089ae80570144031402180421d1c038805b00561a2450b805701ca21c2041c25509fa070428940698cfe1a7a02dc05b07fa28fc514825f00d2144428a84d5014d01a602d809d00d2289c02d40698d12016c51f8a2904be00ac517837d09aa280c078808d105e20ec0c4883280b700ac335805b14ba14ec2a5807504e20a1451481c3044d016e0c380da8057291c3a3802182de1db401086db00b601c454e876b08e21d7a010c0830cd6163403880830cd60a5401080690056107c34d4069810619ac0348063002a092c02782510ff1020e041829104fa0a7415b80850aaa0afc19f854881071c8c010c089056e01c4041866b07fa095c1228020811306a4038805b053a07ec335838501120e1430f8626811318b417e801480b709f40d48071033e102c26282b700b619ac041858d01420bec06580bd04161b6c0f5872280b707d414e82bf0aaa06a402d80738836006202dc53714f602fc038805b0eca29f4039862501121c8a0d4c41f0d45067e0d4819f083e1a820cfc1a903ea0a740f1819e835307d42628071056e06c40d4866a8363020c00a8063009e1f3c1048009041502862c681f9098a147c15b8207014106a60d485370aaa0aba0d4c20d0ebd015e05f8a1900ad05ee11e866080170bfc21f843d001505ae11e867100ea1ba2005c301001600340bd40f3849609240d440c781e605ac0dc80c704cd03c60788654834b107400c826d03a1067e16386a08327083c15181b0830f28bc036418582e203fc412413b82ba08a2095c13b035209ec095413b84ee0a0409d4181839a00e40f64171842208520a0c08d106603fe11e80ff0281048e09181ec81e703cc117415f8f9e091c432413980ce06140d440eb83fa26aa068c20309fd01e603c8014815702ac0c9818103b2201a03ec9b1136501ee072839b142901e6072819a807301e40cf801d007206a409589fd0c9a07a413c853b04ca0a6c14e82990a9601ec127817103c2034453a8186807300740a18039004901e603c819f00ce0074099827f053e03ac03e813b02be04e429d854b0349057e10f815f03490a7e122813380ce08ba07fc07900ea04ca078c19f047a01d433440c58e6e030406240dd81ba03fc14f80f081bb0a7414c80dc83b3) (q (ReplayFast.packedGroup 6 0x174002838d1252136c287405d805e03041ac8407016202f406c80a700060184019801905ea10dc1c6800d00ba05f420d81ce80c303040c782f505e210dc1ac8060800700bc06080a701b202c415681490152000c1ac80a48153030405380b11376115c0688359080e066417c402f805e02a405380b88153029c05880a881730ab40168148815302e44dd402f818a00bc01483830151031605380b101720bc2009c0d90162029c00940ad817a02b201fc0c5092a00fa064c7c501aa1f02016c02d0482032405880db8466118406f40c9805a090405884610319029620383a3014a143a057c0af12ea207406d8966805b0534016408f811e13341764067807602d403340bb81b6040c4474099813202ec06d881e8177035404c40b9817e0322019c0c1137a00cc1d0836106b2076c2038437017602e406e838c8127024c050400381820bc41778003086e10d4071834e817700cc05c852d0f11004e18082ff0866004a05bc30105fe003428d40af815e203405a8960813325a405a880e80df20dc010406d8fb6237407888d2808f051c0a4804706ce0ac403783b8807300e405b810311a1015e4dd82ef05d60bc42198a6d00ad0166036809900da01643ff80bb100d017e02f80cb021a0e0207dc4c10261017e26a80ca80b301b406d81111289010605f80fa807b016406e803d008227a202cc05f00b2056202fc0fd00be03740874077837605dc00fc455003e1442013c077004d043e0a28026801f003c013410d9316009a018c031004d041e09c802681cf039c013407b80f6009a082c21d004d040650b802681ff053c01340fb945a009a066c0cd004d03e6118802681eb089401340f3837a009a076c3a5004d03a651f802681cb29e401340e193b6009a06ec3e9004d03661f3802681af102401340d387f6009a068c37d004d033e1bc8026819710bc01340c9885a009a063c42b004d030e21380268183109401340bf8816009a05ec3fd004d027604e88cf017a231a04ec0cf013a2312059c257025902c61f98026815f03540818816815b018c053c3f9004d027e45e887d076a22e2028c34900a10256279823a804f0254013409b8022006204cc10d019e02743fd4075847a1b9c03a866e812f26dc00084b304a2083c267846b00fe2afc10b80f480a7014c3f0409594c22aec29e81e481270d64019839d0d0d021e07880e1017a1f3c4588305115502164168847022e210203bc3f90a29008601087d9119a032c4684021810a008407888c480db01b44a587fd01e2250a036c06d0042032c4ae406d900a02f4408406b8fa6043c3ed40678222232a02dc7e1119a032c46a404f892a0a5a022c6f70efd00ee01d87d6807f016c32b403981261f6201bc4fd060500b60168037119602ec4694037821e0354462402d919e231c05f88d8803b03e400e847100290076016801d075e180a00eca470bd618f424a8a69148e17ac03a863d0b1607c429889d30122005400e8113015d00b62fb841f039d00760f7806c800f00740038a0c804b001c514401d805a22d401c8a4106fe019c1bd802d004a050c01c81fd015a007400a80f306d600fc01b855905720a740f24037802a14c40278036807f019c00a80f3046a00fc2ac8531034a097425c814a80730dfc01c817105b500fe13e82b880730dfc033837b004a007400a802d02860dac11781e703ba013c2ac8531006f09840594025806e095c1bf837b04d20dfc01c8077004900e601b837f00ce0dec01f8045027e00e411c404586fe019c1bd8037007e06041228140807f0dfc016837b06d600fc012814300ce011429880b1012205c403580870aaa14dc0538268810f04f4117406b93e20372022c53b0ab2029c0e681dd020100fe1bf802d06d600fc1b48024807f07f40cb837f06f6019c04882b3004a00fc11c81cd01da0914069403f86fe00b4033812b14de14dc2aa81fd032e024415981430d86079201bc37f00ce00b41bd801501e600dc0a088a903fa134c460803f1066048404581af052500fe00a804f0fa20cf445b835504d100de1bf837b005a120401b803f004a00540278067026601dc060823902be0e1c266852301d900fe00a883d0242013c3e781af036606ac0b080de806f0dfc1bd808d01fe20f201ac22b02a900b61bf8037005a0dfc50d8034806f077c0f3403583d208a2016c37f0089009e0d28214801f0f9c3d2400983e607a436a81f3008a00dc0048665006e0cfc013800f14fa14fc2c781f3005a00d424782130e3d00d6261800f071e011401b800901ca009c02781d5018605fc03187b8804f011401b84c3012e00541be81d503e607a42fe84a3010e00d404a400f83e6050c0f9874d0986003c00a82fd012d003e01b802b032e0754007806b004e041c01f4027809e006408284c300c60fcc3ec400f83e6003c013403783e600da04bc1f303ee1882049c0e1101d02163ea80bd0fa501160f981428087088400c403b91b2046c463403783be1c22016c1f3004d00ae0f981e90da9009e0fb87528027000417a4007802611c402180270266004c10081ff008a001c01d81ff0402004c0998219004e011401580430506089c01b82630126027c425402b82ce27d40b2837b0406014c0b887ac800f089c11080190432104c4d080c9013203ec147802d04be085404b83ef000e024c250802b0082) (ReplayFast.packedGroup 5 0x5c0038010802f008c01a801d000203e4005808d0116268c055855f00d2005a008c3af004600d400e800101f200642548029010a0044044402981360672011c01d0546000407c800b13a600bc0808243020e0b2c003801900f201ec1468023005201c410d816a806b0074000803b0336002c01a403b8016063c00080f9020226fa01cc0070f35006e00d812e806f235c434811d117500d60e381088067014c12b8062803b002c00e402f80020432016c19113d5009e145825b0546083c27e81b5006e012436c401b803600f40018335068e095c0698019024a027c05980270446062443d401b800200f400c899711be23541da888280170004074802f0036010c12b800b003200b40678335068e094c146828b13ea00cc03a808d095220e442283b502c60ecc416823711c500b6086800b0701006e12f802d006a00bc00d402d84be00b201ac25f145204c4097803100bd00ce0278044805f00f412f804101ba04bc098800b01d200c41c0402d826200c4097402b807201b2003c007000500a6254811f007e209a012c0070701004e00080c6800f002c0688015000e018c02a87e08017038400080030026034400583050142095c098400b8006004c0148033004a000c00984cb099e002c02180d1005e028c261802b133603aa012c0030026041c26a84cb099e00b412b802500660d040e981b700fe11e404b8095006900ce0058003002620dc26a80d1124a021c457402f801601bc009402d8016000c00988370086034405180208053135451440138016004c12b801b8a26145423980fb00a1004e12b800301a214540098029146d004e0058118801b016403e812f009615fa005c0e102b100161b580ca8007032c000c0a7000a0004001850d0252002a002c0030a1a029c094800500260262002c0b1014e000c28680010252118428480d91132004c0578019005a00141db88050316257a005c03b00ce01aa002c005005d0006001850d014e036405e80b10182006c4f7800b01a200cc47280010c7a239c26388e08003029c001850d017a006c0a680b101b20724180800105fe10cc17a805b001a030400580b7080e0d7429681910032142c023804c80b7220443f811b0f75013607786b102f223a2019c0b101b2029c060801b001602dc1ad84068037006c001850911d603640528018803702c405380030a1a02b406d801a800700cc05380d9000611cc026823e8067029c0a68003814e000c056805a805f03243df40058176223405a888a8007004c05380d9017a02c401780330032000c030805d000a141447580a582ea220a02ec01505d605f2002c02f018203640588359080e))) (q (q (ReplayFast.packedGroup 3 0x3d401b802d0fad005600f801a801b00540128011019a015c006401f94c201ca00dc01f003605bc01c401b803e107c00d401f80020434003801f0016008c327866505420542011c289083e1aa200fc02f02de1e04144867c80330f4c00c401d86ce161c0a3401181ee004200dc0070d6d005e00081308023000400d400f800e0822005c2550002002c00884fd0a26144400f800f002a03b407280270106019426d84ec801f000400884fd0a26007c2888007001e009c241846901e60202007c011000213f428980170062007407f800f13da066a00ec001002213f4289833301cd005e00383cb020a0ccc03b4011805e) (ReplayFast.packedGroup 2 0x440048001001a03b4002800b116a003c0038397012207140e5813514ae1dfc4c981950dde1cc4148826e8023006c00a84c3039d00360008033003e073c008801d001a004c05f80d711be0094175809c801b004400e800d002e00ac01080bf0126030a00fc001000a042c00f802f0049007e02a80330002)) (q (ReplayFast.packedGroup 1 0x2c00d801500062aec3aa4003802a006c00280070cfa002c001808f1169001e0038001098607e40e7868b020209b446f80190d01001600a801b0016) (ReplayFast.packedGroup 0 0xc00080f88007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14025 : (runProg 6 (evenMask 217) (s14025,get4 s14025 0) p14025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s14025 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6842,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1242,(R u109 Z2314 109),Z4957⟩,⟨⟨Z290,(R (R Z7301 u16 16) u80 80),Z290,Z290⟩,(R u29 Z1506 29),(R u124 Z2671 124),Z5174⟩,⟨⟨Z551,Z7547,Z551,Z551⟩,(R Z1813 u103 103),(R u124 Z3080 124),Z5502⟩,⟨⟨(R u20 Z998 20),(R (R Z7847 u64 64) u128 128),(R u20 Z998 20),(R u20 Z998 20)⟩,(R (R Z2079 u72 72) u103 103),Z3861,(R (R Z5795 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6877 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1327,Z2435,Z5008⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z7412 u16 16) u80 80),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u29 Z1569 29),Z2773,Z5268⟩,⟨⟨(R Z586 u16 16),(R (R Z7642 u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1830,(R (R Z3233 u61 61) u64 64),Z5603⟩,⟨Z1114,Z2177,Z4104,Z5849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1411 91),(R u113 Z2514 113),Z5037⟩,⟨⟨Z471,(R (R Z7439 u16 16) u80 80),Z471,Z471⟩,(R (R Z1631 u16 16) u64 64),(R Z2837 u103 103),Z5302⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7731 u64 64) u128 128),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1860,Z3488,Z5643⟩,⟨Z1167,Z2231,Z4442,Z6771⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7181,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u29 Z1468 29),(R u113 Z2558 113),Z5118⟩,⟨⟨Z506,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z506,Z506⟩,Z1733,(R u62 Z2952 62),Z5468⟩,⟨⟨Z908,Z7774,Z908,Z908⟩,Z1963,Z3632,Z5757⟩,⟨(R u8 Z1209 8),Z2269,Z4718,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6850,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1252 u72 72) u84 84),(R u109 Z2356 109),Z4962⟩,⟨⟨(R Z294 u72 72),(R (R Z7361 u64 64) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2719 113),Z5186⟩,⟨⟨Z560,(R (R Z7560 u64 64) u128 128),Z560,Z560⟩,Z1818,(R u124 Z3088 124),(R (R Z5534 u39 39) u103 103)⟩,⟨(R u20 Z1004 20),(R u109 Z2110 109),Z3876,Z5807⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6912,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1356,(R (R Z2483 u80 80) u111 111),Z5015⟩,⟨⟨(R u8 Z360 8),(R (R Z7423 u16 16) u80 80),(R u8 Z360 8),(R u8 Z360 8)⟩,(R u93 Z1583 93),(R Z2784 u126 126),(R (R Z5277 u39 39) u103 103)⟩,⟨⟨Z611,(R (R Z7681 u64 64) u128 128),Z611,Z611⟩,Z1834,Z3318,Z5613⟩,⟨Z1121,Z2184,Z4216,Z6723⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7053 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z1427 20),(R u113 Z2521 113),Z5053⟩,⟨⟨Z486,(R (R Z7446 u16 16) u80 80),Z486,Z486⟩,(R Z1653 u80 80),(R Z2864 u64 64),Z5422⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R Z7740 u64 64) u128 128),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z1868,Z3528,Z5713⟩,⟨Z1181,(R Z2238 u111 111),Z4562,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7194 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1484 93),(R u113 Z2604 113),Z5148⟩,⟨⟨Z510,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z510,Z510⟩,Z1749,(R u124 Z2987 124),Z5474⟩,⟨⟨(R Z932 u84 84),(R (R Z7786 u64 64) u128 128),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1976,Z3672,(R (R Z5763 u39 39) u103 103)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z2275,Z4911,Z6813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6856,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1286 93),(R u109 Z2362 109),Z4972⟩,⟨⟨Z300,(R (R Z7398 u16 16) u80 80),Z300,Z300⟩,(R u93 Z1531 93),(R u62 Z2736 62),Z5215⟩,⟨⟨Z569,Z7594,Z569,Z569⟩,Z1822,(R (R u124 Z3101 124) u128 128),Z5554⟩,⟨Z1042,Z2150,Z3880,(R (R Z5823 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6933 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1391 91),(R u49 Z2505 49),(R (R Z5021 u39 39) u103 103)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z7428 u16 16) u80 80),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,(R u93 Z1593 93),Z2796,(R (R Z5285 u39 39) u103 103)⟩,⟨⟨(R Z617 u80 80),(R (R Z7696 u64 64) u128 128),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1838,Z3395,Z5624⟩,⟨Z1134,Z2188,Z4232,(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z7077 u16 16) u80 80),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u124 (R u91 Z1443 91) 124),(R u49 Z2532 49),Z5068⟩,⟨⟨Z497,(R (R Z7454 u16 16) u80 80),Z497,Z497⟩,(R (R Z1658 u80 80) u128 128),Z2879,Z5438⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7748,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1924,Z3613,(R (R Z5727 u39 39) u103 103)⟩,⟨Z1198,Z2244,Z4618,(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1490 93),(R u113 Z2614 113),Z5158⟩,⟨⟨(R u91 Z541 91),(R (R Z7511 u64 64) u128 128),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1760,(R u124 Z3026 124),(R (R Z5481 u39 39) u103 103)⟩,⟨⟨(R u91 Z979 91),Z7798,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u8 Z2046 8),Z3756,Z5773⟩,⟨(R u8 Z1217 8),Z2279,Z4920,Z6831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1307,(R u47 (R u45 Z2386 45) 47),Z4987⟩,⟨⟨(R Z347 u72 72),(R (R Z7403 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1555 29),(R u62 Z2754 62),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨Z579,Z7613,Z579,Z579⟩,Z1826,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z5576⟩,⟨(R u93 Z1076 93),Z2164,Z4070,(R (R Z5831 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6939 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1407 91),(R u113 Z2509 113),(R (R Z5030 u39 39) u103 103)⟩,⟨⟨(R u65 Z441 65),(R (R Z7435 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1627 u16 16),Z2820,(R (R Z5291 u39 39) u103 103)⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z7713,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,Z1854,Z3454,Z5632⟩,⟨Z1145,Z2217,Z4366,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨Z182,Z7088,Z182,Z182⟩,Z1451,(R u113 Z2552 113),Z5106⟩,⟨⟨Z502,(R (R Z7462 u16 16) u80 80),Z502,Z502⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2921 113),Z5464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7765 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1951,Z3617,Z5739⟩,⟨Z1203,Z2251,(R (R Z4636 u39 39) u103 103),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z7275,(R u8 Z263 8),(R u8 Z263 8)⟩,(R u29 Z1502 29),(R u124 Z2659 124),(R (R Z5167 u39 39) u103 103)⟩,⟨⟨(R u91 Z546 91),Z7528,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1788 u39 39),(R u124 Z3033 124),Z5488⟩,⟨⟨(R u20 Z991 20),Z7824,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2067,Z3823,Z5785⟩,⟨(R u8 Z1221 8),(R u124 Z2285 124),Z4936,(R (R Z6838 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6847 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1248 u72 72) u84 84),(R u109 Z2315 109),(R (R Z4958 u39 39) u103 103)⟩,⟨⟨Z291,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z291,Z291⟩,(R u62 (R u29 Z1507 29) 62),(R Z2677 u84 84),Z5179⟩,⟨⟨(R u91 Z555 91),Z7549,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1814 u103 103),(R u124 Z3082 124),Z5505⟩,⟨(R u20 Z999 20),(R (R Z2080 u72 72) u103 103),Z3866,Z5798⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6882 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1353,(R (R (R Z2461 u16 16) u46 46) u64 64),Z5011⟩,⟨⟨(R Z352 u103 103),(R (R Z7415 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 (R u91 Z1580 91) 93),Z2776,(R (R Z5269 u39 39) u103 103)⟩,⟨⟨(R Z591 u16 16),(R (R Z7651 u64 64) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1831,(R (R Z3259 u125 125) u128 128),(R (R Z5609 u39 39) u103 103)⟩,⟨Z1116,Z2180,Z4118,Z5859⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7000 u64 64) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1413,(R u113 Z2516 113),Z5038⟩,⟨⟨Z472,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z472,Z472⟩,(R (R Z1632 u16 16) u64 64),(R Z2838 u103 103),Z5303⟩,⟨⟨(R Z722 u77 77),Z7733,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1861,Z3495,Z5646⟩,⟨Z1172,Z2235,(R (R Z4522 u39 39) u103 103),Z6772⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z7187 u64 64) u128 128),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u29 Z1470 29),(R u49 Z2587 49),Z5122⟩,⟨⟨Z507,(R (R Z7481 u16 16) u80 80),Z507,Z507⟩,Z1735,(R u62 Z2953 62),Z5469⟩,⟨⟨Z927,Z7776,Z927,Z927⟩,Z1971,Z3637,Z5760⟩,⟨Z1210,Z2272,Z4906,Z6801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6853,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1253 u72 72) u84 84),(R u109 Z2357 109),Z4965⟩,⟨⟨(R Z295 u72 72),Z7362,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1527 93),(R u113 Z2720 113),Z5189⟩,⟨⟨Z565,(R (R Z7565 u64 64) u128 128),Z565,Z565⟩,Z1819,(R u124 Z3094 124),Z5537⟩,⟨(R u20 Z1005 20),(R u109 Z2122 109),Z3877,Z5810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6917 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1357,(R (R (R Z2484 u80 80) u111 111) u128 128),Z5016⟩,⟨⟨(R u8 Z366 8),(R (R Z7424 u16 16) u80 80),(R u8 Z366 8),(R u8 Z366 8)⟩,(R u93 (R u91 Z1590 91) 93),(R Z2786 u126 126),Z5279⟩,⟨⟨(R Z613 u80 80),Z7688,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1835,Z3337,Z5619⟩,⟨Z1124,Z2185,(R (R Z4222 u39 39) u103 103),(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7068 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z1430 20),Z2522,Z5058⟩,⟨⟨Z491,(R (R Z7447 u16 16) u80 80),Z491,Z491⟩,(R (R Z1655 u80 80) u128 128),Z2872,Z5426⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z7741,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1869,Z3531,Z5720⟩,⟨Z1184,(R Z2240 u111 111),Z4565,(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7195 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1485 93),(R u113 Z2605 113),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨Z511,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z511,Z511⟩,Z1755,(R u124 Z2988 124),Z5476⟩,⟨⟨(R Z933 u84 84),(R (R Z7790 u64 64) u128 128),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2030,Z3710,(R (R Z5764 u39 39) u103 103)⟩,⟨(R u20 Z1214 20),(R u124 Z2276 124),(R (R Z4913 u39 39) u103 103),Z6815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6857,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1287 93),(R u109 Z2364 109),Z4978⟩,⟨⟨(R u8 Z308 8),(R (R Z7399 u16 16) u80 80),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u93 Z1532 93),(R u62 Z2748 62),Z5216⟩,⟨⟨Z573,(R (R Z7596 u64 64) u128 128),Z573,Z573⟩,Z1823,(R (R u124 Z3103 124) u128 128),(R (R Z5560 u39 39) u103 103)⟩,⟨(R u29 Z1044 29),Z2151,Z3881,(R (R Z5824 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6935 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1394 91),(R u113 Z2506 113),Z5024⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z7430 u16 16) u80 80),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u93 Z1594 93),Z2815,(R (R Z5286 u39 39) u103 103)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z7702,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1850,Z3433,(R (R Z5626 u39 39) u103 103)⟩,⟨Z1135,Z2197,Z4240,Z6753⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z7078 u16 16) u80 80),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,(R u91 Z1445 91),(R u113 Z2549 113),Z5088⟩,⟨⟨Z498,(R (R Z7455 u16 16) u80 80),Z498,Z498⟩,(R u49 (R u1 Z1669 1) 49),Z2882,Z5439⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7753 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1936,Z3614,(R (R Z5728 u39 39) u103 103)⟩,⟨Z1199,Z2246,(R (R Z4628 u39 39) u103 103),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,Z7241,Z247,Z247⟩,(R u93 Z1493 93),(R u113 Z2615 113),Z5159⟩,⟨⟨Z542,Z7517,Z542,Z542⟩,Z1761,(R u124 (R u91 Z3029 91) 124),(R (R Z5482 u39 39) u103 103)⟩,⟨⟨(R u91 Z980 91),Z7800,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u8 Z2048 8),Z3764,Z5775⟩,⟨(R u20 (R u8 Z1218 8) 20),(R u124 Z2280 124),Z4922,Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6868 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1321,(R u47 (R u45 Z2394 45) 47),Z5003⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7404 u16 16) u80 80),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u29 Z1556 29),Z2757,Z5237⟩,⟨⟨Z580,(R (R Z7617 u64 64) u128 128),Z580,Z580⟩,Z1827,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z5577⟩,⟨(R u93 Z1077 93),Z2166,Z4082,(R (R Z5834 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6940 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1408 91),(R u113 Z2510 113),(R (R Z5031 u39 39) u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z7436 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1628 u64 64),Z2822,Z5293⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7717 u64 64) u128 128),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1855,Z3455,Z5634⟩,⟨Z1146,Z2218,(R (R Z4390 u39 39) u103 103),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z7136 u64 64) u128 128),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u124 Z1452 124),(R u113 Z2555 113),Z5109⟩,⟨⟨Z503,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z503,Z503⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2927 113),(R (R Z5465 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z7767 u64 64) u128 128),Z883,Z883⟩,Z1953,Z3618,Z5743⟩,⟨(R u8 Z1204 8),Z2253,(R (R Z4646 u39 39) u103 103),(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨Z267,(R (R Z7293 u16 16) u80 80),Z267,Z267⟩,(R u29 Z1503 29),(R u124 Z2662 124),(R (R Z5168 u39 39) u103 103)⟩,⟨⟨Z547,(R (R Z7530 u64 64) u128 128),Z547,Z547⟩,(R Z1791 u39 39),(R u124 (R u91 Z3034 91) 124),Z5490⟩,⟨⟨(R u20 Z992 20),(R (R Z7826 u64 64) u128 128),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2068,Z3826,(R (R Z5790 u39 39) u103 103)⟩,⟨Z1229,Z2286,Z4953,Z6839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6848,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1250 u72 72) u84 84),(R u109 Z2322 109),Z4959⟩,⟨⟨Z292,Z7346,Z292,Z292⟩,(R u29 Z1508 29),(R u49 Z2688 49),Z5182⟩,⟨⟨Z556,(R (R Z7551 u64 64) u128 128),Z556,Z556⟩,Z1815,(R u124 Z3086 124),Z5516⟩,⟨(R u20 Z1000 20),(R (R Z2081 u72 72) u103 103),Z3874,Z5803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6886 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1354,Z2472,(R (R Z5013 u39 39) u103 103)⟩,⟨⟨(R u8 Z354 8),(R (R Z7417 u16 16) u80 80),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u93 Z1581 93),(R Z2781 u126 126),Z5271⟩,⟨⟨Z593,(R (R Z7659 u64 64) u128 128),Z593,Z593⟩,Z1832,(R (R (R Z3260 u111 111) u125 125) u128 128),Z5610⟩,⟨Z1118,Z2182,(R (R Z4158 u39 39) u103 103),Z5865⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7004,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1424 20),(R u113 Z2517 113),Z5043⟩,⟨⟨Z475,(R (R Z7444 u16 16) u80 80),Z475,Z475⟩,Z1637,Z2840,Z5306⟩,⟨⟨Z724,Z7734,Z724,Z724⟩,Z1862,Z3512,Z5649⟩,⟨Z1177,(R Z2236 u111 111),(R (R Z4558 u39 39) u103 103),Z6773⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z7190 u16 16) u80 80),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u29 Z1474 29),(R u49 Z2591 49),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z508,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z508,Z508⟩,Z1736,(R u62 Z2965 62),Z5472⟩,⟨⟨(R Z930 u84 84),(R (R Z7781 u64 64) u128 128),(R Z930 u84 84),(R Z930 u84 84)⟩,Z1973,Z3639,(R (R Z5761 u39 39) u103 103)⟩,⟨(R u8 Z1211 8),Z2273,Z4907,(R (R Z6805 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1254,(R u109 Z2359 109),Z4966⟩,⟨⟨(R Z297 u72 72),Z7364,(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1528 93),(R Z2731 u125 125),Z5212⟩,⟨⟨Z567,Z7583,Z567,Z567⟩,Z1820,(R u124 Z3098 124),(R (R Z5543 u39 39) u103 103)⟩,⟨(R u20 Z1009 20),Z2133,Z3878,(R (R Z5817 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6927,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1359,(R (R (R Z2485 u80 80) u111 111) u128 128),Z5017⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z7426 u16 16) u80 80),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,(R u93 (R u91 Z1591 91) 93),Z2787,Z5280⟩,⟨⟨(R Z614 u80 80),Z7692,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1836,Z3339,Z5620⟩,⟨Z1125,Z2186,(R (R Z4224 u39 39) u103 103),(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7071 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1440 91),(R u49 Z2527 49),Z5064⟩,⟨⟨Z492,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z492,Z492⟩,(R (R Z1656 u80 80) u128 128),Z2876,Z5434⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z7742,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,Z1870,Z3536,(R (R Z5725 u39 39) u103 103)⟩,⟨Z1196,Z2242,Z4567,(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7198 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1486 93),(R u113 Z2612 113),Z5150⟩,⟨⟨Z512,Z7496,Z512,Z512⟩,Z1756,(R Z2997 u126 126),Z5477⟩,⟨⟨Z934,(R (R Z7795 u64 64) u128 128),Z934,Z934⟩,(R u8 Z2043 8),Z3715,(R (R Z5767 u39 39) u103 103)⟩,⟨(R u8 Z1215 8),Z2277,Z4916,(R (R Z6817 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6858,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 (R u91 Z1292 91) 93),(R u47 (R u45 Z2383 45) 47),Z4981⟩,⟨⟨Z340,(R (R Z7400 u16 16) u80 80),Z340,Z340⟩,(R u93 Z1534 93),(R u62 Z2749 62),Z5217⟩,⟨⟨Z574,Z7602,Z574,Z574⟩,Z1824,(R (R u124 Z3104 124) u128 128),(R (R Z5561 u39 39) u103 103)⟩,⟨Z1065,Z2156,Z4056,(R (R Z5827 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6937 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1402 91),(R u113 Z2507 113),Z5025⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R u93 Z1595 93),Z2817,(R (R Z5287 u39 39) u103 103)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z7704 u64 64) u128 128),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,Z1851,Z3434,(R (R Z5627 u39 39) u103 103)⟩,⟨Z1143,Z2198,Z4250,Z6757⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u124 (R u91 Z1446 91) 124),(R u113 Z2550 113),Z5092⟩,⟨⟨Z500,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z500,Z500⟩,(R u49 (R u1 Z1675 1) 49),Z2885,(R (R Z5456 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7758 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1943,Z3615,(R (R Z5731 u39 39) u103 103)⟩,⟨Z1201,Z2247,(R (R Z4632 u39 39) u103 103),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z7243,(R u8 Z261 8),(R u8 Z261 8)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2616 113),Z5160⟩,⟨⟨(R u91 Z544 91),(R (R Z7521 u64 64) u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1762,(R u124 Z3031 124),(R (R Z5483 u39 39) u103 103)⟩,⟨⟨(R Z985 u84 84),Z7806,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u8 Z2049 8),Z3765,Z5778⟩,⟨(R u20 Z1219 20),Z2281,Z4923,Z6834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6872,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1322,(R u47 (R u45 Z2395 45) 47),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7405 u16 16) u80 80),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1557 29),Z2764,Z5242⟩,⟨⟨Z581,Z7618,Z581,Z581⟩,Z1828,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z5580⟩,⟨(R u93 Z1083 93),Z2171,(R (R Z4090 u39 39) u103 103),Z5839⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1409 91),(R u113 Z2511 113),(R (R Z5032 u39 39) u103 103)⟩,⟨⟨(R Z455 u77 77),(R (R Z7437 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R Z1629 u16 16) u64 64),Z2835,Z5298⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z7718,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1857,Z3456,Z5639⟩,⟨Z1147,Z2219,(R (R Z4392 u39 39) u103 103),Z6768⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7173 u16 16) u80 80),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u124 Z1455 124),(R u113 Z2556 113),Z5110⟩,⟨⟨Z504,(R (R Z7468 u16 16) u80 80),Z504,Z504⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2933 113),Z5466⟩,⟨⟨(R u20 Z894 20),Z7769,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1954,Z3619,Z5746⟩,⟨(R u20 Z1206 20),Z2257,(R (R Z4648 u39 39) u103 103),(R (R Z6789 u16 16) u80 80)⟩⟩,⟨⟨⟨Z281,(R (R Z7296 u16 16) u80 80),Z281,Z281⟩,(R u62 (R u29 Z1504 29) 62),(R u124 Z2665 124),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R u91 Z548 91),Z7536,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1800,(R u124 (R u91 Z3035 91) 124),Z5498⟩,⟨⟨(R u20 Z993 20),(R (R Z7829 u64 64) u128 128),(R u20 Z993 20),(R u20 Z993 20)⟩,Z2070,Z3827,(R (R Z5791 u39 39) u103 103)⟩,⟨Z1231,(R u124 Z2287 124),Z4955,Z6840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6849,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1251 u72 72),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4961⟩,⟨⟨Z293,(R (R Z7352 u64 64) u128 128),Z293,Z293⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2708 113),Z5183⟩,⟨⟨(R u91 Z557 91),Z7552,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1817 u103 103),(R u124 Z3087 124),Z5532⟩,⟨(R u20 Z1003 20),(R Z2082 u72 72),Z3875,Z5806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6902 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1355,(R (R Z2482 u111 111) u128 128),Z5014⟩,⟨⟨(R u8 Z357 8),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u8 Z357 8),(R u8 Z357 8)⟩,(R u93 Z1582 93),(R Z2782 u126 126),Z5276⟩,⟨⟨Z600,(R (R Z7672 u64 64) u128 128),Z600,Z600⟩,Z1833,(R (R (R Z3261 u111 111) u125 125) u128 128),Z5612⟩,⟨Z1119,Z2183,Z4212,(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1425,(R u113 Z2519 113),Z5050⟩,⟨⟨Z478,(R (R Z7445 u16 16) u80 80),Z478,Z478⟩,Z1643,Z2841,Z5420⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z7735,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z1863,Z3525,(R (R Z5709 u39 39) u103 103)⟩,⟨Z1180,(R Z2237 u111 111),(R (R Z4560 u39 39) u103 103),Z6776⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7191 u16 16) u80 80),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2603 113),Z5143⟩,⟨⟨Z509,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z509,Z509⟩,Z1737,(R u124 Z2976 124),(R (R Z5473 u39 39) u103 103)⟩,⟨⟨(R Z931 u84 84),Z7785,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1975,Z3642,(R (R Z5762 u39 39) u103 103)⟩,⟨(R u20 Z1212 20),(R u124 Z2274 124),Z4910,Z6810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6855 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 (R u91 Z1281 91) 93),(R u109 Z2360 109),(R (R Z4971 u39 39) u103 103)⟩,⟨⟨(R Z299 u72 72),Z7371,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u93 Z1529 93),Z2734,Z5213⟩,⟨⟨Z568,(R (R Z7587 u64 64) u128 128),Z568,Z568⟩,Z1821,(R (R u124 Z3100 124) u128 128),(R (R Z5551 u39 39) u103 103)⟩,⟨(R u20 Z1010 20),Z2136,Z3879,(R (R Z5818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6932 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1388 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z5020⟩,⟨⟨(R u8 Z376 8),(R (R Z7427 u16 16) u80 80),(R u8 Z376 8),(R u8 Z376 8)⟩,(R u93 (R u91 Z1592 91) 93),Z2792,Z5281⟩,⟨⟨(R Z616 u80 80),Z7694,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1837,Z3393,Z5621⟩,⟨Z1133,Z2187,Z4230,Z6748⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z7074 u16 16) u80 80),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,(R u91 Z1442 91),(R u49 Z2530 49),(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z496,(R (R Z7453 u16 16) u80 80),Z496,Z496⟩,(R (R Z1657 u80 80) u128 128),Z2878,Z5436⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7747 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1920 u103 103),Z3589,(R (R Z5726 u39 39) u103 103)⟩,⟨Z1197,Z2243,(R (R Z4592 u39 39) u103 103),(R (R Z6781 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7199 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1489 93),(R u113 Z2613 113),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z519,(R (R Z7500 u64 64) u128 128),Z519,Z519⟩,Z1759,Z2999,Z5480⟩,⟨⟨Z936,Z7797,Z936,Z936⟩,(R u8 Z2045 8),Z3729,Z5770⟩,⟨Z1216,(R u124 Z2278 124),Z4917,Z6829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6861,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 (R u91 Z1293 91) 93),(R u47 (R u45 Z2385 45) 47),Z4986⟩,⟨⟨Z343,(R (R Z7402 u16 16) u80 80),Z343,Z343⟩,Z1553,Z2750,Z5218⟩,⟨⟨Z575,(R (R Z7604 u64 64) u128 128),Z575,Z575⟩,Z1825,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z5573⟩,⟨(R u93 Z1070 93),(R (R Z2159 u41 41) u46 46),Z4062,(R (R Z5828 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6938 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1406 91),(R u113 Z2508 113),Z5028⟩,⟨⟨(R u65 Z434 65),(R (R Z7434 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1606,Z2818,(R (R Z5288 u39 39) u103 103)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z7711 u64 64) u128 128),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,Z1853,Z3452,(R (R Z5628 u39 39) u103 103)⟩,⟨Z1144,Z2209,(R (R Z4338 u39 39) u103 103),Z6761⟩⟩,⟨⟨⟨Z176,Z7086,Z176,Z176⟩,(R u124 (R u91 Z1449 91) 124),(R u113 Z2551 113),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨Z501,(R (R Z7461 u16 16) u80 80),Z501,Z501⟩,(R u113 (R u65 Z1695 65) 113),(R Z2892 u128 128),Z5459⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7762 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1948 u37 37) u46 46),Z3616,Z5734⟩,⟨(R u20 Z1202 20),Z2249,(R (R Z4634 u39 39) u103 103),(R (R Z6785 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R Z7247 u64 64) u128 128),(R u8 Z262 8),(R u8 Z262 8)⟩,(R u29 Z1501 29),(R u113 Z2617 113),(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z545,Z7522,Z545,Z545⟩,Z1763,(R u124 (R u91 Z3032 91) 124),(R (R Z5484 u39 39) u103 103)⟩,⟨⟨(R u20 Z990 20),(R (R Z7816 u64 64) u128 128),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u8 Z2050 8),Z3817,Z5779⟩,⟨(R u20 (R u8 Z1220 8) 20),(R u124 Z2284 124),(R (R Z4929 u39 39) u103 103),Z6836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6873 u64 64) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1323,(R u47 (R u45 Z2398 45) 47),Z5007⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u29 Z1568 29),Z2770,Z5263⟩,⟨⟨Z585,(R (R Z7626 u64 64) u128 128),Z585,Z585⟩,Z1829,Z3211,(R (R Z5600 u39 39) u103 103)⟩,⟨Z1095,Z2175,(R (R Z4092 u39 39) u103 103),Z5843⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6958 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1410 91),(R u113 Z2512 113),(R (R Z5035 u39 39) u103 103)⟩,⟨⟨Z459,(R (R Z7438 u16 16) u80 80),Z459,Z459⟩,(R (R Z1630 u16 16) u64 64),(R Z2836 u103 103),Z5299⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z7726 u64 64) u128 128),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1859,Z3458,Z5642⟩,⟨Z1148,Z2224,Z4430,Z6770⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z7177,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u124 Z1458 124),(R u113 Z2557 113),Z5117⟩,⟨⟨Z505,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z505,Z505⟩,Z1723,Z2946,Z5467⟩,⟨⟨(R u20 Z897 20),Z7770,(R u20 Z897 20),(R u20 Z897 20)⟩,Z1961,Z3620,(R (R Z5753 u39 39) u103 103)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z2263 u60 60),Z4690,(R (R Z6790 u16 16) u80 80)⟩⟩,⟨⟨⟨Z282,(R (R Z7297 u16 16) u80 80),Z282,Z282⟩,(R u29 Z1505 29),(R u124 Z2668 124),Z5173⟩,⟨⟨(R u91 Z550 91),(R (R Z7538 u64 64) u128 128),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1812 u103 103),(R u91 Z3044 91),Z5499⟩,⟨⟨(R u20 Z997 20),(R (R Z7831 u64 64) u128 128),(R u20 Z997 20),(R u20 Z997 20)⟩,Z2073,Z3830,(R (R Z5792 u39 39) u103 103)⟩,⟨Z1236,(R u124 Z2288 124),Z4956,Z6841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14025 ok14025)
