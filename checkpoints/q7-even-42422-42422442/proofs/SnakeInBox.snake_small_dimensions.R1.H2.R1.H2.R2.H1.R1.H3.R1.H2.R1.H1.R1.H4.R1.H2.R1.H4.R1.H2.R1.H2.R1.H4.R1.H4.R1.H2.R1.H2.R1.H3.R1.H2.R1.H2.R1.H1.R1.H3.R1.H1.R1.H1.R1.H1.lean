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
private def s23342 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116991671687995444) (lf 155655) (lf 155655)) (node (lf 1351104630041640972) (lf 8265060171711282511912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 102762974726246480931749908) (lf 9150666047623862812768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298276040563618513076)) (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 7379508373079091216430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321425) (lf 7231862344203410636812) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 12147925125) (lf 918829986595848208) (lf 12147925125) (lf 12147925125)) (node (lf 2621505) (lf 9371954894725486215220) (lf 2621505) (lf 2621505)) (node (lf 136904835915977) (lf 108862657576996) (lf 136904835915977) (lf 136904835915977)) (lf 3539291)) (node (node (lf 99517413499013) (lf 8264916051025648255006) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 116561655005256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 130857453863016) (lf 69826572574767) (lf 69826572574767)) (lf 138549404860432))) (node (node (node (lf 7158066364012550996100) (lf 1144014371850010678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9150593959243499175976) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917328870719638) (lf 6124958618387998687240) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121131065)) (node (node (lf 3020005387) (lf 1117010366271782998) (lf 3020005387) (lf 3020005387)) (node (lf 828762948696850582) (lf 7822320302841473335342) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925283) (lf 134149814779916) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 10671546503) (lf 1144013269854748688) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 131953610063926) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342701)) (node (node (lf 88859811120682653817520134) (lf 10603724830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 123158993305676) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 1116982328389730334))) (node (node (node (lf 13221666949) (lf 963880284506996808) (lf 13221666949) (lf 13221666949)) (node (lf 131953073684648) (lf 1008900880973955116) (lf 131953073684648) (lf 131953073684648)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741)) (lf 139104597278908)) (node (node (lf 17043571204107) (lf 774706000279355408) (lf 17043571204107) (lf 17043571204107)) (node (lf 136901614297269) (lf 8265105211006091182126) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638241445) (lf 134149948997646) (lf 15638241445) (lf 15638241445)) (lf 3277107)) (node (node (lf 19059081228) (lf 954873077803057168) (lf 19059081228) (lf 19059081228)) (node (lf 127007083520135) (lf 13690830912) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 1507384) (lf 68727060930605) (lf 68727060930605)) (lf 3473789)) (node (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (lf 958579) (lf 11544059948))) (node (node (node (lf 10134610055) (lf 14228414548) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523620447) (lf 9002947931467330224136) (lf 8523620447) (lf 8523620447)) (lf 3293443)) (node (node (lf 44531361882121) (lf 1116985074618007568) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466539) (lf 7822338320538517733428) (lf 1466539) (lf 1466539)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 352291) (lf 16912449552) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1144030862041055296) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 114362497499206) (lf 139104396091597) (lf 139104396091597)) (lf 109955994902544)) (node (node (lf 15637749925) (lf 98967321215016) (lf 15637749925) (lf 15637749925)) (node (lf 131955422757064) (lf 139654620758136) (lf 131955422757064) (lf 131955422757064)) (lf 68727329169461) (lf 954858789453594670)))) (node (node (node (node (lf 1204357) (lf 100060054945846) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269653364932) (lf 9372063005305799114848) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298276040562678857908)) (node (node (lf 900812293645844612) (lf 17046986878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772796967) (lf 8264961095818015064110) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 7674674273965792755724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 1237015) (lf 1080959575597105168) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1008906378532094006) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 1343524) (lf 132506789388457) (lf 132506789388457)) (lf 3490145)) (node (node (lf 8412490009117514285188) (lf 7379481342685233922078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328511995280900106) (lf 136352864600136) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203907735787) (lf 1949806) (lf 140203907735787) (lf 140203907735787)) (lf 139646432993296))) (node (node (node (lf 1409392645) (lf 1597504) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 783720897457799212) (lf 12819226791) (lf 12819226791)) (node (lf 778333) (lf 82472499068936) (lf 778333) (lf 778333)) (lf 136905574121656)) (node (node (lf 5167521805) (lf 1117015865977405536) (lf 5167521805) (lf 5167521805)) (node (lf 35737953558581) (lf 7896125293534955274286) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 14429642887) (lf 1116992771199516688) (lf 14429642887) (lf 14429642887)) (node (lf 125908377247941) (lf 8265096208204882935862) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 134151559610406) (lf 7315742763) (lf 7315742763)) (lf 3408241)) (node (node (lf 100617059360903) (lf 7527172388865490616350) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662138960) (lf 810740302842593320))) (node (node (node (lf 1543577607) (lf 13691805772) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 761941) (lf 7674674271766769500168) (lf 761941) (lf 761941)) (lf 210015244632158)) (node (node (lf 25840603750407) (lf 900806791724777488) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416622761) (lf 8264961099116549947444) (lf 12416622761) (lf 12416622761)) (node (lf 16443547845) (lf 107762072190996) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 156136825323532) (lf 1135017065582231568) (lf 156136825323532) (lf 156136825323532)) (node (lf 1035937878814244998) (lf 1135019264605519936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 134152767569976) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707)) (node (node (lf 57728185999369) (lf 9298122870339612098590) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (lf 16443662547) (lf 1008900885470511148))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (node (lf 11363446580124630417428) (lf 139649520484396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8523603999) (lf 1114120) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 1543675923) (lf 810742494416699408) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 123157382692916) (lf 16980091053) (lf 16980091053)) (node (lf 15503777959) (lf 134150485868566) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 1400995) (lf 1144030862041055248) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1117015860944044096) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 134153707094086) (lf 139104127590573) (lf 139104127590573)) (lf 548880)) (node (node (lf 8560118005452542083208) (lf 9297969753449839362088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (lf 139104664576213) (lf 98966985769012)))) (node (node (node (node (lf 1204359) (lf 954863187500105782) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523767895)) (node (node (lf 5033287691) (lf 1008922875703066708) (lf 5033287691) (lf 5033287691)) (node (lf 3691405335) (lf 954858784151830574) (lf 3691405335) (lf 3691405335)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 47832447049751) (lf 819754091852234768) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 8560118003799113007142) (lf 136905372803273) (lf 136905372803273)) (lf 3228003)) (node (node (lf 30239724216359) (lf 9150395795362336374814) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (lf 140203907735727) (lf 819744752982736926))) (node (node (node (lf 4630814725) (lf 117660831105088) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 7822230229749414133804) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810643) (lf 7305649318299359805448) (lf 1810643) (lf 1810643)) (lf 136905574121656)) (node (node (lf 81000834017446539126980612) (lf 1135039058432458864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023607) (lf 116559910174766) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 101164599672846) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1237141) (lf 524304) (lf 1237141) (lf 1237141)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 107764488110136) (lf 16040943819) (lf 16040943819)) (lf 3342711)) (node (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629957) (lf 9150593979034708475980) (lf 130306960629957) (lf 130306960629957)) (lf 132507192074449) (lf 13087604776))) (node (node (node (lf 2617368583) (lf 1008918479804039244) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (lf 140203706269886)) (node (node (lf 96217938911367) (lf 1144001175226662928) (lf 96217938911367) (lf 96217938911367)) (node (lf 1116994424628740264) (lf 1116991671687970868) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7047274535) (lf 134150351650836) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 157236471259150) (lf 1117004865827602448) (lf 157236471259150) (lf 157236471259150)) (node (lf 44535120453701) (lf 15033172032) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057873101) (lf 9002947964452679057476) (lf 132507057873101) (lf 132507057873101)) (lf 112161125400643)) (node (node (lf 92919941079177) (lf 9372026940224896368670) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 131956428636256) (lf 53331750363153) (lf 53331750363153)) (lf 66528306159669) (lf 1135001675037114412))) (node (node (node (lf 22541129293831) (lf 15033720928) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 130851011411976) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 1220629) (lf 11543085072) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 57731139051561) (lf 91270471270436) (lf 57731139051561) (lf 57731139051561)) (lf 3424597)) (node (node (lf 55528894308389) (lf 6715371534432717832222) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 1144046255204073536) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167084) (lf 134153707094086) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 117658683621392)) (node (node (lf 11745468587) (lf 8264961092519480180776) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 9298239993616737894484) (lf 16309215443) (lf 16309215443)) (lf 139104933028021) (lf 12080930868)))) (node (node (node (node (lf 1335435) (lf 1116992774085738550) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 76974940848136) (lf 5839052823) (lf 5839052823)) (lf 6912925751)) (node (node (lf 13624500363) (lf 1117009263874179139) (lf 13624500363) (lf 13624500363)) (node (lf 105015642742935) (lf 1135002771931004974) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892547) (lf 114358605185036) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 10256777044239291965446) (lf 12080021520) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97926681079912863791333380) (lf 9371864823832450269238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 108862791794726) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178861)) (node (node (lf 56628540203047) (lf 9150404802561591132190) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 9298239987019668127816) (lf 59928551710733) (lf 59928551710733)) (lf 1080995317913796782) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 139646432993344) (lf 10000375941) (lf 10000375941)) (node (lf 16174669997) (lf 100067101294636) (lf 16174669997) (lf 16174669997)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 1711436585663037532)) (node (node (lf 112159649513604) (lf 1144050655733727352) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524816023593) (lf 136351119769646) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 114358739402766) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 1220745) (lf 138546787123216) (lf 1220745) (lf 1220745)) (node (lf 98531217821732469624815622) (lf 9298276005921082507318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 8707800052675719594040) (lf 68727060930667) (lf 68727060930667)) (lf 3375485)) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 9372081008709192351820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177961) (lf 1135014319756378152))) (node (node (node (lf 9597689991) (lf 1117004870861127756) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9150503889449974857772) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 9002902895471056437256) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 95668115988614) (lf 92363272028176) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 843847) (lf 91269531746326) (lf 843847) (lf 843847)) (lf 3522881)) (node (node (lf 1835166) (lf 14362001424) (lf 1835166) (lf 1835166)) (node (lf 44535120453641) (lf 17046683712) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 1605700) (lf 130307900154029) (lf 130307900154029)) (lf 98966985670672)) (node (node (lf 15637749927) (lf 7527046293573482151976) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 136355548954736) (lf 132505178579145) (lf 132505178579145)) (lf 68727597867061) (lf 819750800632234030))) (node (node (node (lf 9740205138888510980100) (lf 16107044931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025301) (lf 9150666019036560490540) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556818524) (lf 6051198665889813790732) (lf 193520556818524) (lf 193520556818524)) (lf 3293455)) (node (node (lf 5704687637) (lf 1144008871808172048) (lf 5704687637) (lf 5704687637)) (node (lf 1144019320927797406) (lf 9371909858729212428340) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66527500509225) (lf 8560118002699601379364) (lf 66527500509225) (lf 66527500509225)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 9150341752166807830558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 112163608428616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999)) (lf 131952334995472)) (node (node (lf 15772016811) (lf 109962437656616) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 9150593984532266614870) (lf 46734814781461) (lf 46734814781461)) (lf 139104664461525) (lf 963869287243235380))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135006073083625524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139264859291660) (lf 9150503887250951602216) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 134704470319301) (lf 9298240000213807661152) (lf 134704470319301) (lf 134704470319301)) (lf 9298276040563618382004)) (node (node (lf 11342520453) (lf 16912769148) (lf 11342520453) (lf 11342520453)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305041) (lf 90169349013516) (lf 15101305041) (lf 15101305041)) (lf 3211543)) (node (node (lf 14295408773) (lf 11677319184) (lf 14295408773) (lf 14295408773)) (node (lf 21475369016) (lf 918834384642506806) (lf 21475369016) (lf 21475369016)) (node (lf 136904835915945) (lf 108862657576996) (lf 136904835915945) (lf 136904835915945)) (lf 3318163)) (node (node (lf 125906229502117) (lf 8855211861385427648542) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 117661166649416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 134155988795496) (lf 69826438324271) (lf 69826438324271)) (lf 138546787147792))) (node (node (node (lf 1089541) (lf 524323) (lf 1089541) (lf 1089541)) (node (lf 1360112928808026126) (lf 9298167911833444024360) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 122060220809366) (lf 6789041405042750504968) (lf 122060220809366) (lf 122060220809366)) (lf 8121032761)) (node (node (lf 5167489035) (lf 1135024764781297750) (lf 5167489035) (lf 5167489035)) (node (lf 855785096552431766) (lf 8855337970971087274030) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1990851) (lf 81373390077966) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 12282224791) (lf 100059853537296) (lf 12282224791) (lf 12282224791)) (node (lf 112713432342661) (lf 136351656640566) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052578913616040) (lf 1359910) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244399)) (node (node (lf 88859811120685952352403462) (lf 1080950779504230430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344237589254090412032012) (lf 131955086458956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856946257) (lf 1134996726899245086))) (node (node (node (lf 13221798021) (lf 13690830883) (lf 13221798021) (lf 13221798021)) (node (lf 16107552940) (lf 1116987273641459756) (lf 16107552940) (lf 16107552940)) (node (lf 8389402717) (lf 9002758780282980319240) (lf 8389402717) (lf 8389402717)) (lf 139104060407996)) (node (node (lf 17043571204103) (lf 783713199668314128) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416639145) (lf 9298167915131978907694) (lf 12416639145) (lf 12416639145)) (node (lf 16443613413) (lf 90169885884436) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 156136825323532) (lf 1008916274136809488) (lf 156136825323532) (lf 156136825323532)) (node (lf 127008023044231) (lf 1008918473160097856) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722466349) (lf 9003056044246666379320) (lf 62129722466349) (lf 62129722466349)) (lf 3506557)) (node (node (lf 31338833158153) (lf 138549069316126) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 138552693194836) (lf 53331750395977) (lf 53331750395977)) (lf 7852679251) (lf 11543273516))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 131952938975276) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338079) (lf 114358336749576) (lf 6510338079) (lf 6510338079)) (lf 3326211)) (node (node (lf 1224988445433233416) (lf 1134999473395925008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 104466222563498) (lf 8265060178308352278580) (lf 104466222563498) (lf 104466222563498)) (node (lf 15638257831) (lf 114359276273686) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 417827) (lf 17046683664) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 1008923970718318656) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 9002947965552190685254) (lf 139104396091565) (lf 139104396091565)) (lf 112163272884240)) (node (node (lf 128104447385737) (lf 7822230227550390878248) (lf 128104447385737) (lf 128104447385737)) (node (lf 131956429430988) (lf 139654889193596) (lf 131956429430988) (lf 131956429430988)) (lf 139104933028083) (lf 1116988373153112110)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 11611185293) (lf 117659019165736) (lf 11611185293) (lf 11611185293)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (lf 8523817047)) (node (node (lf 1138699) (lf 17046683715) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 900815587818078254) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 8707691942095406694412) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 30238650327059) (lf 1116988373152940048) (lf 30238650327059) (lf 30238650327059)) (node (lf 680003) (lf 1116992771199598646) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 9003056033251550101540) (lf 136904835899593) (lf 136904835899593)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 138551887888456) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090799) (lf 1998964) (lf 132507192090799) (lf 132507192090799)) (lf 139651063988240))) (node (node (node (lf 2483134469) (lf 116559171977280) (lf 2483134469) (lf 2483134469)) (node (lf 11745419407) (lf 8264925065921484406828) (lf 11745419407) (lf 11745419407)) (node (lf 778315) (lf 9002686722688942260232) (lf 778315) (lf 778315)) (lf 16712106168)) (node (node (lf 42334217707533) (lf 1135030262339436640) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772813353) (lf 8265060175009817395246) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 8560036925811680657422) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 14429905047) (lf 1135007169977434128) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289221) (lf 9150539923744552026166) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960523) (lf 7674728341350577111096) (lf 7449960523) (lf 7449960523)) (lf 3457393)) (node (node (lf 127005875364007) (lf 109961766567966) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (lf 1657386792527921232) (lf 878300894658461736))) (node (node (node (lf 2617319431) (lf 954875284275494988) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 109962706092076) (lf 3691421747) (lf 3691421747)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (lf 17114710238)) (node (node (lf 9961448974183116652550) (lf 10603446288) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 136901614280873) (lf 12080119860) (lf 136901614280873) (lf 136901614280873)) (node (lf 16443547813) (lf 108861583835156) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 1302559) (lf 13690830864) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 1144026463994478656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630434348) (lf 108864805060676) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408255)) (node (node (lf 10920724715757726105608) (lf 9298167906335885885470) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 53331750395921) (lf 136353804124246) (lf 53331750395921) (lf 53331750395921)) (lf 16443662515) (lf 1008913530458210348))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (node (lf 11363716797751741530148) (lf 8265096202707324796972) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101321431) (lf 9003056017858387312648) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 12013723795) (lf 819749693805658128) (lf 12013723795) (lf 12013723795)) (node (lf 138551150149804) (lf 131953475846196) (lf 138551150149804) (lf 138551150149804)) (node (lf 1071984270166769830) (lf 1228822) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3293515)) (node (node (lf 1466531) (lf 1135043453861691408) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 1135030259721961536) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 1622086) (lf 130307497500845) (lf 130307497500845)) (lf 1597456)) (node (node (lf 1400875) (lf 7527091329569755938856) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 9298167936022699835476) (lf 14430150867) (lf 14430150867)) (lf 139104664576181) (lf 98960543318068)))) (node (node (node (node (lf 1335431) (lf 1008906378532012067) (lf 1335431) (lf 1335431)) (node (lf 15906218125) (lf 138549740404776) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653250196) (lf 6051162634893771505672) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8523767863)) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 3691307031) (lf 1008901980485582894) (lf 3691307031) (lf 3691307031)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 10256632915856606773254) (lf 98960341893136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 9002839861568947552294) (lf 136905372803241) (lf 136905372803241)) (lf 3309923)) (node (node (lf 30239321546759) (lf 819741997895434270) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928820162635) (lf 8265105225299742343240) (lf 59928820162635) (lf 59928820162635)) (lf 140203773485231) (lf 89620801388574))) (node (node (node (lf 9463472261) (lf 131952334995520) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 8264952087519248678956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810635) (lf 90169080578056) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 112711552835723) (lf 1135043456478969976) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136297) (lf 117659421818926) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693637) (lf 107761669537806) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 1237129) (lf 116553870213136) (lf 1237129) (lf 1237129)) (node (lf 8412670170696942895236) (lf 9298167919530025418806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 108863999754296) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 7896125284738862252062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (lf 16175194345) (lf 954855490918711336))) (node (node (node (lf 2617434119) (lf 1080976071694614604) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 7822338316140471222316) (lf 16308936883) (lf 16308936883)) (node (lf 15101305037) (lf 9002893888271801679880) (lf 15101305037) (lf 15101305037)) (lf 140203706269886)) (node (node (lf 86871016292486) (lf 774711497837576208) (lf 86871016292486) (lf 86871016292486)) (node (lf 417835) (lf 1135006070465888308) (lf 417835) (lf 417835)) (node (lf 909415) (lf 1212436) (lf 909415) (lf 909415)) (lf 3408193)) (node (node (lf 10671546511) (lf 1135019264605519888) (lf 10671546511) (lf 10671546511)) (node (lf 57729259987013) (lf 16107044928) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 114362363281476) (lf 132507057873069) (lf 132507057873069)) (lf 116559171977283)) (node (node (lf 128104447402149) (lf 9298275992726942973982) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 136354475212896) (lf 62127843385361) (lf 62127843385361)) (lf 68727329415253) (lf 1144008874291871788))) (node (node (node (lf 40133315338245) (lf 15033172035) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702322573477) (lf 9150593961442522431532) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038111) (lf 134149546344456) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 3556941843) (lf 954857684640038928) (lf 3556941843) (lf 3556941843)) (node (lf 12819226783) (lf 8265096207105371308084) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642313) (lf 8560036937906308562980) (lf 66528037642313) (lf 66528037642313)) (lf 3539285)) (node (node (lf 29140078338053) (lf 756691603112132638) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035269) (lf 1135043453861691456) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855504637150434525356) (lf 127557308317776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 117653516083216)) (node (node (lf 11611234443) (lf 11274813480) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 9372026969911710318676) (lf 14430134419) (lf 14430134419)) (lf 136905641205973) (lf 12080144436)))) (node (node (node (node (lf 1597579) (lf 1116992771199623222) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 9298113868637915480104) (lf 25841409253391) (lf 25841409253391)) (node (lf 12617996332616565440534) (lf 8559919828922833928200) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 13798705061769037660214)) (node (node (lf 909820592747806859) (lf 1135023665269669972) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7010591510958326464662) (lf 1144009971319963694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 10671546515) (lf 954862082686615568) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052579048063144) (lf 108862791794726) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195245)) (node (node (lf 56628003266567) (lf 9297978755151535980574) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928820162629) (lf 9372081006510169096264) (lf 59928820162629) (lf 59928820162629)) (lf 1144046262788374702) (lf 954852741804097566))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (node (lf 16174669993) (lf 8264961094718503436332) (lf 16174669993) (lf 16174669993)) (node (lf 122060556353738) (lf 6789149491433807593480) (lf 122060556353738) (lf 122060556353738)) (lf 139104664527037)) (node (node (lf 112161729912970) (lf 1144052854756982908) (lf 112161729912970) (lf 112161729912970)) (node (lf 11511308765289750364200) (lf 138550143057966) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733)) (lf 3457325)) (node (node (lf 1515669) (lf 139646432968720) (lf 1515669) (lf 1515669)) (node (lf 12027736550504384708614) (lf 9372080996614564446262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478797) (lf 114361557975096) (lf 68726792478797) (lf 68726792478797)) (lf 3391869)) (node (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 117661971955796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177937) (lf 810742501865848876))) (node (node (node (lf 10134560903) (lf 1135019267223158860) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 9371864818334892130348) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353229) (lf 108860778528776) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 9346855575561) (lf 918826688060915728) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 8265042163909842763828) (lf 1548459) (lf 1548459)) (node (lf 843815) (lf 101165136543766) (lf 843815) (lf 843815)) (lf 3547567)) (node (node (lf 1335331) (lf 15033171984) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1008922871206674496) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 127556503011396) (lf 139104396091621) (lf 139104396091621)) (lf 100066497314832)) (node (node (lf 128104447402121) (lf 8264916056523206393896) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353741) (lf 138554572243056) (lf 132506252353741) (lf 132506252353741)) (lf 66528306044981) (lf 95668450885678))) (node (node (node (lf 79791760605864921497911300) (lf 16107724912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936804533563976614036) (lf 9372026947921477763116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585320401457348688) (lf 6789068428839538032652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 10182981059645083369476) (lf 819750793317302288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 21475369016) (lf 8855446060660679245876) (lf 21475369016) (lf 21475369016)) (node (lf 108807751456828358694338600) (lf 9002839860469435924516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)) (node (node (lf 99517413531813) (lf 9371702681051725103134) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747652) (lf 7822338331533634011208) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574827) (lf 129756331606096) (lf 69826572574827) (lf 69826572574827)) (lf 136350381572112)) (node (node (lf 1417261) (lf 8855337967672552390696) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 9298167937122211463254) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493) (lf 1008905283517022260))))) (node (node (node (node (node (lf 1106053) (lf 1144013272338382900) (lf 1106053) (lf 1106053)) (node (lf 1351139264859242508) (lf 9298077839840896450600) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 134705007206597) (lf 9372026976508780085344) (lf 134705007206597) (lf 134705007206597)) (lf 9150688575524852891828)) (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424645268) (lf 819750793988456494) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709958095056) (lf 9002749775282748817420) (lf 123709958095056) (lf 123709958095056)) (lf 3277079)) (node (node (lf 14295670933) (lf 954858784151683088) (lf 14295670933) (lf 14295670933)) (node (lf 565315) (lf 12214337590) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 114360215797796) (lf 136905372803301) (lf 136905372803301)) (lf 3375457)) (node (node (lf 6641602578041397330052) (lf 9150359766565317345310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249731208) (lf 123158724870216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291503) (lf 1900648) (lf 69826438291503) (lf 69826438291503)) (lf 138551552344080))) (node (node (node (lf 872488965) (lf 1335360) (lf 872488965) (lf 872488965)) (node (lf 1360147563759845390) (lf 9371954888128416448552) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 118211594469526) (lf 8559928836122088685576) (lf 118211594469526) (lf 118211594469526)) (lf 136905641238713)) (node (node (lf 1140957189) (lf 1135024766928781398) (lf 1140957189) (lf 1140957189)) (node (lf 855784546461073558) (lf 9298059828740921819182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990819) (lf 82472901722126) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 14429708439) (lf 12214255632) (lf 14429708439) (lf 14429708439)) (node (lf 125908377215173) (lf 138550679928886) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 9003056034351061729318) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 100617059377319) (lf 1116979577060065310) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 136353133035596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992464) (lf 1144021518340046878))) (node (node (node (lf 1105927) (lf 13691543628) (lf 1105927) (lf 1105927)) (node (lf 16107552936) (lf 1135001672419377196) (lf 16107552936) (lf 16107552936)) (node (lf 794717) (lf 91268592222216) (lf 794717) (lf 794717)) (lf 1139544861982818492)) (node (node (lf 25840603766799) (lf 810734797835190288) (lf 25840603766799) (lf 25840603766799)) (node (lf 136901614297257) (lf 9371954891426951331886) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906676933) (lf 6789149498030877360148) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 19059671060) (lf 1080973869248479248) (lf 19059671060) (lf 19059671060)) (node (lf 1035945575462789314) (lf 1080976068271767616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429645) (lf 127555697705016) (lf 68726792429645) (lf 68726792429645)) (lf 3539325)) (node (node (lf 57728185999397) (lf 139648580960286) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418185) (lf 139652204838996) (lf 62127843418185) (lf 62127843418185)) (lf 942131) (lf 954857689941966892))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 136350985551916) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523604055) (lf 127552476479496) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 1225023080250851340) (lf 1144006672784883728) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 16040911047) (lf 114359276273686) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 1351843) (lf 1117009263874179088) (lf 1351843) (lf 1351843)) (node (lf 12101424440460528091144) (lf 1117010363385823296) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057627309) (lf 114362497499206) (lf 132507057627309) (lf 132507057627309)) (lf 286736)) (node (node (lf 15637881001) (lf 8264952085320225423400) (lf 15637881001) (lf 15637881001)) (node (lf 131956429430984) (lf 9371909876321398472788) (lf 131956429430984) (lf 131956429430984)) (lf 136905641320661) (lf 1135002774548742190)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (node (lf 15906218149) (lf 123156577386536) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364884) (lf 9298276037806919712880) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523817015)) (node (node (lf 1006739467) (lf 17047249022) (lf 1006739467) (lf 1006739467)) (node (lf 3825655847) (lf 918829986595995694) (lf 3825655847) (lf 3825655847)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 47830836371475) (lf 1135002771930857488) (lf 47830836371475) (lf 47830836371475)) (node (lf 1614019) (lf 1135007169977516086) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 134151425392676) (lf 136904835899561) (lf 136904835899561)) (lf 3539297)) (node (node (lf 8412526040113556504708) (lf 7379508364282998194206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 139651399532616) (lf 13758980235) (lf 13758980235)) (lf 140203907735783) (lf 774708756708950046))) (node (node (node (lf 2483200005) (lf 116561319460928) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 7527082324569524437036) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154291384394) (lf 6125057697579801018376) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 136905574121656)) (node (node (lf 5167489029) (lf 1144037459110920227) (lf 5167489029) (lf 5167489029)) (node (lf 66524279136309) (lf 8855355985369596788782) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258181) (lf 7674674275065304383502) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 118209782210711) (lf 1144014369366392848) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172896167502018) (lf 8265105215404137693238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 107764488110136) (lf 16040960235) (lf 16040960235)) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 7822320294045380313118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107241) (lf 819747502097350696))) (node (node (node (lf 4764803079) (lf 963882476215304227) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 9150485875051465343020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761933) (lf 9002839845076273135624) (lf 761933) (lf 761933)) (lf 17114710206)) (node (node (lf 9961448981879698046982) (lf 954849988058529808) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16711622837) (lf 954862082686713908) (lf 16711622837) (lf 16711622837)) (node (lf 15369543845) (lf 114359142055956) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 157232243326990) (lf 954875276826345488) (lf 157232243326990) (lf 157232243326990)) (node (lf 1035945575395639430) (lf 14227767360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623227781164) (lf 9002902928456405270596) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3506559)) (node (node (lf 10920940896786378440740) (lf 9371954882630858309662) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 62127843418129) (lf 138552827412566) (lf 62127843418129) (lf 62127843418129)) (lf 134156727763122) (lf 1080958479508570156))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716797751741530132) (lf 9150539918246993887276) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 17114603743) (lf 127552476479496) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 14161207443) (lf 94562295316496) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 136351522422836) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 134150485868566) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 1351717) (lf 1144050653250650128) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1144037459110920256) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 129755660517446) (lf 139104127393965) (lf 139104127393965)) (lf 116559171977232)) (node (node (lf 3154485291) (lf 100066832859176) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (lf 139104933028069) (lf 900827139937992756)))) (node (node (node (node (lf 1597575) (lf 1008906383028650038) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 139649252048936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (lf 8523669591)) (node (node (lf 13624254603) (lf 1080980471888609364) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 1080959575597252654) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 10256777044239291965458) (lf 900818886352863248) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1613893) (lf 8855355989767643299894) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 101166210285606) (lf 132506789159081) (lf 132506789159081)) (lf 3342691)) (node (node (lf 56628540153895) (lf 100066161770526) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 8855401035659521736776) (lf 59928551710789) (lf 59928551710789)) (lf 140203773452463) (lf 10940039198))) (node (node (node (lf 11074084997) (lf 138549404860480) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 9150395803058917769260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (lf 208915598835804)) (node (node (lf 112711552835717) (lf 1135043453861691459) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953542185) (lf 123156980039726) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693605) (lf 108861181181966) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 1515671) (lf 131948912050192) (lf 1515671) (lf 1515671)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071986469458493610) (lf 108863999754296) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3187075)) (node (node (lf 1384489) (lf 8855355976573503766558) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 9372026965513663807564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194321) (lf 963877533915988008))) (node (node (node (lf 4764917767) (lf 1080976073842098252) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 16980386013) (lf 107761266884616) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 95667109314694) (lf 810740295393411088) (lf 95667109314694) (lf 95667109314694)) (node (lf 21072592938) (lf 1144013269854847028) (lf 21072592938) (lf 21072592938)) (node (lf 7449927751) (lf 134150351650836) (lf 7449927751) (lf 7449927751)) (lf 3473729)) (node (node (lf 999903581552427150) (lf 1144026463994478608) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 40136939708425) (lf 16643981376) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 127556503011396) (lf 139104127639757) (lf 139104127639757)) (lf 136350381572163)) (node (node (lf 12416524455) (lf 9372062969021915398174) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 138553498501216) (lf 62128917192721) (lf 62128917192721)) (lf 68727329415221) (lf 1144021519279570988))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973625493) (lf 9298167914032467279916) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587295) (lf 6789041407241773760524) (lf 17114587295) (lf 17114587295)) (lf 3178765)) (node (node (lf 5704425491) (lf 1116987273641295888) (lf 5704425491) (lf 5704425491)) (node (lf 17114325167) (lf 9150539922645040398388) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 9002758795676143108132) (lf 66528037642281) (lf 66528037642281)) (lf 3408215)) (node (node (lf 55528894341157) (lf 7379454321087469649950) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 1144050653250650176) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368015970476) (lf 134154378182736) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 123156241842192)) (node (node (lf 15772000427) (lf 1008898681950699560) (lf 15772000427) (lf 15772000427)) (node (lf 8929188018558074372242) (lf 9372062998708729348180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641205941) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 1135007172595253302) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 9371900844932887904296) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 76974940848136) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 1155085) (lf 1144030864524427348) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 7527172397661583638574) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1990891) (lf 1146892) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 12282159251) (lf 1116991671687872528) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943859833552900) (lf 117659958689846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8855486620552901755048) (lf 8560226090190170095654) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397)) (node (node (lf 88858040197222780681601030) (lf 900806791725056030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788341934) (lf 963859941058854942))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (node (lf 16174653609) (lf 918828887084367916) (lf 16174653609) (lf 16174653609)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (lf 139104597410012)) (node (node (lf 112161729912964) (lf 1144052856904466556) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107974313) (lf 139649654702126) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443580645) (lf 1163278) (lf 16443580645) (lf 16443580645)) (lf 3359023)) (node (node (lf 1515657) (lf 918844280247222288) (lf 1515657) (lf 1515657)) (node (lf 127008023060679) (lf 13422362688) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 127555697705016) (lf 68727060930661) (lf 68727060930661)) (lf 3416479)) (node (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175145169) (lf 819749701120606252))) (node (node (node (lf 11208302727) (lf 1135019269370642508) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 114358336749576) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 44531361898509) (lf 11274616848) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564851) (lf 8855337974269622157364) (lf 1564851) (lf 1564851)) (node (lf 6912794663) (lf 101165136543766) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 303139) (lf 16107044880) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1117009263874179136) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823949) (lf 129755526299716) (lf 132507057823949) (lf 132507057823949)) (lf 100060054863888)) (node (node (lf 12416524453) (lf 6715425583125804515368) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 139654083887216) (lf 132506252353737) (lf 132506252353737)) (lf 66528305913909) (lf 11678277678))) (node (node (node (lf 9740205152082650513412) (lf 16644333688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424759972) (lf 9372062976718496792620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 193520556818512) (lf 8559955859918876213260) (lf 193520556818512) (lf 193520556818512)) (lf 3408145)) (node (node (lf 12147925139) (lf 95661806960656) (lf 12147925139) (lf 12147925139)) (node (lf 21475369016) (lf 9150593965840568942644) (lf 21475369016) (lf 21475369016)) (node (lf 136905372803303) (lf 101166076067876) (lf 136905372803303) (lf 136905372803303)) (lf 3473755)) (node (node (lf 99517145063557) (lf 7379472335485979164702) (lf 99517145063557) (lf 99517145063557)) (node (lf 936859236700815496) (lf 8265060189303468556360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 130855843250256) (lf 69826572574823) (lf 69826572574823)) (lf 136347495456784)) (node (node (lf 59926403964941) (lf 112161460944936) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879364) (lf 9371954913417183887446) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104664330421) (lf 1008913530995081268))))) (node (node (node (node (node (lf 1138821) (lf 100066497396790) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 9371864816135868874792) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 9298276029010826690656) (lf 134704470204565) (lf 134704470204565)) (lf 9298262528114529304756)) (node (node (lf 13490266249) (lf 16913031292) (lf 13490266249) (lf 13490266249)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 7231952416195958210572) (lf 876645) (lf 876645)) (lf 3293463)) (node (node (lf 954862087049461892) (lf 963865983540641808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581699) (lf 954863182198341686) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 127554355527716) (lf 132506789388489) (lf 132506789388489)) (lf 3408225)) (node (node (lf 8412526040113757855906) (lf 9371720695450234617886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 131954818023496) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 1933420) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 139648916504592))) (node (node (node (lf 4630585349) (lf 548928) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 9298275998224501112872) (lf 11745452199) (lf 11745452199)) (node (lf 122060220711062) (lf 81372987424776) (lf 122060220711062) (lf 122060220711062)) (lf 16712106216)) (node (node (lf 3020038157) (lf 1144031966183538774) (lf 3020038157) (lf 3020038157)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 12282159239) (lf 954863182198259728) (lf 12282159239) (lf 12282159239)) (node (lf 117111478853765) (lf 139650191573046) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742795) (lf 127554489745446) (lf 7315742795) (lf 7315742795)) (lf 3309935)) (node (node (lf 127005875314855) (lf 1144001175226941470) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662171728) (lf 774711505823563816))) (node (node (node (lf 1006706695) (lf 13690830915) (lf 1006706695) (lf 1006706695)) (node (lf 16107536552) (lf 1144008871808335916) (lf 16107536552) (lf 16107536552)) (node (lf 8389369941) (lf 7305739390291907379208) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 25840603750411) (lf 819741997224149008) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622839) (lf 100067638165556) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901)) (lf 3178809)) (node (node (lf 19059671052) (lf 1117002666804314128) (lf 19059671052) (lf 19059671052)) (node (lf 963880284776317062) (lf 1117004865827602496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792233005) (lf 130854232637496) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 57727112224777) (lf 8265096195010743402526) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388905489) (lf 123159664394326) (lf 44535388905489) (lf 44535388905489)) (lf 7718199347) (lf 963864889196724268))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 134149546344456) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 1225023080250851336) (lf 783720896249823248) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 16040911015) (lf 127553416003606) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 1368227) (lf 1135023662652096528) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 1080987063388209216) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 127556637229126) (lf 139104127590605) (lf 139104127590605)) (lf 1335312)) (node (node (lf 15637749897) (lf 9150395800859894513704) (lf 15637749897) (lf 15637749897)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (lf 136905641320629) (lf 819754099167117364)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 12684992653) (lf 131952670539816) (lf 12684992653) (lf 12684992653)) (node (lf 1098995421161226388) (lf 9372081032898448162936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8120885303)) (node (node (lf 2885787659) (lf 963886881576763476) (lf 2885787659) (lf 2885787659)) (node (lf 3825655831) (lf 11677466670) (lf 3825655831) (lf 3825655831)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 47830836371463) (lf 1144009971319816208) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 101166210285606) (lf 128108474212521) (lf 128108474212521)) (lf 3162467)) (node (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 8265096218100487585864) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507192058031) (lf 810737553727979550))) (node (node (node (lf 4630683653) (lf 117658683621440) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 98967589650476) (lf 16040452239) (lf 16040452239)) (node (lf 1827037) (lf 6789140484234552836104) (lf 1827037) (lf 1827037)) (lf 16712007864)) (node (node (lf 5167751181) (lf 1117024659922944112) (lf 5167751181) (lf 5167751181)) (node (lf 35737953558569) (lf 9150503890549486485550) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 101164599672846) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 7896026205551422750854) (lf 112155286831120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7822338331541218279556) (lf 8855446061760190873654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 8707746009480191049784) (lf 15906726091) (lf 15906726091)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 9298059819944828796958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (lf 16175194349) (lf 92369916002344))) (node (node (node (lf 1543626759) (lf 1008918477656555596) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 9371846803936382615596) (lf 12282405043) (lf 12282405043)) (node (lf 1024093) (lf 101164197019656) (lf 1024093) (lf 1024093)) (lf 17114579134)) (node (node (lf 96217938911371) (lf 1116979577059786768) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622825) (lf 1008905279020466228) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 157236471259158) (lf 1008918473160097808) (lf 157236471259158) (lf 157236471259158)) (node (lf 1646665) (lf 14362001472) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 114362363281476) (lf 139104396091627) (lf 139104396091627)) (lf 3539327)) (node (node (lf 10920940896786378440712) (lf 9298239963929923944478) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192777) (lf 139652339056726) (lf 62128917192777) (lf 62128917192777)) (lf 2007157) (lf 1116987276527599660))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (node (lf 11363716796102272647188) (lf 8265105209906579554348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321375) (lf 129751499767816) (lf 15101321375) (lf 15101321375)) (lf 3211529)) (node (node (lf 945853788350218387) (lf 900814488306286608) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819292319) (lf 138550545711156) (lf 12819292319) (lf 12819292319)) (node (lf 62129454243881) (lf 6789149506826970382372) (lf 62129454243881) (lf 62129454243881)) (lf 3457357)) (node (node (lf 29140078370853) (lf 1144052852273938448) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 1135039055815114816) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368016167116) (lf 130855172161606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 116561319460880)) (node (node (lf 90068884478223274941366282) (lf 7822239234749645635624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (lf 139104933028053) (lf 918833290969448500)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8265096200508301541416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151127) (lf 6789032397843495747592) (lf 5839151127) (lf 5839151127)) (lf 8523538487)) (node (node (lf 13624270987) (lf 1117009266760155220) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 1116988373153087534) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 114358605185036) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 10256777044238822162438) (lf 918833285130780688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 9150503894947532996662) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835670185) (lf 107763280150566) (lf 136904835670185) (lf 136904835670185)) (lf 3342697)) (node (node (lf 30239724199943) (lf 8855256897381701435422) (lf 30239724199943) (lf 30239724199943)) (node (lf 42336231399437) (lf 9371954905720602493000) (lf 42336231399437) (lf 42336231399437)) (lf 1144046262788374758) (lf 10603749406))) (node (node (node (lf 13221568645) (lf 139648916504640) (lf 13221568645) (lf 13221568645)) (node (lf 11745468585) (lf 9371756731943835041836) (lf 11745468585) (lf 11745468585)) (node (lf 1827019) (lf 9002749773083725561864) (lf 1827019) (lf 1827019)) (lf 208915598770268)) (node (node (lf 94567463469188) (lf 1135043458626453624) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524816023605) (lf 131953073193006) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 114358739402766) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 12416376969) (lf 136347495432208) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 31338833174565) (lf 9371864810638310735902) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117504253868195217548) (lf 9372062994310682837068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057856721) (lf 1134999476013858856))) (node (node (node (lf 4765048839) (lf 1117004865827602499) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 8855355984270085161004) (lf 16308953267) (lf 16308953267)) (node (lf 14832804045) (lf 108860778528776) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 95668115988618) (lf 819747494782369808) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 7449927719) (lf 90170020102166) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 1843359) (lf 14227767312) (lf 1843359) (lf 1843359)) (node (lf 57729796874311) (lf 16912449600) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 134153572876356) (lf 139104127639725) (lf 139104127639725)) (lf 89620801110032)) (node (node (lf 11342766217) (lf 9372080983420424912926) (lf 11342766217) (lf 11342766217)) (node (lf 123709085556937) (lf 139653010145376) (lf 123709085556937) (lf 123709085556937)) (lf 68727597867093) (lf 810743601377476654))) (node (node (node (lf 9740061023700435124228) (lf 16107044899) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702591025317) (lf 9371954890327439704108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843297) (lf 78074720927756) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 3556941829) (lf 1135001672419213328) (lf 3556941829) (lf 3556941829)) (node (lf 17114325151) (lf 8265105214304626065460) (lf 17114325151) (lf 17114325151)) (node (lf 62129453998121) (lf 91270471270436) (lf 62129453998121) (lf 62129453998121)) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 92369580261406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 1144052852273938496) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007367613317292) (lf 1704016) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 123158389325840)) (node (node (lf 11745452171) (lf 7527172394363048755240) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 8855446079352376918102) (lf 1744981) (lf 1744981)) (lf 136905641074869) (lf 954862087988478004)))) (node (node (node (node (lf 1597587) (lf 1135007169977540662) (lf 1597587) (lf 1597587)) (node (lf 61026049810447) (lf 8265105207707556298792) (lf 61026049810447) (lf 61026049810447)) (node (lf 122060220809414) (lf 6051171642093026263048) (lf 122060220809414) (lf 122060220809414)) (lf 8121131113)) (node (node (lf 1140957195) (lf 1080981569252753494) (lf 1140957195) (lf 1140957195)) (node (lf 855785096552530070) (lf 109962840309806) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 14429642899) (lf 1135006070465789968) (lf 14429642899) (lf 14429642899)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309933)) (node (node (lf 88859811084653856798556166) (lf 918821190502973470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 117661435084876) (lf 59928820162573) (lf 59928820162573)) (lf 1974385) (lf 1116979577059827742))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 11678351528) (lf 11543248940) (lf 11678351528) (lf 11678351528)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (lf 139104597409980)) (node (node (lf 1171471) (lf 756691601501437968) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 8265096203806836424750) (lf 12416639157) (lf 12416639157)) (node (lf 15638241477) (lf 129751902421006) (lf 15638241477) (lf 15638241477)) (lf 3506479)) (node (node (lf 101165137297544) (lf 13422362640) (lf 101165137297544) (lf 101165137297544)) (node (lf 118210990497927) (lf 1008916274136809536) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 134152767569976) (lf 68727060930637) (lf 68727060930637)) (lf 3441021)) (node (node (lf 57728185999399) (lf 131951999451166) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898083468) (lf 131955623329876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367919587536) (lf 94568939257900))) (node (node (node (lf 13355786375) (lf 1144026468625399884) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 117659287601196) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135)) (lf 3260675)) (node (node (lf 44531361898505) (lf 954855485616750608) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564843) (lf 112162266251316) (lf 1564843) (lf 1564843)) (node (lf 16040927463) (lf 107762206408726) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 319523) (lf 16643981328) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1135023662652096576) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 134153572876356) (lf 132507057823917) (lf 132507057823917)) (lf 10939269136)) (node (node (lf 11342749833) (lf 810740296198815784) (lf 11342749833) (lf 11342749833)) (node (lf 123159329734856) (lf 138555109113976) (lf 123159329734856) (lf 123159329734856)) (lf 68727329300533) (lf 11677491246))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424759956) (lf 9372080991117006307372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556802128) (lf 82472767504396) (lf 193520556802128) (lf 193520556802128)) (lf 3457297)) (node (node (lf 14295408787) (lf 900815587817930768) (lf 14295408787) (lf 14295408787)) (node (lf 21475369016) (lf 9298167918430513791028) (lf 21475369016) (lf 21475369016)) (node (lf 132506789404873) (lf 107763145932836) (lf 132506789404873) (lf 132506789404873)) (lf 3490139)) (node (node (lf 125906229469349) (lf 94568603549726) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 9298077857433082495048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856897071) (lf 134154378182736) (lf 62129856897071) (lf 62129856897071)) (lf 136352529055760)) (node (node (lf 59926403915789) (lf 7822338313941447966760) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 9372062999808240975958) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298276040563618513108) (lf 1116991674574110772))))))
set_option maxRecDepth 524288 in
private def p23342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b92357c72d0d5d19fe396867e8d8b1ccc36246cb8e7a1b2a35ac73d0d691bb639e86ec8dcf1d24373424d8e4a09321c4c72f07111ace39786b28d831cd436046558e6a1952244c71509111be638984888dd71c44244442d8e0210b2374c6fd08591b9e37c842c8d9b1bfc21646cb8df610b21c4c6e907111b0637383888d6f1bac1c442d58d9a0b5235ac6cb05a90936360824c83df1ad40f746b38d6607ba32fc6b703dd000e32f80028cbb197400146558caa000a330c6610005198e33180029c9713941a24285861e0a1225ac1651c9505de25a81769c2f0c4470b402d838a00b232dc30d0cb50ec618683b09c1b0c3470641d389c6074a0d7c167035d0e3e188838e831b05940c6418b82ca062a0c3c165030d06260b28188835b059c0d6432f861a0cba19ac30d06690d2e187834a87eb0c4c1fa418582ca0612198c30d06610cb6186832c9c13018c7044e9585e238926f3c06b1bcd37ee1868dfa9b87116c6e14e93875a0cc2748c8d711ca18344704e8f87d6107a08dc11b00413a361b58df49d17017c6fa4e89802e02da743c05f1d0b13946fa4daf85da36ba348c69105aa1c2c36646ad8d9e1ab20d0c1bf03413a0e1c683ba9d03009c03e4e7f8296056273ecdbb05f539ee257843b01da0fd273cc213048d39de0af8221033d0c6e182831a8343057c26881a09ceb0b9c1714de980d637a20ffc1ff0ce539460298e509ce7115c2064e7183ce39c2709c4611c2539c62d9851c8e6f39b428e471b8e6e1c6a15dc28d057638f2391c72f0e451b263a486c905a939be17282828e6312ec29685ad0ae5186e24e859886930c3c2708371069118260b386088827186c39886ac881f103c218841286670c341994e6d891a1662735c439086e107a734c039020d068614581a09c7b057c71e4e678a4a1522704c22b1c11395e72b86e29ccb00e405c4e6386d21472398c6cf0e6106c60b381b09cc313841b484bf0a3d38f626d8e3c9cbf14b42cc4e5d8b5a137c2cc4e319b721a5a36ece310db9396e0af84db0526068272cc041027d395e38186aa884f10dc1da4425884a10d42134df180d637c26d1c3eb084519c61868da285471c0c33842a185420b741514e55897a189428f402d82ba00b2729c5ff04a6123a33bc72f0ced0d1618783449ca3057c074828b0342045c354c6a90d0b1c94342428580ca0d22140c28505b20a026eec69b029d18260358ddc8c07049423984228aef0bc4327448f8c12123c30145758aee12342ba4e4f87ae114c1df46bb8e5a1aea726c5d90bba2d7a725c4cd03193926176829a8e2f0f541e68ba083ff1b3c38b417782ba00ac0ff81769c8f03540f98093042d3916186845108a60cd2721c3ed0b99390604980d29c7f05a40f980209c7b0a340d04e3b849e0b8a71cc6211a7938de0b384e7094d38d62cd866c9c6738cc48f85d7123538ce2ec85dd12cd1a863508e318e6e19ba717c0111c0d1cfe1fe873b8e7e1bc639986f08d8f137c28d46658e761994383847886330c1418c46a582ba05da2e4c4df0a3112be2e4843a805b0984257802d02f10aee15d86a50e6a1b1a716c5fd0c8138ae092847302a902f623a82f70ca102ee05d8007017938a670f84789c4f115c18f83b69c4b11c432745f98bf217a42534e238a8e18da710c47b1c3f0c0470ec7090e161b5a70dc4590bde191270cc45b0c85196e020832e8cb3000c32d86589c2f14c41c74e158c9e10d42e64e1388f6384632487470e09383e17a86529c1b12fc19641d38982074c28e440585e21932201c403080a10ea705c47702b138260b384e303b206ba703c01701a5381612b82e29c07115c1dd4e01849e0a726ffc30d02ca010c0104dfd87d610ea1d8c4c507620cd26fdc4cd00860cc236fc7030dbd37e639b86a0809b01340238cb49bef0db4114c4e11be9089e114822705c50d1e18783469beb0c3c1a44df1861e37c26f9c52d0b2d06ce0d984e70ca537c627483489bdf059c0d94ded81fe040c0104deb88ae102a1a6c30f069937a618784e90699379e0b384e90365379622983d7076d1a0639286808e3b1cbc38e4de388a60eda6f0c45505ce190a6efc7370db9377627481b09bb736e438346b98e7a1ae26eccd9d0e0d375e36f87030d45375636287330d191a2e332868b0289374e28b862e9b2712246c987188a471b14399873e8a43148424585229ba3122c24685969b9f19a43a1472b8b4e199e333872a9b9b1d1c39c4dcb854a372617082349b8f05a40b582e29b8b0e3421d4dc385d215b43224dc180b2022400380d29b7f113c6dec5d90c6936ee3698db98e7a1a2a358cda905f9195e32b86b103dd1b0e39e86c29b6f0c44189843a9b6b02d40c082169b6703c42e7840c9b63113c2a086369b5f093c6d6c1f105ca0b8a6d5c44f028936a66ce86d29b4f05ec1224da5889e18d26d1c4c90665167634f859b8e6a1a9206cc59b092a167206bc0d7001e03626d0c74f0db30bf4335c66b0db11c3e32b870f09111af63a486bc9b3f0fac206417d82fa07a26cec73d0e75366e02c80d29b330c046cbc1511b2b1b4434ac7490d291d360a8869b8e9a1c2c34d47478e921d1a6c9c7350e1d364618087470e921b426c7c301014e1b5c0a386698cd21a424a8c95114b202a447a4951814e02bc4a84d8d888a051223fc38b076911f623f842908f9) (q (ReplayFast.packedGroup 6 0x129a25cc05109713cd61788f349e07116c7af431985ca3c0a015c02b063109360b1824c83df05840f7465f82c2197a32bc1610cad1ace0b086b287130c241c446b786121ada360c3090d813b7e1738fa4830f132c0c3405780ae3b7a790c4471e41398e2708e629a7f187c3118d3e831b131c0c64eb180863ac2771c1e31dc50d2e035834a896b010c25a4fbf8d2a11a40a7810908453dee2268f7a9f7b113417f8dbb1ef53eee3a28fb98cd60c0277fc44f1b7236740a28eff1b491c4608487109f6f0b9c08285fd04fd3ed622983db09093ece2248f50851f11a434a828f029d1c9622687249f63118423c4faf88be1c027d6c59101793eae15783028e0711d417b8653058e048c381828881f7023401480fa9f53387423d4fa782460bbc14d4fa58be218fa376c44f028d0e9622680a901ca19ec33e86950dda0e940a84fa38ada3862392c0a9028d0b5617b84750c9d0a2617b8724842b07b417d82d50512088a0c6c03b042a063271bc4c31c6d07760028df4830f07740c34fa1863e0e127cfc5ef0c813e7609984229f030dcc7c04f9b86ce3e027cbc03b1f2d3e660218f309f2f131c10a81889f2b16e425d8ec89e6308347984ed189963b427c9c4c10b7a078428e491791d202bc48b4f91807202da7c7c03301113e3611780d69eff11a40a84ec380d63b0a788c44f0c6d1a062278f1081f71a0407d4375898a00dc1ba8f7e9cbb14b472e4f8b927a02bc47748db91b602bc4694f898bc617327c3c12b027d3e1600684a69f0719bc03b4e378a5a38da7c0c4c51eff0eac1984f7d91de02a45244e2d809201da13bc45905ce38b20c3c277030d3dee05781468abb0414164813e8aa315442ae84a69ef30c4c18784209eef131426184089eeb110c7884f7388e604b42114f718a6210ea7b7c3d906460e127aac3d90ac2116c1f5831f1eaa102423f85f89edb118422286ca9ed70fac2054f69861a0c441da4f678ab6153c2534f658bd617ec2534f63892e122c3024f61870a0df4270834c9ebf15841de4f5d888a3d427adc4451ea2376c23c4f59888a3d447abcddb08f53d5627f833d06f53d4e21c843708453d4605381469e9f0f941dc4f4d86be0d746364d5b9aa631541b18d5a9e9714bc1c74f49893a181a7a3c2f51c493d162b083b49e8706941504f418b22383a79fc46d1c1d3cf62218dbc9e7710c42114f3980c606b279bc5811e653cd6095829e9e6711a43244f31898e062277fc0f11dfd3cbe22586369e5b131c0c34f2b83da080a794c547089618e2711c44b1c45148e2f085229e4f17c43204f25835239222afc6610df1154e2af8553094d3c8e2e78da49e43178431a4f1f88da15da785c2e91e150bf615a82fc8e071c0c1504f1d8b02192278dc5ef1e193c6621b83ba9e2f13141994f158d6218d2789c10905413c4617e8da90c6d3c3e21c83ba9e1b0ba422a86408a47148c31a4f0b88aa3bea784c4c906613c1e1f780ee9e0b1a4c37944f589ea16aa781c17b04f916a633385a89e030fac2104eff8b9e09fa77ec0f105013bee2b186428a47148c1364ef987d61022215c09d02910e9621583a48ddf175c6d243a38dde0e8a77bc0f902913bd66e88ef389be1472377c6ef0d1d3bc626581869ddf0e3c21d4eed88121c2e020870a9dd700fc0c24ee982120a7a773c4c1030d3b9603483469dc71304770c0350311398e25f8e629dbf13740cf4e758c0a17fc1278e748467018c1194edd88da193a76dc0651d093b662d8851c8e07018c381461b892e186a76bc6d106013b3e2668ece9dab133402183349da71b4c17f448d893a12343024ed183ba09dc0c54ecf80860cca766c3a708751cbe020872e8dfb00f437e427584ea062a25bc263096d3b1603482289c6b138476244b989ae009406d8e34896f12dc0bc431989720c62765c38b0a693b26270851c9d8f093c14f46a5869e1a9271ac22100f638d40cf4ec586da0a12761c4e9035d3b0632a867501613afe265818a9d7b093c176829e9d7710bc2114eb9891637d275bc11f01dd375e26081888d4b12e43528dd706353ad6266818a9d6716f428e4eb1899a0622757c20b03110d2602f83489d5b00d40c24eab9bf205e26f7c05f06e202221dfc03706ee02221dcc3b908660efa119c23309ce37ba381c2330e05335e20c8cd69d53178c2534ea788f21b2c3834ea5849e09ea751c0c515653a8612b8e429d3f07e42534e9d856a247274dc4df097616b428d4e998976146a363c5b30d8d3a5e22a863c9d2713941a641a180a6068273dc6e70d1139c6228840a9c73114c1da467785ae0a92065c6770195372e25f83308e9324644af82b712611cf612a80ee8cef19dc32e4735881610e41db4733858e0a82397c4070ce11cb602f83468e4b11d40aa4715871a026a389c2ed1b950c661ce83188e231a540a7470b898a0cc22e4cdd10b911c2621a840c8e07139c0d746818d02000a1a5c4e906951c0622284788dff36dc73d41b382ce06ca37ec30d1d251bee26f8e708db7187c71c417982ba05e218ec3050639068e0af81a2833b057c0ce4339860e0ce20cfc15f033d0cee183833a8d3b1b6c34e46938db61a4a366c70b0d991b3e38587088cbf1b3c32f46638d9e198a339c6cf0ce51ade38186b68cc31c0c33046e38e061b8a343c7030d0d19e638186788ddf1cb437746e58e5a) (ReplayFast.packedGroup 6 0x3eca2fecdb920aa1c9435c82e71fa229542fe80a70b1d415e0788105028a050422480a714d529c635c8db905ce29c482b80a720aa17f4082858ea0b33f845d7505794e23ecc5f3505588b611647e8504b94e63ecc0f6904b17d128ae1738a2b014e3ecc0a08abf01e217f42c7c645050214dc2c7504ba0961b220d9c1b30179412e1248fb6a05f0334172900b18162cd46048fa305623f845d9500d86021b4c6dc902e980f11245de4a2394460afc8254a2394460a9c066900d14460a9c06682e52016301a826c2df042d412e5119017849e405a824c1a51f4d410e53b8bed207b11246c749cb98162b0c53a8f3503da2fec18086d10d2a1af4111d0351396048c7d38289031e02fc1115017972e0562511cb1f1446033411c8bd505ce3f1c2c88c0914ee2ecc1588fbca01b0bfc5ea82e704ee3f1c3698db91fa33fd43928fb314a93f1e2b08e18980f39f47e34a23819a301c5118b3305ce09dc1808b290da611246dc8f51205a3f4451d4c07980e0b9c18082770da62fa46dc8fb3207229cc7e8c5651c31288e06682b114460c0c3698db902b240343928fd0a01b02f417b85890b1a16bc5ea82e71c3218fc6e380bb1eca323405488509fa3302c53b8bb305ce15847d9845b17da17f43224a23856203340ac82e506061b4c11e8db914463f1e60585631c323f42511c2f708ea02f46e385890b1a06cc2d78d15144618fc43a8f649447288c0c88ac289f311240a340cd819a13e480b82bf163e0a9c17f86d31b3a3c8c1668fc717a60a9c17f86170da636743778bd1178e2ef479783eb1ce62e8227cc0cd202e13e415382ff0da636e411c904289f30a9c15f82cd0592403417f86d50d5e283458f8ab503222e145e984f900ea073a81cc7251761403615382ff0da636e4806902ea03718345e9500d859a0a9c17f86d31b3a3f1c15f8f231f8a2f4c3778fcb8c1a2ca27e3cdb91f493ca66f884249dd304a419f84248e831d047944da79dd2053a33cc43108720ef2066c0cd208d04860b5900c819b0b9418086d3203a048411b812102b20c0436982e51dfe283418086d31b3a3c8c81c86d50d5e36e40f882e503f608640b58251089e40f437686370a52027404f8537042e07bc0b6867910ea052c10c80cf203632c406d80cd00a2072a695c3a11a55289631b8dcf0dd928862178f1882430484121812106021b4c6ce8f231b72369a090d00b0242288451283010da636e482483010da21a5432f86d31b72412c79cc24f172f0bbc7e34a2586021b4c6dc8fca944341340904a1f83ea0b8a32fc4691fed04860909046843b1ce43a2828f0db104860ac821d0cbd046e090811a8cbf167c32f421d86021b4c6dc8fa506021b4c6ce821d017e0b94805823d17ae3c8c13f828105ba05b47158b1f06021b5435786d31b72185c50f86ed055e064406d81ca843b167c10e865f8602113c17281fb0da640f46dc8d9d0dda1c946d28637011e12c432f421d86021b4c6dc8fa506021b5435786d31b3a0b94805821d047a3c8c81c827f05020b740b68a25172e2c7c30b8a1f032228825cbce2b024a04fc5c9c059011128865c98a1f055e2882512cb35172e28941578191144301d40e5421d86021b4c6ce82e5202e08f410e8511202908761808a211962054c79c8cdd1a2a415410e903ca0ab1b4c6ce86d10e8e19246a384290b660a4c31a8d450c3e2cc2826c24f05ca41341805053a04236aa815c30101e240ac3694da79f4a369a828c6d30601413e2f3827ea09b3bfc369504b9f922602824cfc91455411e18086d3208b36e4821cfc914c141060888467207f0bec390cd95029d197e294865f0e42152281ec6d30da23bfc12486c8a07729047e18b6681a3113c8198144819f03440675039830204041404fcd818a119c7e68150a06f05b413d5035818a3f8a819cdcf1b4940c635d868ea0472f4c1588b1e944340c48118a20a0630ae41578b30a05f1c945d0502d8e4a2c4a555c725155540ae6dc8daaa053021c1c14f6b863e3daa813c067035d40967e78a72a0470ac44f850219b760c0280fc6951dad3fc618f83b88b2316447f84e6d821204fa119c48b1cd906ce11981b300ce055280ec24f1dfd406e58f82af1419369e6d382809d3f0b8416d8e9e819f033c01050198a2e18c27e6cfcd0d2d405e8058bd68f97094c2e647c98f921f2c25350159e4618b2809cfbb0c6d40462fa862aa01f36a47d54fef9fde400c19a500d84a200822d4c5a90da9402617a88752011402e16a8158a0130b946d68dc704a6129a803c457063e3f5420450058896151c31b87430cd23dea801cfef000a00dc1a683829d3f371c74f82e2a0031ac43774fff831e073a7fec1eb042d3fee09a82889ff3094c1714ff7818a05427fac72517553fce7e082829fe302f40ac4fef870a0dec02f834c9fdb0c7c1da4feb859209127f4c595094d0fb61f684089fcf07d47654fe59b4a03c42e7840e9fc7119c0a84fe185fe1b4c6dc87249c473eec7114fdf85de0b8a7eec1f50a693f6e15383029d5f00ec7574fd982223f5e233814e9fab10e41da4f2f8a7e3cba7e9c105081d3f463928bb29f9f0c043698fcd9b723f227e5ca771f93113c7a84fc782460a7a7e2c31f081d3f0e6d8844f1b9e3d427e0c2e1042d09c613882169f4b03c46d54f5f842e07c4122458f82da08122c5c58b0b1e))) (q (ReplayFast.packedGroup 6 0x5ce0b98158831b15e411a417582460a220b9d025014e073c0668173054e42720b9cae905da069410c909f0586116c1c88287191a34540918fa719ba0b64170825700a63864320819d0ace06341d986a71cea33f46988ddf07ee05d40b9831ca13f0b1484ec1231e85420e0d58712a08f159c2f6863c9d530bc432945db88b6386432085550ace3aa22e8c5d10bb612227d0c5151f4140968128a60a08b0c0436886d30e8e36e478e8429028d40968128ab4a07717bc3185025819a409457450318bde18f2812cb5103da414405390249d13001406a4e6985de3eda01cc0391d1239a2795cf2b20623dea812cdb90d721ad40a0825d84ba0802656c1a50e2528ee2e78d9e839f2f54506903b019a113c0e78acf1b1e28ca0e7c1cf1476420c15b9024839f28ec6568a41039e3b4a656cfc91b721b4c1819082947703345749047195a411451d82a9148141167e48db9213532b682286d3195a41ec3764cad85f632b2823c2c50a26411c84dc6d306022d42823cd9d202940ee823903a84b70b4c12d82008cc703cc07b8662a13313040c5509784ae17947214d478b0203646a34ff187b23fc284acdeb0872389a849c5cf0c55424625e8606a11f0bec6d48dbea11b14a47fd508b85f61b4c6dc8d9d211336ac67e908584ce3692277c44901f205120e7cdb91b3a42120cac6eb0cba13bc0ca8071039d148e22780f90a45420e520908316d1421e3928dcf1e5d42167e48dbf14e5420e2ec8c40a103122c300507f8c562f4a83dcdb90da641ea662c26719893ad60218eb4a0fb36e46ce8dab04ca3692807d00f1b4941ee17d8b50a0bb417417d4dd59baa2b2415a8b089bab0aac1578ace84db375413650798be6129a83bc09d1877113c61d86eca0eb006400580b897fb10dc1db4bf9807600e413d4b2d97f22cb459a4bf997f230243078bfc97f3183430b8bf8995b029c5204c499912312406d8cac9fd3164c7f45049859241221bfce4100ca01641bf5073996e325c06d8c5ca0e30f8c38b8c98980f301c7a8506f8036003405b428f851e1a22836c469029d1c5e38b8bd0a0d7115c1de8439082131160df8c449dfb173c77e5069898212f4140506787d637ae18f8deaa0cb3684324474d9e6611a43a6506380b23902830c3eb08ae0c7c2045049849e4122148c4690522053a7efc2e71e4d37f622b8dfc9b4f0fcc21d45fd85de17f2428c84f10a200822afc4690d2a369a2a3c24f1fbd066605585470409065e0cc81970abd417e2888630a0bb36a46d2503388ae0ed27dbc473025a0552620d0331f9130ee3498fb6985b30ec61681c51881416e2c6864c98470384611447588ea36da82bc4df0ca541560938f24a097126424f8596a087183458f501b89c6146a1d2c3cd0749405e13d8f239f4a1a4c3a28f22872b0e541fe47cb89fa18ba2f3c3f10bce1f2a7fdc6b30cb9377605e822f1ff52cc62348ddd1e651cae29b872a965b2cc43058b2c9f97093c14d49c7813a271a512c44f14493ede3a28638972f17fc13e4a6f821229ba538c5d71b15088e1118c8c94df03c409f4a2b9a2a31140e18cf6938f19a437640cd819a2d424c0c05d03611a6e2c0865f0d363cca3e4c4651e391cc61798dac8bfb04b414f45fb82120a922c7c44b073e18da2a6cde7035a019c212420381e2405a0f5c4571b3d06ce23a82f703650336066854d040607ac15382ff0da636e415f82cd138d07ae2a680cd0bfa153410180cd20860c043698db913020b9c82b858f049e0bb413f85f10bd617ec70c855505c607ac3988a730f92182c0d58a6f025639222c7c54d019a0c04369901b0be2163c53049c784ee3f2a4c0c98108b617f24c0c30113021b4436986951b721ae41278fb71456197c5cb89c693030c043698a7106021b4c35c8db90da21d1c34a8a2b20ae197c78e842908ca363c51d8a6f13021834092904b0be20a043168ee3027d17f618085fd0da53f2e7e58f5114c1410e2a680cd06021b4c82185fd9b72415c2fe5043a07203324e3c9811f66271a81cc2e71f8d1536066854d0be2370c806502d8ac63b7a2a6c54d040640e415f82a706061b4c6dc902ca07303341738fa29f9711245f484491f951a2e34586d2a02f02740a0454da02e406a2a5ce310cbd121e2a684870a9540b6816860d2071406e101901b163d40de0c881caa01317dc7e0c10505011cc605386d10da61b246dc86b90492415c81b820084630b947e0827a8447036c62742038446080c0668231059a17c43988a7720a2163e05382e71b721ae482a90570b1d08c61118203019a08c4398c2e70be20b3476f8641085e116c70790090e6218c2804c5f105ce19042178e0f0b26165476f85692011408e14f812302b1288e28883828407088c06685f105ce402c562823114ee07b405383011b1e1b4c21e86b90c8a14dc10142318be2370c82d40cd819a2f52111c0cd1446408c12782bf04460bb45ea82e71f6e36bc1188a77180a2fb40538fb30d1e0b8c35d81eb040614dc2a18e19176508c615f824f05ce056417681231f4e0b8c11882888447408c15f824f04463edc82e900b2085417611182e71f46402c82dcbb3205f408439249cb88ce3662111d023057e093c0668c0b15860bc479a8bfb13960c0417286d105c61a5435e81eb0445408e81180cd205e2f5413b900b14ee2fb47e8c2fb1b76) (q (ReplayFast.packedGroup 6 0x427e7d887070e1a367433586218c6a188417f509d8a82404a84dc561193d423e6e686d68c9b0bd43265085856e410a83fc4e1068940662aa8eca8d7f0b3c80c463f85d218fa08cc4610231085635f82149c2311847088478a0f704ac2125009859a402283cce7d028d094607e825091f712fc7fe48c391f6230a7c2c00f000a02da68ec1c703723472770cee118a23e146325071887210cc206464585ce191282cc2dd05ae09f2822c4611c41410e23e8e1d9c3a0c0a818c3ef025d4036189841e9ffb00f41994fb788c211ea770cee11aaa0d546b34f8586a6315a770c35b06c2352a128c3f304a13ade0958fca9a5737ec196865b09920a02688c4bd098209f2687c4bf06652d96306861716c9341e5a580a9127533e66ec863499e7336c1498d0e905f3f644174907849e0bc414d44c7898e3b82128c2511d6d23ee47d8fd9120d2a36546872511f933c61f8842298bb34ac69c49999ac235cc1ad8c5c92e71314196497192e626644bc82b112e1312e02f8035011130d601a8b92985f117c23c4c2d986a312c61781bb038e30b2625cc35039206fc6164c2f985e07046774c35986a312c0db81c31859312e68881b9189530d667c8cf3037a30d20a9c153027d30ce6838c330376071c61f4c33986607046784d079a0e31940dc8d209def094407e80ee80c70494210406180c2018c7e54ed188c611ea744c497091617fa5cbc16502d62e5a02cc06100b204fa718c5cf1c0f3eec31a4b97894a124c5cb499985720abc4cc497392e6269415989929bab135c7284dcd8d9e11f265fc011000a041a658c5e520f1327e22c9030981702bc2a18f2a980711642fc8640980317741364bf79e3a37347974be7824e06a41504baf9baa27c44f282a913e92d9e64f80db197d088e1118cb0965f0184703812e957f001c74440d3800e0014069407180e205621d2c0c5074901c616a80708e2f3b442658f848d671324303463f8ad217b431f46a99de23cb431e429582de27d20cac4491ded062e22c8408822b04d46d14071819a2ba40ac8c0b1c62033480681f105e6062c5b182e905c60654038811505a23c0c83d8fb6822b0f8c7fe40718432052c08a828702460f8c38b8ce51a7604ec09e8295199a318c68f80e900e2136c08986a9034506565b381148317062c8068219022a38c40fd80cd157e375458f907b16a2092c08a83010da21b4c36a8bd510de21cc6ce86af089e36ac37686370c6a1b2407980f7013e14f429c85d50d66065255fcabf058e2cba55fcabf16a12d9e15a8b50965f2d4418086d317aa367422786351b7a173c83f418b822a302c0668b6718062ebc18082b5089e411c3698be71b72367422b8dab0dda18dc31a8dbd158603c404e85370b9e30046cf906b17ee0cac1948b2f03160b1c67e4baf96ce40bc5d7500d981609127fec7171a753e7e09e862e98bf06ec62f4e319816091a6d4c24b04d9302e0da811498130fc420f4b6d83da1ad25b4c2ed034a0a725b1c2e91f452bfe17485e30c812bee0d28af785863e9a579d07d0d2d2b0e8428daa8823115c1de841107752b060b68ffc84db09b42774aab9c6240d208ac15905aa0452208c31f07c905ce22b843b0752104208aca0d022a08dc0b947c99f3e19220f5c017001202e208cc465178d04560ac81eb1419000608c8001022907ae0b981eb05d23e8c8068b5083d71f240f543b39b7e36a473a41eb819a07ac5808c0916da0ecc8478c0a83d72aac06683010da636e46ce872515822bfc5718afd1b4a36ac30586ef0b9e03c457b81eb15e52b065558abf86021b4c6ce8bd31b7e2f52555c0cd159e2da45b5904716b6182c5b18a8987d6180a3e4c173019a1f2457d8a83158a2a2454982a905fe1b4c6dc8d9d0c2e2aac2778ac1157e115c51d8ac3166717bc6e14a3b9b5636940788a3a95f71f240b980cd15f62cd45808b6d05520bec3698db90e4a2ecc8218c0b059e0bec3698db91b5636746d285cf04ce18c40f08cfc95f72d443e4817316660ba47d18f03047a033457d9059208a0c0405486d3175641be6dc84eea0b32cbc154905896672d443e480cd059e0c043698d9d166641bc57f4b3386021b4c6ce82cf16660aa46a04b33966641be8498da4a08f13bc6e78f208f931f245eb504385d215b470d8bed204b0c047facdbb09dd1f2655a8173047a1f2417480cd1f463c0c5a88ff515f72bec57180a920893fd618086d31b723ede2778ff49f3f1d2c3a786d9a0fa1b626a3d07d0da51f2616280cd0f92302c5808b6d06021b4c6dc8d9d20fa36ac6d280f104ce048c7cf47c9858a033409187c915862a0c54983010da636e46ce907d1f6d1f260668ae902e608f41628d4705de40945b587c91dad409683e909a9a8f048c0b9823d058a351c6018b6706021b4c6dc8d9d1f6f36ac6d280f104ce3e7e67e81df027d3c0e22c8f9e84db03e41364bfb806602e23e4c6bd0e8e300c3e485811f6e04b405f82a1031e08923e4cc030f922fea0b9c17314c139d615b82fe9c33158431e4c0588e6368a5fbcc050c2e2fda0c6c6950e8e3dfc79980bf031905ce0b98a0c9bbf07f43644c07a0423dea0e7c30d062241bc781417382b205cc0e782d517a6410c5eb41cf839e0b3c5a883010da636e40ce8c0699bb116c823417382e602ec0539025047641c21d9cb6d056e30220cec5ef0c55) (ReplayFast.packedGroup 6 0x541e082270ec50c3e7a68d5a802b127c24c85970ec6003400a815907c6116c23a406380c622f2186c46108c61e9200ac00d10ea412c00a8777061e0c3424847ab888a384a248c37d09321244187830d21ba0dea204c2a920810b161628f428317111486240158ec6062c222884b002a223c41683fb88be38a200ac763088a0054425830d0812210422f84791ab21c1c6dc84ef1b1a0fec3f64409909621543d588310f6a111442587f50dae1b3c20447ab9052117c42a8763088a0c3423c8d590e0e1c346dc866b0fea13bc6c687ab07f70fec2f88d8a8feb215423b8fab02b21c0c40747b987c635da3c2c8290602111436b86cf0f09073e5b181ce8f630ba4321478585aa1e1423c479985ee38923c2c4630f311d8e03188868b3b1a547fb4313861e0c4c871457385d23bea113c45b044d0ffe2778f0507fd146e20c8ce887430b2c188c17b050109b62da80bc803f0f2c23d401b8bee3f4a006c8290eee003443d851111021ddc00683dd003611b47da88a910f6145400a801f0f72217415c8e7d0e4a1e12113c311061a3d1200dc777001a0f7443d851100361154242846b111a2204305886c8037003443d87770a220c3c03188bd116e182c452846b201900363b18311112611541868227076e006c00683a10ada02da113c015107e0c3c186837d044e04e42ce4227912621ec22a849f092229c42b982e90c82173c187830d06fa126409e8133010e146c79382450f62324c15082270492219441487f5056a09b2649c89308aa12142358cdb192621b266dc829055e203a649c30f192334cc20c8cda94e30c3c186837d1126115432182e9010e091a454c455112b11b42424893802a007c443487b861a0c3c3bb876306f52166235841e8eef005441f442188d610822cec30d062639c226cc455005b11ac2424015802a21640f3802d1b0a0d4c3bb41d7883231fa016c30f10b2005401681d71a3100b61878859005a04f4699402d861e1364680801510b2079c6b381330272338466581a10b3a00b226cc01503be216200ac00d002a0d3c044885880ab136402a418b8bde0c34189818a90b30c3418790be909711c442c43a188a63da2031c06307420c3c188830d062642f4241848108750e861d08063061e0c3485e47fd8e020c023b7cdcf1b55128e15f8eb687f305840b186b487430f0443a847d0e1a19ac180882880c7018c43a801f803e0e842418d768743003400d883f094602e43b78c9d10921ddc22783a1072e3c4439c87430cd236ac1fc86e708ba36da3b7c00d003620fc25180b90ffa007c425876f10f602a41ee8c9890f71dbc843889490b30c3c80647fd80c642cc43a4063803e113c03188590ffa1ddc18687071b72367486f8dab0dda369478880f1013a173c29b906b10c921663bb88590e0e36e46ce86ed07423c4242cc01f089e018e23d845d08c6117c187831300c51ff600f847d0eee0c3438390df0ff90e8e05483a290ab0c3c1868517010e0e02428cdb90e0e11f23fecfe51095018e3cc806310d91dfe6e687428eef0c346ac4763890640ca251c3d71ef1007e00f883e881343a423c401f87820c3c186837b10f6144400f84a30c66124485985ff07823de4186877708121dfc3b185d721c2357a204d0b30eee003400d83c11ef202e42518633092217fc2048a7110b1102618684088eef003400d83c11ef202e4186876f1096102605490e11925007e1e0830d061e0dec43d851110aa18cc248801f002a0034251801b1152439c449840910a243843bb87fd017202a406685d90c023242873d0470ff94376043851a9ef3114c86e487b8782215443d90dd08a61ff48238409112521ee424876b210e21ea3fec777019a1ff242ac3c1061a0c3c1bd8f7921ce1c1c6dc8d9d1fca43943768da51e22027429b83b91096175c42c85110ec60f5442a4f7987820c34187837d08ba3de4874c45f10d9439e22784789ef304cc7bc50e59b7236742c786ec9fcb36e46ce8fe51b55438e2398062a1c30e741cd8a249b9f373c78850df9b7236746d583fb1b4942ce186831308a242cc791840aa1670c3418990b2a1bb0c441868f69076e14dc83bc09d144940ce2408db688130c44186831308ae102481983b70b9e14dc83b50db86f243662de852080ef036c03b46fb86ee12fc37d50d786d61cb286acb83171a185c58750d38b46399a868c13301dd433e1b78c4aa19b28543058a0a84eb00fc13a4ed989be3b62331c5250b421522244c6630911432e3498142a1930b2425a407b804a038403d4e8186c23a0227dcecf07ae3b520e8c05d006a074404444d181f2250219dc4d109f5015602a84190675427e221909ea18f160470950c588c63882793c2e708aa3c9a380c6d70d9e1c026d6c2b105f5287e1728dad143e1662861c1db1a4542fe85f8d6aa18331a46b583591aed28ae51581bd036e30e285ed0bd1ad53356130826319a942fe63483551ab142f66ac83511aed1ebe1c583ba8f5b1eb43d782a90f5142ee1058eb09d670de40f38eb289ab135438750b983f6091a85bd02b050142d68108d8c9feb3fd417d50b388a21022858c3e51aed42be21c8433081142b62358f00a157114420490a9886a12127c7cf851f1d429e6828d7f04c634ea852c05d035d070e6a08d09038631a2851c453084e1212850c4511b3d3fce172817b1fe5)))) (q (q (ReplayFast.packedGroup 6 0x55c3d082ff207e1a0482e868b20f21b44084810f09621a543a38e3f02a23ccc3ff808d0c2a184429284888f7f22cc0b3816b054e0a8414e810905ae0bbc3df87a10ffe2bcc0a74ebd9c6e059c0b58ebd054e0adc14e82d70f7e182c3fc47bf82d605943df4ebd9c6e3af430588a29d7b38dc0b2844f0c16417434585cf0bb203c475e87f89c6f22ec45c8efb1172059c0b58165054e0adc14e8e3710093bee769844f02ca36e46ce8dab1b4a36f407885cf100a3af615f82809d6f05ac0b28eb71176208445c8ebd1b5a417436985cf0bb236e44028dab01e20a0c17287d31f921e1a75bceb70c1621a275ec821056222e275bc8a10c2e20623bdc7810ef61bbc3b64eb388da3ed274fc46d1e813a6e1548f149d1b118c81f4e818276428271fc16702d6059415f8fcb1c6f0b5c3df4dd99bb230ba2a0c5410f7938a622186349c330bbc0b3816b025a0a926e3c45b1c3135266d58d0181e24282601c0a702812e5e2218e0690c30bdc6e3482f87b23fb23dfc27b020a2e5a3b8c16b02ca09f680b827c8eb703446a48d0d01e233522a0c81d0a82205a3abc7571166200c2ee889a8eaf1d5c3fb85d70ffd1d5e2ec85e1112d193e250849b0c9e20bc32545a59e5e2112291c5a51a020a9c3df87590f021d5c09a82c70ebe1d6c12585230eda0bfc36886951fb21dc4405c46b1b451efe0ab87951a0204ec1638135104a38a415382fb0da21a543698db90936004c3f8880b0f7e13bc3768fd910c202744348c0308d637d47804e298b4a220a6e7c2a9060534062d28d0111051d5e0ab87569a031fc44128cd782ca0c043698db91b3a41f4844489d813a4084376482f85ea16623cec3d7090916962d287668033002c00c80b716c641d22d2c01902ae1fc42d2879d001620bc5b180b7033a002c00e810710c21f0407c80a718f520be0ab85a5105e20923cec767059e20943ce882f85f61efe3698db90e4a21123cec01900162d8c05b82470f2311547da83db0ac23c62328ccd71a01169615387f108aa059c2d2865105ae3c0c320879b0b9e1e4c15487911bda1e7434cc3e907fd19461538793055238dc3c845a58fe222743df846d1e3e389432885790b4a3a3441745a591520f0478f82a70d2e1a646dc86671c52327c81d85370b6e13b42d247bf913a1fc43df82e91b8d20ae084906c8f7f20ac71f8e811d1a1efc40380a7051e373a746c2a91015373e153800b1c5205040788dce9d0320dc15488209cf30aac15a88069c7f0a9c71bc16702d60a72415c2a702ce002c0b5875f0f0e0aa4234875b05360424098814f1b9e20aa44ec8250fe20b5c781882b20422272417c82f100d22767148f1f05da13bc44e876d0cbe1f82415c6970d2a36e43688301105538a641582a909de2042415c4ef105537b609582a08b4b169459082a91065367e2f78d9e9b9f115464f85ef081e18c42068f81215137362388da29b6f059c15047d78f1e03143eb4db387b60ee26d4c0a70f9d36562a78d950ca210bc21b864305b614d26cac2d705be190c219853499d30aa46d44cdb927e0f3e1e883cf12b932c61ea8a62928703344a140b9801e001405c4c93849e3c92601c451063e379421c840a97fb0414850427f849e0afc13f4aff888e1b2a570d01f1fed29c60fc901894630f4423e49df821205324eec4451f6126061e088a8917b118c7fb468b8d160bfa45bcdb91b3a28ea3bac45508d6121464f85ef21423be478080411f35165e6dc8d9d1b5636cc31a457185ce19021ffc44901f20ffa015c35f005515be0388774895b1bec26f81e709763acc256452d810a020401044ad8a5a137c2cb8e5d05ea3a6c25d84ad067615bc2f18dc710e915be320842f0c9d12b62b785710426193c2178bfc8677084412341ff895a012c0e08e8103fe0cea453ce7d1ea122961748aff0c7e190c2ab84a6912701941a340778a5a13942534047895e100c3034025808e009403b488f8a22189a446c43f08f103ee6d580fb0dd9221e6a0828d1a4504862358e8e801b00340904881801a300a43dc00d1961046e006811a8bb700342ed4875801a3fa2067c00d019d21b60068e9e90cb003471b4553801a154a2c5c00d0b15217e0068dec90bb00347b34855801a3d522a8c00d0aa1212e0068f649093003471f45f9801a17e2253c00d094d0086006802089ab0c1c26a48419bea12541c7483f8b7239e2418c4710c9520b602f8e8c83bf077c8674227888611841134829806e0cba0d6c29f03591b7651880af15c101ee27181db130100ae01586dd00f5203e22790788feb27744ef82b113cd1fb622287d5a042051a3dac3011b2a197a3c2c3d51c41081617082db04f505be0b78204802b117c3fe400d802a00343c28874862703c46c6430d857e3af2031c2b906050056414800d10ea005418687fc802b055c00a831300c621d422288291c3e3ec2031c875088a229c43a80630f17376c7d740638f1621d40a38f5d00c51e9617781230eef0afc763476b87aa410a0e7c461088638a2031c063039e2d8c3ea4763888a38747d8466587aa11f200ac0150179127e236864a8933118478e449187aa431a00fc461003d089e3328636839f217c054878a802b00540068874802b00540e785790f5500563b58015079621220e7c7851119005600a81cf0f0a089c2bc87ab00c511d66c88648844f) (q (ReplayFast.packedGroup 6 0x59c0b5824515ee056214ec15b053a0b0c122429d82ae059c0b5875105e20a723a8c15b0032004c133415b904a056c00c80132015056e44488250032220c00c801306021b5c36786d31b3a36e436880190f6e1d9c2cf81fb089e40bc6d58da51e2203c42e784b10aee007400585d504be1b2429485490e32056c7e2883b10e20f447db415b82b6213c3a8879309a61c3a3ddc45107ba12123dbc8250ece1edc22284888f6f006400988708f67092c35a47ad8d2a3c4c836401980321d9a3d4ceb1007e103a3d3c72517710a66304841e852f0a6414b82e28f4703a402786548197013c04680ca8f43166c0d04275899a09d23cdc257053d080e21b84351c4e080c6f54709890a04ec384454f88b217bc64f855b0a9e190431382d909fa390c2534795897a12ec31e479388c21f223c7c2b70d6104de212813707011e3620282c70b12163443d862a8cc7115c41744ad8b5e12b2255c4ab0cc50a9615287ac805b1144016477b88b2367a3b8c4511df11db60f390da8eb70b7c43647598ab23f9a3abc36f1d0d1c5e0b287168ea70b1c31746b19c3a11e2327c0a91449180617a82e28bff368479b418b88c6062c18080dd1b2d148e2229044894b03e485a449388c23d5a244cd8f0f810a9673c87e9055e1f9a00cc01910490a3e1fa8eee803300645b1902f1089006600c87c1014e3272133c7db0ebe20cc3c9869b106d086e1e583d510a50856221901283fb11340a24197803a1fa20c9c2e504f506460b3816b02460a92085c2c71bd9007600580130ff6200c222810b054e381c1809013216a173c36986d701e236e46ce86cf0dda00740c8410b85f61b4c36b86cf02161fbc22b88b703233ebc3fc410b9fc21d6200ec445147610bc22b801d0fde1e3c1cf8ed0803b126c092813f081e20b4780400b8026042c3ab800b0ff6200c3ff87f7088a38a43a187450d9e19ac617888d1b5a1fe423187e71c321e3a005c10b003a002c083875709261294303828f03220adc291419181f23342085c493094a181c0b382150216226c40184ef1b721b4c3838faf11460bfc15382a91bda2072085c7f1003a002c0838165208e06440858811058e064c3ad8cd504ca330a085d0470f3611140b3816505520bec1258e8d0d0241e436886d3021636e46ce8d8d158603dc0fe8cf6832305948238753088a059c0ad876d032e204415482fb04961a0483c8d8f03261b4436980a5013e0b3c3648db91b3a1ecc2948d8d158603cc0c88cf6832f059c0b582c71f4d064e823821b0f66064c17d90470ea6059c0ad816b0da21b4c6dc8d9d1b1a1bb47148f1101ee03cc2ef85d504be07f47d3876d10223d7404f87c50d9214a411b81970fc1086e15a8193043639f46c6421b856a411c3a9816702b605ac0b280f701e6099c67d825f06061b443698db91b3a1bb478881fd1f4e1db44088f5d013e1b24294819083fb1a543a9815b0f36118c74681510d92014c10d808d03fa4232133c2b504ce1ac4714419382ce05946778cc51a2506460c881931ff5085600988ab0ff6411c44841698b9e340208acf3b0909004e009821502d211ac08a4169802608540b48489054e124c25285ff0c02226c22782ff0da636e46ce814501e215dc3e28d8f0ef518062498169094a17fc009821509120a9c22482ff0da636e40a280f10aee18043e88d8f0f0118062498169094a17fc00982150912112415382ff0da636e40a280f10aee367483c90011b521dea244c2a7092612943008e810eae1224291d05d1135122682e8ff510050a3e45987ff208e225a10ac169042a004c441844f0926129430083011c0e1b4c3ab8db91a9108560b287d3110505a60ab81670026148c1668ded02ca40240b48215051e0b9442d889b0fa240f43c0421588d6193a0b4c1670026148c1668ded02ca40242358fb520ea05a40b282150fa6207415787be842b05943e987a3113620743e887810f6e3ecc11d8db90cd21f9436980c5042905a60b3816902d6059411e82e504f6085c09c85b9185a1f4c3db428f82d6059413d877101e222ec3d1889b103a1124345828f0289004e009888309121e340ab8e9f203e1e543ee8767206a21a23c6c7a10f1a113c84e87c08f1b1e843c6844f0f9a229c3bc47a18f1a21f4227816902ca417483c86810bb2027429b821705ca1fc23c6c2a70f1a2284457859d0f9e36c43ff907d05521a5c40c81571b6e1e840848fd68f1b0a9c15882b9056e1e9c3c681fb04851e363d381670f521f1c3dd87bd0602241c0ab86d102121e3434a8fd68f5336c43fc875902ae1f5c4e5878e8f4f227c3d382370f5236c617287708f4f059c3e387bb0f7a1e9c483904902121e34579c4670e431c84180489f889e16746c787788b3b113c84e457782d605947374013891211b444181570a4600740098577025e0b342ce902b027d16762278165027238c414044898912167444182a70a46216e0b287d38eaa173c85b4755889e381a2cec59d091115063698d9d1e22150430b87c71b62227a2cec1650a460b343aa81570a46228c45d87a308ca40fc084859d022220722cec1652012226c22482cd02ce05ac7e58e4905ae1f9413d80f1028a1a242ce87808eab113c3aa478791761f4c3c38e7d1f911efe3e88fbd10b51d5682e8efd0d15122675b8e371d7a228423287bf08ca22cc227875502b6) (ReplayFast.packedGroup 6 0x3e223d6c5f1059a18aa3cec24b055a30023c4c5891b291e0e0928dcc8efb119483246e986021ba436847739c4a20c417a84e50b31130e26186048e771cec200414d829a21ca3b4c2b70ed51d76185830908c63a9a39fc58d10611bd617b8e2a8dd31eb40d282468dcb110c6ec8dbc87fb0c2c1848ea6829b053441343a387160c3a183d0570a3105361fe814d107905a66ce8db91b5605a46d243059f0a0d1a0a6c7c50ed20e8c183888516c61f0c0a6888b08da029c2298305090a35641d68c9c829b05343058d8f060221ac22486d108d61f02183c14d0dea113c43183070e7d197e2a080210656102a20dc5e30aa10d9601e8670829b05343be887f07fa0e8c22983db1d663ed421b845d08de0d942b0909b19ba197c3c8436586160c241b287890f061dcc22786e70c2e1ce43ae8da5058e424a1b2c797110a35dc227841a860f0c1418583070612119c20d86e90dce1b2c37286890d2e0d9437680db02a10e8e1d188468efb053423583a31f6a211a32fcffd076905360ab887f0ed20e8c18088470da21e5c18583090d2a05344068f1f058e222c3be865f20da1b9c3d687df0212113c0d282ed053e221412382d91f45053634a879706160c247ec886b08d60534445877d0dce3efc224879c829b1a547ec886b0d7a20c4712857905ea1f7c0628225052605323eec345068e122c002833087470ff41d147db8fae0d121d1c83d07461da2385c451090a10d42f78c9f21561c2c20647d9865e0cb40028eb887470f1c1d147d78b1a127a3e8c5d9056e112c78a47cf865a25cc264863c8f9b0bd476e47c9825a30121ffc5dd07fd17f612785fc8f8f093c15f8f3481a30c7c06885cf200e42bc29b90771c4d0ff61fe87c582ae1e5a37bc2b120010ff61fe86f711520f041eb88470ed20e8e18283090e4a11341d146f78dee222a3e0cfbf0f3b0fac43146f78dee1f1437b88470f3a1da41fe846906160c245b187c3089239ec7d9479d87fa1e745b18455090a11ac21b843510c60c7c6f58e2702723e147b0479d908e1bde3b4902f104d1a76229879c87fb0ff4442441b86160c24216869d0d26054406e814687fb106c1fe882708a221ac3b490211b561c940788f6b108d0ff637b841b10fe218c435846b0ed20ff443c87c1210e1f161eb884687fb11ac227830506163ed442387250d1a1bc41fe85cf111d1f06843884708a612123bec46911151dde1458d188def1bd4431841b0dee10a4413873f9c0e173c2ec886b17fa1fca39ac38d0a811bde413830b0612113c7dc842c8deb0c1418586218bae111c39f86ee88371884233841b0f821cd220dc46706160c1c34b86f51fb2106c084880d0f822214163830b061210b436686930e86405428b86f71f4a04fa37bc085060a0c1c1bb8def1a951886233830b060e0c2431088b50dee206c3bb86970dea106c08487c5085a1a4c3be8ff70e4a36ac37687e310ae03c404e830d07ae425440084ef11311f1622788b48eef22d422787348def119c18583070222106c37b869d1fb11886307877708ce0c2c184881f1012113c36586cd0da61d0c31047778c16119c185830706121f0444286cb0d9a1b4c37a8743083604246de862110721fac17887768f83113c44247bf956e03144df47bd819e05523dbcd4518da06f4693401f803e1eae6ed87248e6b0c2418586ca81a3115c0688da501e21d0c4e387348f1b41647e54441875625ca00fc441003d1e1e4a18ada8f03348c1498cea8ef33ad42fb8ece8ecf07dc04d475f83e208d23a8c2dd1b9118ee09a8424802714fc009454f87aa3d62005c00b0a9d17e6005878c8a5b002c2964077801601da2edc00b1149169600588808b17002c43d411b8016046a2bbc00b0bb515be0058874819f002c06745538016154a2a8c00b0b151506005885e894f002c42e44a18016215224dc00b0aa11266005884a8913002c2fc430f8016129a010c00b00410bae0298e5a854b0b6431d85cc853b0414133c663087237aa10dc46b0699065e173860483230ad47de416b815e3caa0b3cd5b061e35e41b08c6282cb28ac68a8cfd0372313a0adcd451a2a06ec67e40199a4634240dc8c688027112c809400b8ece209400c8013001608e42278488803b11ac7da400b8016006600c8882801720940ad8477002600640b5816502b2059c1238afb001621846ee87d305d5002e0ac801d054e0b2409a87870606002c6028540803b059466b87d30039059e00c815b08ee05640098165046e059c0c88db1032e0a94845419188ee0594153813b06061b4c6dc8d9d0dda3694788809d0b9e14dc2bb819700162b0c838841107c61694682821b0ef1059e179819082b715bc00c84a080270a740b3815b0032099c40388210fb2205c18080130da220543a3849884cf00640ad829d04ce15bc24d87510ebe1e043f288bb116216041ea87aa8ebf110c10a8e070602173c36887471112118430690450c92168c31588ae8ea30a740ad8267003215bc24d8245054e079418186d10da61d1c6ce87511eea38a42e7875f059e15bc22182c9117236f4402475f8886118430690450c92168c31388ae8937056c14e8837093620cc3af87db088612423a8c7e51176126445842678032056c14e801302ae099a14ec019053a128600988248937006441a429d82b2056c250849b0b3202f20b3c29d02b6))) (q (ReplayFast.packedGroup 6 0x15ca184c84706121fec1e88ad91702411c3f48b8a89572d842778ad486130c2425585690c0512ae184848f095620946c544ab9c3e11f2184c3090ff60f4456c8b81208e2d8c5c5430988ee35dc1ef8b63088a211c23b8d7707be1e6409284ab10720c2470985790eb2180c212862f0c4e08f41f88df1107a017c1a18717186627ca255c239024a15941c883090ea612aa184c50509fa16c43018759061112ae0fd823d0b6a153423e8d8719d636146c48d230e1a12ac33587190f420c0a2b4c2e908620fc432085690c85211e4228477216121161e783d5170d20f66fa8229092e122c30386269077214427748179c66205a359c563193d18b60928603103218b41f886b3076920e65b08ad5208e2dda41bc83712d11c062308700902f205c4b248379242411c4b7483589de0aa473e48339cca04fa402c80501660082417c95d0792252a416c463119518060f88600904f04d4317433b904e0cec46a4827856a0abc4884289884a02f476d8288904b20945688b730bc22d72412ce4d15a6175c566482187aa0f2c5a2481f92ba1604481481d9cea257a085d07b1be2042a40dc96712a6252418b83c31a9d17f616085fc903310c475d481792d6178448e456b8a6a0c3a138c2e104e115662b58559061d201640280208973327465e8d2318d234246c481b90971205684c8eb50701200640087b690230f541e58ba284f3189c13c862e901b1404285830e8f7b0bcc3de48079ee21d62402c8490e291fee1e883cb16f117361f885cc8fdb2d54395c60d16090c36095830c8c0b04a439545698ad218123d5c3cb16811cd61e58ba48e57047c010433b8552235a0eac0e10e6a25640ea8f0b0fda15841ed8fc705ce1cac3d590a3063e2d3c52f8ae717960cec5dd47ab81c21cd40ea87ed0ac20f6c8518791007a3c2c7c28fb508ba1eac5a7834712b22e0c4dd8ae121822acc11d80888e5711542b0863d07b63c2c66e909b0bc61e44851803d066614442df85510b2708fc214c2cf0c5d07560ea8bc886770adc7e841d5969e1fb407089590f56164c5b1824303aa2f2c52f8bcf0602363c4dd86d108521a543fd8151029e15e405f81090c1a2c74656824683ab03844ac8a5f207a2eec78182db05ae327c5e7830113761b440c6833b03b207543174593969e1fb439a80e108da2d8c12188051c1e16544c085790b260c043e1872b0da920164ac8b4f0fda03845b183010da636e452f8fb317751fb63f68b9e8fff0ba478147ed969e40bc4ac47ab82ae1cd63d58bc68cc73fc433182671f0a1cd23d5c7ab169e25643e98a5e8f571fb407087ab0fd30ba47e347ab92b21fa45cf87ab08f91fb64068bc684bb1ae40f6825d16d9172e2e5844503e2051c6c6809d01e2085c11b84cb04e63ad430287ed1e9d1fc607487e68fdb19e46f547eb8ade19323f3c1170d0b1a1400147d3888a363a381c5690aae0c3a14ec4b10e3903860708bcc82db0cac20740e181c205b43e68b4f053a256422781572026381c180853709621b443698db90dda36ac3fd809d013e0294292870317923ed41ed8a208e070c0436887fb0d2a2f3c4dd857d1efe41b443380c301d20b162e08804853b25642278157205e404c7038301175a26cc42684b10da21b4c2348d910d2a36e43248151029e1bb46d585c109a6149406180c1014a201a0b6c0e112b2055c06b87ff197903865e38b4f01c22564406823902d909fe83e8302842b048c162870281c32f1c5a78959101a038418086d10d2a26ec45e8ab281c32564070816d8886363c52f40e192b207ec81780e105aa1fb418086d31b721bb404e90b501e2085429b8b970b9e110c0b6845720e21fac1e083ba82db0c040b686d70d9e27745f2416da08e1c042308af881c30c0481786d70d9e085429b8b9703f6110c16a87ed01c21f9c1e8816d053a2e0a0b6c6d70d9e27743f840e183f640bc10a83010da642d407882d5172e173c172827f1b721bb411e809f0daa1abc36884b10b3e110c1668eff0fa609240b686c90a52152438c86570fd62c7450580e1055e40da3f6c4430fda204238ec71d1ccd20364068b4e902341145d6480d92b20c0436b86cf0cca2f22404c6b70df1201e07488058cc21be2401c7ab08f520060e48c448fff3a8c4dd454b8a961c92314c5130c511c8e2c387230dd51fee3a38bcf1e6626ea3fcc4ed1ffd1fde07780208fe7152438ec71d0dd51f967f982448f471f94199414d829a1e8a065c14d019503ee0a680fa8ba305342e8465d829a1972001c14d000519560a686548dd7053437546f9829a1be2387c14d0e1d19860a686608cb3053432c47f197fe175c5f247ef888e178431c47ed829a0f2c2218aa9175a213418084611c0e085436884b10e8e19242c2858321a617046c947eba08a2f3a36cc7070db21c323f4c3cb173d1f9e23d8461179d062e0c587ec84d71b24560826a8fcb00241fa427d85ca05ec127827c8fc7364478e47a9a0de1c1a063c04f018e1e5e6dc8d9d029a113c6d581471e5e03a40148ec087fb1a5414886c8830b061477887a886170b5c2af430987e20c3a0a6c30911160c2c3cc879707fa05323cbc14d08be21aa185c30b0f2d1f8603b841e8fbf116432187c585ae38923aec4c906590ff622283fc86170534222875c86130534222830b0612118475347c388b2122431e47c184ae) (q (ReplayFast.packedGroup 6 0x2141f282891aed035623b8159031603542e580011262000423b8493045d035623b818b01aa09cc2c7815881ab000422283df01aa23f449a893b125e0f2486340d58316179c10b85f11fbe0354218842f083e189c19e83430451085e00083df042e2ea45b8908716ed0f7e0c5847704e50b7e23981250f790a261e88b3c845f2d6410bc7ab088a11844018b40839f0f545a941838ff626820a5c4311fa903563818ede800311dc0ac800105e6062c0f882e5024a094423987bd030208bc05a8ff9042e156411c8289024a109419e83de800308bc0c185650b3e15a423b818b07220564092814b051207ec20a842501aa37c46c38d2319d60a4c00086830e36121c0e7896281ab049440c8f530aca0f6477483bb01aa09441728e2b100a0b7c6da45cb8c060fc4092842510321594166862b0c5e17d428884fd04520c3c0028759066616c423f4183851208bc2b4847702b204940c5825105ca180c21283f101b21d641ef833d1dd2156418781830642391c3d086788b1f180c1f88125084a0b34315862f0bea138418780d90eb1035605980d487bf11dc66d90b084e709cc0ac422f88ee056409284731b460f7c11c822e84db09b40ac422f87be08bc23b8159024a0a24222818b047a15a440c84250ae63b0c2c782a112c2221c494909f1259163e15382bf0d621e04230892c8ad311dc80543df88ee0f8c144882f1aed08be11784770926163c1e0856907bd163e0c5822f205a0b34144858f20be173c5cb89608b1f062c11782cd205a0a242228d2b10360b34718862a8ad311dc0c5823d205a0b340ac85fd0bce04941448445084a18ac7a9833d0b9e17d42a9830f03ea14d42bc8e13125a25bc80788e4845f11dc0c582cd02b204941288473051210542b482f30f7a38ac1f1882f03020404682822f045634ec6728ccd1afa347c0db8dd48ad311dc1f1847709260a2441780d91afa128640f896289271e640ac448d87d6107c0348da288fb11dc54481588787189c2888568851311dc0ac828906021e641e185650dae1b3c23e86d31b7211140a3809d07860f040928f5310320eea1e1c3010da636e4392870117510bde1ea904485130b5470f84450cca3ec45ee42738dea02f417b82e5024a0a242128ee909ca035450f8e5f012609c43f282731c8d0c4e37a822f01790c262eb8e068317062c498847702b22a240c5826b923240944ab418b8612062c13583131342118c22283c31b721c1c23d87ab07aa163c5a984a116ad0f0e3928145168203c48334313951209ae135818b06262d344d0843f09de118c3448db90d2a1c1c45e847b151e0f5411c8b52862709ac0c58b4d208e2d5c3cc8b59003e2d8c5a0426b9596062e184818b04d60c4c1e1848d0766124c1e58d8d01e2419c408854d174d12361ea873517b212842c78bde87870f2c1e183b3091a124e6dc86d31ce912362778b9d16c62f0a1e1d02517810c4e184818b04d60f541e5844515be2bb4575856506021b4c1898db915ca051c04e8ff086271b4c6ce86ef0fd22bba135c47702b2062c1e1826b15121114189848d10762f12246c4611f5239d2189c44517822f8424984ee84d72a2418983c303163a54246826b10762c6a135c2b705d211143ce824b1b5a3f8483c86d10da62e7404e86c30ada370c2e7826a891b2f0441a8b2286270f0c222818b061212343e485cb056e18045928dad1fc21b4c5d38db90626419a300cdbf0bb2163c3a18e9b162219a439245cb97be2c8c2c782a91fc22e92246c48d1d2a172c5e1879d1649172e82385d91d362c6a246cbc1208e2f7a1e1c4450786411457843c383162bb4239830907862bbc24687c9158e0ac47f08b6315bd12361748aed08ee11f4383870d1b7219ac3928dad15be2b1c2b68dc31f8e3aa47b1848d0b32172c30043c3888a0ed4572858f0f922b7c56380a9056241e21dac77f0ddd062e18483c307960ed40c5898f13622d8c4e190470b1e26e21dac783076a2a245b183cb094a2e721dac78307960f541e08a89076a411c2778ba717b636e428885650da6373c17f8b25054e04b47a9862c876b2e745df8bc30f3215945e287930af21d6409284251032180c7a9833d07e20ed4190830e8f070f2c56f879916c62bc40e78aee878711dc1e181588b1f4184791906687870f0c184858f151211143c18461003e11ec3838db909de2d8c5ce47838f322f142778db90da6373c593812d084a206419e85da8b1f111482284450b1e0fac7b9878317c62c9c74d82a90b9e3f848308ba88b1f1e645f1904717890f0e222818b131e0f0c383847b08c21e6457843c3a11e11146dc8d9d0e4a2b7c5b18aef0c6a173c7ed862a86130c24498858f06121e3c48c881d12321b4c6ce895f127e3cf41e1896116c6252a2c7c3090f1e2464222858f1b9e042c492458f8da636e40a384ef12ae20e46ce896112ae22dc2c7845712951e3e23b8e7f0612111441e8847109620b43c788ce9097211c184883d08e604946d1847d0e0e1c346dc866b09de39d44b248478612246241ec309123220f441c883b12ad20f622288cb12c2411c4ab83eb1ee624946e786d70d9e1e0c23d846112c520e61f5845905d217bc3bd8e1b1b863bb22b4c3eb08e237342b48830861311dc18481588ff7031454747a1816a201238bc4230ad3107c0948e8486132a24184454d88b2) (ReplayFast.packedGroup 6 0x1f4c6588e20905f111422b83d50a9e11ec3838db90b2e148c52285ef105e0512291c3d50a450f263f28f5914d10f0e21f845f12ba24c422290b50792388407885ef078520be0788e728207115c003800502060cac2ca813f087200cc04283e5076d1f0e4928b210a9e28e238ec4450e3a30ba252c45f094a20bc3e184451eb211ec386866b1b9e28fa417c4a5088a117c38e847b0f87185c3f2471d8e1a19ac30b8dcf1275129630b885a887f0b54252843f1699129621f882f12ae10fe21f8b5908c212943e184ee894b1ee4565443f894a10fc3dc871d0f72246242dc7b915e1215e27789211f6628da42ac2c31e85214e3ad853490a300f4510484f96ee185c586430b861618023dcc2590f71213636886d31b7203d634a815102c203d21e1c3b51f8a0f0a425c99b13ae185c4e4484981763272423c617160d21164048f6c907b09440f7483b8c1206c42718382907311ec2e78cf881fb093c82a82d301f91f2e3e5830e906b10646b5482f8fa62972416cd6b10431064675481f8c2e2c8a40ec085027d17c62f8892e8dd711e438286950e0e38447bf906d07f214942698611082e1bac75380910711206e304842490230d646b348019852106462b47fb88623c3a3f9cce3083235820d6c1ad1bae05921e7c477069e0f3c85847ed91ae185c47247e78832337a38ac1f70e291f965ee83d512c51f8607a814e8fab3b2c187449b89fa126a3e1cddb11191cfe06289608b131efc4ae43c991e242744b042738e721d0c34a8669029e29bc6d540c78b3a031a092c3c9024903ee166873f0c5620c42c4827281eb013c07d81448143051c0508145005203d23dcc5cb1c15118e2e5846313151ede15f812b054213a4212446388c61ff45474677892e42020cdc19b0449172e2e5867715951e9605480a714591c0648c83d115b1172e16a86770e0224c45ac87b700020d0c3d285ca8e0319dc5ac86770f720754380861716091ee649880010f6f11847ad8a3e8f570f6406847a189621fca3cecd410c4636123c9c1f30e291e3e1ea8ab6802b00540ea478b951207523c4c61703a91e0e3d689188f031e2c7ae47418e0e3eba38ecd8f145d0fee22183fa8e030b3479c46f9859a17dc31546778cee1a2e00a83428cef19dc16a83010e02258a33bc2d50cda11146c78a688cdb11843fe465f8a4a1c722e2c44f1dae1a046ef90788b2b115c32f458d8382329a063c3010da21b4c34a8151018e053a2bbc2c7027d15be6a3830087470ee470183290745097612e8c371a16070467a44f18d761d021fec2d90ced00260048005025d097612e81bb038e310a12ecd25037231aa12ac61b0466181a10fc3890cb9073622d85610c7a178c7e382d719ba1e2482d830e81ff095407f8f068197163406541cb8bde103a0b8c2c7033905066dc825d028103d607a87e6829b0bd466e814d0aee0b640b8856f14e20c3a0b8c5e31c2905362ca864c81971e243e184891d42129a056c44d0fa9028e17f86d307f2032a03cc4690602408436886d30daa1ac40fe86950e8e1abc05180ad20da054479980e9009e05342c28583043e088433080030cda1ad41fe85c50df209340b882b5039a072c2788078819711a422682ff20f240fc34586d1015a03a434a80cb02a11bd637a86968eff109440c80770c8511f61788e011d8e11f432947358cb23e0a07ec0fd02020082395c2cf1ba5163e3ef872b0b1e125c3f088308b1f0fac2c7472b85d21f7c2ab85a487ff0ac4820416387d20ffa0b0c16102c61b2238dc18100411bd61f48afe8d73114420645eb8bd6129a0b7c16f056a1ae476946f385724002367c4ef0d870ad473e46b1889a051a348c4690fc51a0e1c284e106f919e6432849e8ccb41b41798f7e81f703a407d462d8212202a092c125120116362c684048c030b0480e45fd8c1e24922fad0cb0de5139e15e8fca85a707dc273426985a609a22f8cf7b11d9172e5b2860b1615163e22c8f770fbd151e1f386e68a670fc47c444e785da38ea251cda700410f261e483cb1211121e3488f5087bf0f7c1c7447d89ce409a239cf7b11e1109e05480af11f10f7e29982e2836706cc4b143c3908a336a1dac811105d09c6172827082db040c0b6434380020752023c4c9008d0186030883086273dec51f40618e7e162403042f381d2032a16fc58116a509ce2f385f5061d07fe1b081fe84db34fc6c140d581aa2ae2128c0c301821982117c42f084d026e0f9809a842f37c415041cf818a2aea0d9c9c5018a2af20d6c7b71002313c0e08d1483173b1420f41539d92109209bc33d026e18ba096c4af212104961ea83cb1559035606289c080c3162c1e1400188fa0184000893080c311dc0ac8153024a159406a8001031608e416a806116aa1cac5ac406185ca093c09682ef1cd20afc2518061035a05ec723415380021eac117812508ee09b46bb4125800224c423b8159042e2d8c00081cf024a03540c5831302a60bcc715822b09461fb2092c001126200040e7818b04a2085c5b184770002056406a82e5024a054c3f682bf0a8e0bbc7348061157e2122092c4770002056409280d5042e2d8c675818b1d2a06cc6918feb1a820a2c5838b0b076a2c3210bc477000220843dc415396c22dd41da8b7681ab035411c800112620354000818b08ee05641798251059a0b7c715810102a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc6e78b3a803f027c23087fd0a9e000411c809f024a0054089801f0f7a3ebc38380cf058e1c9c5a484451b72051407880ff08ee2dbc6a083d504ca09840ac8d771b16342409183e50aee040c0438ebe819f027c23087fd013e049400a8113003e11143de8faf0e0e36e40a280f1028e0274386866b1b3a00042a781f101fe118417684770492089c3728da50a6e16542e785df20d61bac1958781019e20140918155035210dc51082350b6a1042124c01516ad044e3de8faf0e0e118408982c70e4e1ff449c41138226182c36c896a822724e43728936813f049400a80010a9e044c11c82c7013e11143de8faf0e0e36e40a280f101fe153c000856908ee35040ac907d02461e9c1e7857702062e6c0408486822700543de8faf0e1a19ac383856902262dd413f8c0e822715a43de86e517c5027e3de8faf0ad224ec36c896e802b092400a80010a9e1ef404f84451f5e007c3838db90c2e08e45b18b1505ee1f4a04fc7bd08c2111423c870d0cd6185c1808922802b092409280010a9e11143de8faf0e0e36e40a38239028a03cc014870504d2007c04f854f16c600040f882e905da0a1c22c84770c82190c2f487030356063400a8123076a0f8c6728d1f00a6057c0894015802a267a134c4610ffa24c2124c0010a9e1ef47d787071b7208e422f856916c61c041698725176a1dac15a8237140d04963de81250cda09a45a641258f7a0a24000854f04d208e40928237056a0922144c7bd088a15a422f84790e0e36e425542498ad209a450e41258ad22fcc3b58968802b0f2c82240018f7a1a2c00a82491c16117c00085cb024a182c144834307f6111422186d908f628c41e080d1153d110e0008aba87f700043918ab88687153c00085690e361acc1fd890c85130004401801f154d04960008a8e802b382c345812508be00042e5854f16c60054401878f088a1f0c55d40158d16000400a88fc824b000409289028493382c00085cb04d22ac200ac1251c1600041248b630b962a6454a86e507aa2a5c30b80150b89049622284610002049423d87071b722a343c287e48003200c3458e0b0b9600042a783431046111400f82690922182c5a08b4d16a62d5422b909b16ae110c1e0828890070004498473382461cca380c5690e0224ea345c54f0d1615a45ac47018ad2341c5a584450e02051a2c2cd9d1b721bb46d28f1107f21612391c6b30a9d1c6e487860b1215161604f84b11011160e26987228887110c230847b1c261c1c2c285830c2236e46ce8597028e36941f3809f0bbe2112169c56912c503f617282bf05a603f41278ea520aa1c6a08dc0cf0e82046a243c0cf1009073e0e78486802b0b1c5424001800200522cac00103aa117c22289370b2a2d1a3f2c72515591f4e3928b02800300042a747c38db211ea3dec3430a9d1cfe27182a0849702a451e41ed849607b2243c73f121907b60f684868f533f6459143cb87aa0f2c4da477f9a42345c1b08c3e8a67389416e853305ae20c43bf88190bda1902152c43505491e4e08e873c85bf0b7c5ac4407880e15da3c5c2df151d1cd604687348f03269413f89d28e2f1c5c418476988e20fac6e6811f02520f0a09bc501026d03f615f80fc8cf3125c33c470ba1361c2a384c4510e11118e2318a828e8302cc3c94309888e0c22393d07d1a811c7634a8f7f107a1b22380c3cb1ead1b065e18bc11b7a2b9235bc3490849161e48c904712c109a63d48fae840309a4100452b8a56161c35b87268be32bb47908bc081ff047407f45958796200a2a7c2491c15151e2a38596887f13bc4dc431386262d02206c457081a103c1f7832b0f79092616a8248884f19ac1e8c30112610f0e22b843b071a1652124c43f0f1609241e183d111e20f2c52843d1878609241e883cb0fa62d021e8c4450492252c7bd8db90e0e30ba1e4cdcf12590f0e1e882490786117c21383c90a9e007c3058a588a9f182c47a43c9888a117c21f87b90be20f24822854e87931114476847b0e0e1c3400583c88be328b400f88e8884f111447c880314b50f4622f8f59088a092423d87071b7217c47bd904512a909261e1843f0492109c36083c107a21c04533909b0ac2198c527860b14991c060688a4a8d83111422f847b0e1a19ac21386c10e02182c8228a428e030c0452346c1888a117c124847b0e0e36746dc8705084e10fc22b83910786167c84d8147013e1c0478886350b2e12c41f386e70a4e152436087188e0329fc8228a448b8b110c22f88390c550a260688288884f1e04124c24911e10f26335827f11ed09261e18963084e0f2438084a502460bbc1e482c70e3a24c414f82490b8a41f43a0471d887e426c4b047018e3a2492342c61712550f2621f87b90e02198c2b083c8884f258c22290451261044e342811287930f0448f80d10e010f0e1e183b508be0f242228f5908f61c1c6dc84270a9e1c942918a568a9f007c51e44278e4a2ea21e4c3c3076a117c222847b0e0e36e42f88147208a109c4aa43c387860f243b4854f16a61f4c3058a788a9f117c2a78523147d1da61e4845f0fca216c7ac8a7d14f61da452343c987921296305895e87931f9449d896d210a216a1e1c45f094a1f0c21f812301fe11dc163810307860f24417885d16a611143e98cb120892176222854f0922148c514482f8f7a10d44178b53088a) (q (ReplayFast.packedGroup 6 0x9fc23b8001019a01d408987030d8617fa089c7251b721b4c7d5824880eb1cec2918fe10a9d002e06680750aee002c2914075847e164406680750e76096c089800b0e0a19d423d816f0d9e14dc3728c9f0c1a1c6a089c5cb1fc2173203ac657001619a2000c3d504fe098423b81590ac2033439d824902260c5c5b18fc719ba07346e382d70b9e178c17d86d31b72080411f855114e20c3c27e85bf07820f64000857f0a5633a42b4400185f61b5433f87b9000201d407380bf1c561e2218bc45b08f23eb42b9831688f3033408982490e761bac3dc84790d9e1ff4306862c8227426c16a8a89022511de13f83d508ee056223cc6c90db511de11d82e3047a0c5e16a87630492033418186d3062e18a423c814108ed0c5e08d860d06550b8e16785130c5d0a560668364850f3f841e4426f87b2021c7d0409981320b8a12dc0a90e1a1732100c8570d150506053814083930ecc1954199819a1f920c2c9990f8a1f7c62b40ab850e02ac51341498bb217745f840ab8c660a1c50c85e113cd002e00580ab02921952055c00b0156052622688a6815707ec00580ab052a11340a480f90db206140fd839101760a540558c82829308040a4400b81560e440fd82a70ec6033405d8813180e0a5422690b9039213c40a48c790d1e1a3435d86c504b6066413786850b9e002c36c905f0cb619b418b8c8089e31d8c055826501f2321436c85ef0d0a13c40cc41c98a9e3ac47758ef11d5a3b9c20781c901f21b62409c0cd1ef636e436983010ca91c3605380af0e1920460fd80a71f15202626b8e768497029c12545a198de1684638480397f2060411847fd8c523fd434547ef97f620ca3f2c6550db2411c34247e1806e3962375c54f0afe3fd4295400180021b3c37547b98e0e1b3c36d45ff8e4a1c12179c7b905e5028e2ff80a285e711a417946c78d8e127a2c6c58d184a32ac0dc8ca88b1b163461081bb183d16360e3858c8fbf0d5c63247d39a0a347462f8c3c8f8b0d8c40846c78d8e103477947739ee21dca3e1cd130376111a3dec2d720991ee62348bf68f4f34bc69c839d19151e2e73080691ec10b7e3c582df15351e0615f8f86802b0054187477b841a30ca38bc717086222523bac78120d9104622782ff0da63674208473f8eea04c43bd4719868a139424f4547889e1b442a386d28bb70b1c2ed873f0ea515c622a85708bbf119c3f043e789a6113c70383012026177c36985250e1e36e42cb87190dda0f9c2a483990d950b0616083008f1f0b2c3174787807a372a3c2cb590c162d3a179c53f05e50c2e1eb844285830b0412786d106161b4a3c0c10910a91dbe038827e839331f463d81c918210806347868d0d761b14100476b9a36106466c46c98d16183436447638e720cac12482b706c91ce6066827e85e73cbc3b78a250e7200a434a8161029e0bcc0a8425384a60b34827474386ee00dc199429d8a4a0a72297c3eb08aa11ac3ef843b0a5e1f142d2849f09ca3a3a000c0010f0d1cee0008bae8e4f00044094723800222b238dc00117611c36000894e8e0f0004564470580022c4a381c00116111c060008b348dd700045c746e580022eaa36dc00116511b660008b5a8d9300045f446b380022faa345c00117d91a160008b6a8ceb00045a1466d80022cfa334c0011465195e0008ae28cab0004567462d80022bf2314c001160117c60008a748b9b000452a45cb800229022e2c00114d516560008a728aff00044f245778002276a2b4c00113e1153e00089f48a57000450b452380022802255c00110dd12460008a92890f00044e6447b80022eca23cc001158911de0008a7688e700045be446188d205a434b862d029d117e0e281bf19e9111e6928d0b036e350a222c48f0b99110e22a84848823424c31a440d8a2e14443e6824487f711cc4a541e3814e02a44ec419b88aa176a081c0011419032626081e30a3902c62278102811f113c17f907920ba1a0436886d30baa177c29c853f0d7a05846dc8dab01e603dc12f86c9011e02c433a86550cae1c3c064857f03350f8e0008a6087ab00045e843cfa08e0f2e0008bbc879300045d043b580022ad2048c465089e3b5c80286950e8e41b47bf8f330c2a105c37380910a550e5e1a284e10c5d0d960008ae88687113c17f884d207d0cae0008bd2820703e41f48f210e721d0c37386690206065217bc5611b8e08bc1b28a2085a70c043698d9d0be22f7a136c6db04d90a560008a41052a2b3a144c00117090a1e1438a1b0bb2278a143c5d70bba27a213fc00112b509a67ee830e84c300045ea424980022d42038c00100e1089e223909c835300044de4155859e18a2092c5110c5d033600080cc8237000458f407d869e01f2089c0011659040e22385e1072e0e6439d87ee81ff119c57040cf8b022f6a04fcbdd12c60f4c5c6401f97ae00063dc801f08c21ff40008aca803f15a40008af0802b12247504001824a005400f87bd1f5e027c30b84450e0e36e40a280f11b3a153c0008477019e41f46d287630b9e248c20787d306560564739843507de040a067c7bd013e185c2a780010d0a2c342918239166d027e22287bd1f5e1c1c6dc814501e21c343358d9d08be153c0008477013e36942e780cf0e4a03fc739816d086a0fbc0ac81038236103207fc5690e02373c58c40cf8ad20f2449d409f8ad2) (ReplayFast.packedGroup 6 0x3ef429b82b70c860b9c48a40c5821e0524144815102ae03120a4c14902a20a240878f1f161e2a8c4a28ba30e4a36e43698dcf15ba3c9c0a641498512043c0a881ef02922a8a0f7ceb30511069618086d102c2113c1d986d31b721a542ef89ca82a3043c3e68288821f2e34031c93f021e018c2278d8f1495043e0a88b8a80c705445c58301127e043c3698db90e4a018c0ff8ba308d22b8411c8a9c80c70a240318b0f0c2e0754235810f1f6a2e1a031c93f0512018c0d282e5049e07bc5c483010da636e46ce8eff0c161bb46d58f111b4a0a9c0ea809d01e214dc2e780f502d20a0c0ff8ecf1b6507be0f781a5834a2b62031c1a5021e2bac1268b8900c627ec100c2bd04f9018e0a8810f0512018c379860b04021b4a126c1a5021e2bac0f7c2e50c0241420d2c93f034a0ecc5c481ef161e0b1c2b7841083df411c0a8810f05120aa430b8dcf1fc20754369846b02d208047da8b7a834b05440f781a5135d07be0a8810f173224fc2348ae104722a920a8c10f170e0a2478581511496301c5bc4151851205445c481ef07b6136430581d483df043c5c34151821e04445c3410f834a24fc08783010da21b4c34a874702c236e415289ab08d21a6c0f78151029e3ccc060857b051e2e047d984490d9e292c0a3814515b20294074824d05221c72147c28f021e06d42cf828904ae2e245998246854b26ac18086d31b3a36e436881610e8e1a542348151029e3ccc5c580c3018215f42bd86ed1b563c446d280a501d214f4162428f927e06368178b78821f27e40c6810f0512055c4d541f982ae2322087c1f903de167c11b810e83f307bc234864705120c0436886d30d2a1d1c6dc8151029e3ccc05f8109127e15e465690d510162e045b18fb3149507be23487e3153d06360c681ef054a07bc2ce8013051e29243da81f8854b004c49e428fa04207fa0f7c949205e2dfa0c6c28903de06340d288c9205e26a20d2c1570511063623481a5161e06343f188ff205e2a720c6c237031906963068b88831b11a417681a5051e0bfc3688695031a053c17085fa851f167c15386e884bf362c30f8d84825b18ac096862e84af1a54836860b0212202c0ea424d9b5e2c3a100cb95172205a45cc41ff8e4a26a4392815708e507be793861d0c6609343ff902103fe40bc0fe84d103dd07fe56b84ef16f507e64fb8237153907be4a489151e4e251a07ac2ff0da211a481f86d31b72400422783b301e9069e196833310a23ed20c8c4312151045623581148223167c31981a7000211540fc81ef059e044427e8e551d2e19042db84a7054a1212088c1ef059e0bdc0fc86330b3e069c0008f0b1e4e187409e813b0176044439f820104ae0a3c7708df103fe064407c87a5122d064617786dd129a24cc46f819111e507fe60c8c9b191e07fc3bf42578c66167c0d3800103f20bdc785824d8176093464e41118c66167c0d3800105ee3c2c05d81ef026a0b3c0fc81571e4e075412f8b0f049a095c0888c7e84bf18cc2cf81a7000207bc17b813d03f2097c38585bb193d097e22a820102ce3b842408345092e125412f4201865a25cc100431788aa0c5a17bc1f90c66167c0d3800121360f6c17b8fb483df18bc27e85050c66167c0d3800108aa07bc2de8485086e16e418bce970c86178c16d856a83f318cc2cf81a700023c2c0f783dd0a2207e42df855b0c5e02ec26c81571e4e04f416783851e5a0c5c19a85ef0e110c5e1c18de9069e034c25c42ef8152029c529428f999e309c1b08cc884bf0d1c0078011051d07e60f7856104be16fa0d3c753034e11540fc85b709fa129c85487c082d723bc49e816b11fd069e0ac81f90ac60b1c17781230e661e6c25381a7035608fa0fcc2c703de07e431f83170ae610cc7ee87ca83f31d4c18b81ef0a0a16f427e8513061e08fc0fc875b08aa14d421b8484862f178c3e084310c7907e611f82ed03f214d4219863d0c86189416c902284bf13f428281ef1b8e3f1c2f182db0fa907be2d986330b3e07bc3a9800083df16bc0f7425784ae26a20f7ce9703de16cc785859284af25d44c6899d032225f2126c8111ef907be2f6841a818b03144d58eb3127e2de478f8b0f0e4a1a246dc8a9f0d2a1b4c81a8dcf01c203ec56c414d82922de45c58013170d05260628f1f161e3acc0ab814d15b20524087cb8b021e2e1a0a4c21917160524122414d85520bec3698db909de2e043b480e1081226aa062cf2711523c7c5878157018a053454089891516373c20486d303aa36e429784ef1541053674f814c818b2cf47938ad902ae3c7c58782a905f61b4c6dc84ef018a23244a084090e7e0752062cf1f161e0aa417d86d31b7213bc368869502ae05041268409018a07bc0ea424d935a3c6c4be41ef93be14ca0a6c14d07c1043e2ce8a4a811b1674001c44f08ce272c009830120a6404c70386d10da614e434a81611b72053c376810f021a023401480030f2e198432e80ff03de0e2435a86cb0b8e097c12642018bda3a5a0e6c6351e22173c29b83a1063203c4215827082df0b348084149889e0c0470386d30b9e36e47d283a080cb0194749411385a6209203acaeb029230342f08bee801704ac12b8da30889000623b83d504fe098400080cd001601d408986750cae1b3c2a686e4822709fc23b8001019a01d408987070caa1c946dd8faa8227))) (q (ReplayFast.packedGroup 6 0x342413182ba81b732f41498c7118e631bc62a8c390062036a149c0731b1634246c480db1b0d0a2e14581e51a810a2e284850f07ca12ec25e8e97097e1434149907f1d8a1dc474a82c1051633aa160cb2316362c941848b048527143c11784bf050f31a46ac82ef1ad508be286876c83ff136c14941e187ba353a0bac49f0f9a08ca063c0c70a12143c0ba8ba306b625720bac509018e12fc287848b12ba05d40f08e8b18a20a1406f8cb283c305d425f850f03fe079c62841758a1e0b841ab850d097612fc1e08509018e2f641c884c1097a122c25481e102ea079c61841e186ae0f5474583451be23b143b88bbf03ca078457585dd18cd07860f0905909ce2f6c59085d7189a310c1458c2a82eb00c40da81e503ce311c0ba8263096e2bac35181e10dbe2f6c2eb831c83ff0d446a540c78a1e07fc1ac894b0a1e0d6406383c1097e12ec1dc889d1261031e287835904fe143c0ff83590782143425d84bd018e3a5c4a940c7897e12ec25e848b045e052c71c83b9071a25844af8dc303c23e1406389191bea255c2ee836284c32e9c528859d168108963d48bca81232d4c5e48bdb14c602445ee42159c963b9438941f98f0a2d520bac1751ac631841778d508393392c329418f88d60a620c1cc6f1ada0bbc6ae4099813210ea0bac1751a9a0d44629417586ae0f7a0a4c7a703f205220a0cd85058a35da08cc60302b1040e6ac8d7706ae31a2032c01f04c20f8c2278d8f04fd007e13f810300ca007c130873906ca113c25581fb00e2411c2cf8301205e381c1e586d3079217543e4907d08ae04641f3906482070194130801f035205041608065035209840a0801f06ca040c1da87b504fd040e13082c7046e040c15a841082830cac00f83b301ea0d9415c82010205019613f80650ec605041438248828309fc038824904fe1ce403287630b2205d41da83e302820d920bac73900ca1fa4130812383920d92032c2490306098403081d50e720854163815902ea02f40918733017e01942bc818f089e0c0470386d10da61af46dc82251b56118c1328c90842b08540ac4183830609fa21cc06105a110c66348d6b06a636121eecc6305de35921eccda51e223f243d0414185f6050436942fd827a059a0e4c1c90491032e2cf80010656098430580cb003d096e1ee825b07b2040c124873904fe0bf43698db90e4a0f2217ec2fd06c9096e1ee859f07b208f439c84310c660004088876304fe096c05d82c3191910c621884390b9e1afa21cc3dd049210c41ee8755085510c611e83dd07b2092421882611c460f22218c5cd0b2a19a43e885f08857044413042698aa609a220dcca5083232d2209ccb7196a0bdc65d43eda14240c435c43df98b20b8463043d38bd607ba0ccc11103310f1e8668a1081b7057426b82790a4a1a9c35685d11d550126074804901b61cd21e2c46b1bf90a4e175829308250f0e12b86d08743146c6b4439f860209221cdce4511290e2615e8d7287072f8c74f8aba86c735a46ba82e11aad0d8677b873d05a10d7e3f38d4a869f34a41498cec86370d3c18d4339869e0ce2031c4f700c50d761b0806280e701cc031435b878e018a1acc3d300c50d5e1af806286ab0d74031435386b6018a1a8c35900c50bde1ab806285df0d5403142e786a6018a170c35100c50b161b18062857b13cc03140918b3a0242144c2891acd0a961728802819f033c5f1429180c21c62126c45904990616270818484f301444044255897e1d0a0f7c5710e7107860f786448143112405041ad889e165a0c5c1b5035903ee396907f02cd01862498e2505ae3d1c24f80fb08e201840c5848503c2103426f8e5d0b62166432182330a623b64167812c83c318bc09a80fb00c2124c3138471031612147a3849f0a6616d412a418b8926127c23884311032107c0348e85081a209a030c493093e11c4030845102420fac3b94183822201c207dc0fb0e71050e6d183eb031503ee23881e104f2103438b81e104f203ec206849f09be389416b82dd0306344428e87991e8e0f0479383e108a6050a0c1c1e104f2103424f84df01f63d1c1658736828708cc07885790bce0b2c3c785030c5613b472e830f0bee1cbc29883bd013a0a4414781830dda050c2248b5e83071a3c33f893103060392148c95d0f7e039433e8db90dda2f6a147c5a90601078671282d705ba03ec7a3824505961e3c0f0827a832f190c0cb863c823f0fac2468da3023e0f0a144c41919cd086e1ef843a80d713a4035821a82a331240a88c2318e90a0e1f58e6b0875035606a895e84fb2ae42c08be0849b17a41f6416782ce0e1403141ff878a018a0fcc39f18b907be22a8738813710e41f9809b004106366fd8ecf074e37f20c2c36d1f2505ce28a902882d7239430588e082a3037c06e8c16829b0e0c0c2806282931e9c643839b1911043e7708062818f3e440b940c58aca0f6c8514063967a018c5c6828902ae05345c4814906021b4c4d580c503aa031c08783091701043e0a48b8a818f0a240b48b8a818b052408780c508ce03fc3b080c7129105360a4810f018a167c0a68288829303140a8859f127e40bc1218b6316f1043e0a88a9e818b043c14480c51d662e1a062c18d029225240628b8905120c2418089410da605a40ea81a503f105260a8818d0512257449e80c51712115478588ef02d6) (q (ReplayFast.packedGroup 6 0x2f04532903d16a9117e0d48dc480830a7423080411682010449885370082108422f4451968224c41e68b52808314dc0208421205e0c043698d9d1e222e9a020c42100820ec64a583b112b910f614e8f9c805300a4332404180820ab6099811485530aa459c82b716190aa615682a916e50b161f58450831f0b1413c40418b7211ac231829d005a09e418e80411daa04fc0958191029a11b40c78c2d053a09e421e84210a6e27cc8098a1288db07a411d8de688d716e40b34463826a04520ddc7d30b1a037406f8c1b182606ec60a4461835209e222fc64f16ad0ec60098960808301041d8445b853a100a22cce8904d9115e6998d3705c234b2049c0931a9e352c17b8d548127024c6b082e71ae5024e17083551acd00060498000833f067c000418383060002057c0af000101ce039800080af015c000418f831e000222acde10001114e8568000818b0314000439b87360002228ce7100010f161e2800087db0fb4000438387060002035c06b0001095e12b8000803b007400044479bc60002222ce390001110e35c800088571a740004191832200020d3c1a70001108626c8000822b04540004317862e0002148c2910001104639f8000881b1b1c000430b86160002204c40d00010f9e221800087cb1184000419b833600021f1c67900010f7e3eb800087bb127c00043db8fb600021ecc7cd000105a60b4800087af225400043d59d2e00021e7c7bb00010f2e384800087933a7c00043c39d660002016c02d00010ed64058000873f2ff40004121824200021c0c79100010d96454800086bb428c000432b89f6000218ecfb500010c667868000860f3c2c00042ef9e3e0002162ce4500010b0e727800085833794000429d88d6000214ac45100010a4e2368000851711bc000415782ae000213fc3db000109f61eb800084f3121400042498906000210dc4810001085e22a80008353114c000415990b200020aac48b0665048e4238b60823737dc735410f8a260f8206dc05f1d2503361c0810e806300c435240718a42009c28c401f897a18aa000c27f019a036c038859f02b2007c091800081b7092473f829502aa086c038859f0002033439d82fb0da636746dc81110236036c0d48723090e1c043928f111b4a2a243d985d501c214a430c83d88353055410d80710b3e0004066873b05f61b4c6ce8db9022206a407086170efa185430887270e4a3f240f6cf11053a36920d4c155043601c42cf8001019a1cec17d80db0da636e439288b708ae0f2208dc07101b617e416a815500e2044403080e1019a1cec17d86d10d2a046c7ec81a882ab01c406d81550bee173c2cf823b02b2007c000844f047a381c038859f0002113c32a8703092207b42e540978cde01f2049c097012637920edc9b915561bb20cfc3f3084100fe01f881c80c7123c6c580ab00ea018c6c240cf819e117c2234195946a0654536411984fa2f62085c10b07d60464095880a821704ac10d81db0256042c10b8431050e1f84687410b8516055c138819f021604ac15f82c31e520a4c142843109f6110413c8e8518663a5c06980ab0e26097c06a8cc0852737dc212428b84e2067c0958005051604ec65f87b705260a1421884fb1be21e32149cd0f050e37c47c9878c851709c40cf810b02561e0409f82c321b2001413c828598d235641ae8d8484f313ec2208d0f1d2e10c46f88c330156362a138c12b022a086a119cd3d05ee34ca117c8d5208e237a0cfc19f0437007c0ac419f825611ac6d1810b0256067c15f8425091e11542358df108460ff41f884c30c85067e095819e83b704f40cfc217084906662048958818f05e417a80c70c95060e1e18e7482f30c1c0138520819702a40538a50815f3c2c088895080cb02bc478401f8492019413f801f0c6601c40bc8a890196075200fc1830ede044400f8248830709fc3b781110332060c05380650b950666215876e83071bb46dc86d3073d05e606d876e82eb0cd40b340db8e720d942cf80db079e000206dc2490e72036c1b2876305f61b4c6dc84ef0795036e39c827f022205d422480db0caa363c00f866882eb1acc36c844f1b1e007c2e240db89de36e43698301033209fa067c7c319f5031e26f82330a31026604c821a80e7114c741405789be14740ba8ef480970a041388318804f031c01384bf0a12143c3b7804b03b637c40f0404b804e079406385090a1e14340da84c11a0a12fc25e848b0952354c68f90a7006205e434f859b009601cc119821900ae3594745810280e73cfc05e8d7d01ae09e465c404b897a35fc25d8d7b098234140ae84a90b9235f426b85250b821c3a013c22f0a1e12fc14384bd03ca143c25f8ec5009613040da8d5918d235046c58d0919d6009c25b86a11c59012e25f850f009601cc6918df1050d01ce861804b8916143c06d82850a1a142414585c907ca12ec25e8e9702be0f841c881e5098212fc25481b5009601cc3b68183189e31c462a8c3918b6149401884b70d3e1a8c2cd84d50dbe033c02b407383ce31ca025c06f00e6060c0258d5f05de35c2025c04b0952067c6988cff096e1a7c2cd8e3c833f012c0af82ef1ade34d468184d70a4a12dc34f86a30b361c3c36f819f019f0c742e980ce81b7143428785090516172425d84bd03ca130425f84a9036a1db406d8cbd097a362c02884c11a82) (ReplayFast.packedGroup 6 0x2e14e831d04b600f4288802d0a2a1084015800b08ee00ec748902f13e5002e01e800b007716cc418400b84b600f428a802f031e0df419f802b1076002c01d8239031500ee12d803d0a2a00bc0c7837d067e00ac41d800b02ae0be428a84ff0a0e096c23d84330b6608fc13481652132081c1048ff88057096c138400b84b600bc0c7837d067e00f4288802d0a2a13fc28381570842010414e800701a600ec40e803f0fde04042478149001611ec21980e9035e05940558cc11a1a33b46508d7f18e6357c027802a8293144428a825b1076059412e80ab02a227cc3fa80b705521124703403b82ae096c017818f01a60df419f803d0a221454020812b10760a640a4803b02c90526152894b02920abe15882b9055e24a2158c9370566248a152c15112e216cc418817f16b203d483942998b6627b450888310c1a285212ec94b11c2235c46c82b10291063e01e825b06d211c201ec02f04b61084020829d029a059c21e813f02561074222825d031e0c9c021846d053230b4317803d089a123c72982a503c63272226c26d1421097612d814d083a059c210829d09921334192905f04da0a04236811305320974508418f853a096c0c7444584b600bc0a6841d053a3dbc22f8604887b096c0c8813108330a7421141e383c6236a1e6c96912de0fa43104375879a0dd21f6c44f089a2e9a1e6c0f5079a0f4e0ab89a0879b03d40ab8393919640bc4d840f581ea027c1c98307019621221dbc3d308a90e4e07a809f0b3e0e4c5a08ba70f6a113c5538d8f047229421c9c393205e2d5a1c9c44d08d21c942a5864f21ca1a24349853b072615143a581610e8a1b9c3248da50b86160a07ac94b013e24c407a895f02222584872905081eb24c44a5861d0c1a24941d8896101ea40143a482b911e2080446e43b1929624c41838255980e23c204fc3c1013e055c1b283b1076e095446583cd13610ede4b183cd175109561e0809f08a2085c23d81d504f211741d887e30c2e09544a58b110602366436880dd0c161a545d2906d193a04242ed80ba84ab0ec422883cd180e028c481892511e236bc11b8919056a09521d8c451069f2e8c817895c813f0d3c2288ba312962e9c0ab89b1013e0c043698db90dda03744e580e100c205a4237830917390d3e1a7895d205e11421a7c3cd0762114212ac9fd141e0f3446e409f879a2e9c4d88ba9089e11a48098d910b461922047c037027a023c12a86710c61023e09e8139075e023c18e843703220ca422185e50c5e13f424d834e811f0ebc0d483d71aee00bc0ab813d03aa023c04f89bf005e075401b861716420edc66e817106650ede5a981d508ca25745708ab70c2e2c84048823717ce0222047c1a902ae0f5c1ac809f119624c423286170fc6249448183b503f62d8c6d7823712c2246446e82b5011d0ed63748930875f00dc4148dcb066217cc09e863086eb2ea41ad896286af091c3af824486ab085c3ca435180b20fb21a7c5b30a2603a4134823e862f1e5418b434989921d741988007000a1f74420845a8673137c72f83d91be508861108c96846708cc69b432f9aee31a41a88d6a865b0f1444942e7992e323c1708c9485a7137c03842bb842e190a156cc8f06aa326a110cc9505ee326a0eece0d065a20a4197848b03ba0532073c0e702ae366a0f0c11706ba079c41f41df83520edc21b827883430c7428980c5086e3e3c223411783c2045c62882e118ad067e50a861713d9065e02d80090111057e11c80d482b316f40c8815902be07520bfc2b9055e2c8a0bec1331921057e6b58d7708320d44675813318d1045e0f0835106ae352a087cd211b02088465d405180a20aea074c30f0aa2214a03ac77719c100be0998075005e014c212408b84c62bb2029c03700be0dac044402f826604f4087802f02aa043c691402f821e348c0998ceb02be0ab46ac813900ea04cc09e8157082a014c045810b19a603a401781170d0e1aac0be89251b8226540608caf034232ea0bec5bd02a7148400f81528117014c0af82ad1ab204cc09e8139082a0dbc1bc819f0a5a022c0178cc71996333c26e83391cae0682017c02f0fe105561468cf2821f04cc03a881b0216043c1b78114821f04cc21240b7816e0ae41578b2a816f27bc1588a18812b02dc05d80950889039e003800f011101d609980750849020e6ac817f1ad501d603f8083010e01d40be82e70042043c1e08139058a10f40d4810b026604f40ab806f0eae0d246fa862f07ba125c2458155032e2d8c1d7879d08d6090c38a80bf01ce19ec33e86951b72077c4dc8fb31309077e7bf8be082ab0d243178df51d1211646f881df05020b4c412834f161501d6043807f010604cc03a8df5076a055203ac083010e0ab4087829d031a0dd421e81a9026604f409c845304aa19c431e86310502362c412807508f20b4a23dc29d04f110f600e810e82fb0104087814b0879043e09e817d0c5e05f41568087021d11e615e8d8485cf0fcc21e417d855a021c099813d02ae1adc3ce817c82ff0b9c6c2417d87c208f405d89510476035c06a8c7682eb36447994027804e05f40ba402782fe009c0f4447793e6281450189eb0dee27fa235c46b119511ce5988b5888e30a740c8841e880311242fa840088df2e945ef908717b111ae4ae896312be24c4234860d0fc62494374890288c7)))) (q (q (ReplayFast.packedGroup 6 0x85c00e825b0d523ac422a83b7098e1a0a013c01d04b601e41f38307010e145401e816700d602c40f484b5207209dc01340b1811601940ab82a704760bec06a86d10d2a3f8c4e0408b811601e2055c49d0912390c16c85a481170074183825b07ce0194305801d00ca00fc12d8301205e1b4c5d48db914d2080c7d98bc480f30194045860b00ca00fc05583010da21a547eb8417021a272c233859f00f22f7a045c0ab00ca00fc00e825b0b3e02c4607902f011603445db40b180ca02ac0678be28157055c00e8065007e096c2cf80ab016225ec4ea89d705720c0c3698db91b3a1c9437789b701a226e2058c4650c161e7c4e980b1089e0c040fd90131c0e1b4481786150c2212c43a3865f0c9102ae032803f02ae08f4055860b0163274c7e789848157275c7e7898681170c0436886951fae04344e5846700f20fa40d28bf480f30c043698d9d1b7219ac368902f089e381c7e486ed1e22058421684b1014a0944293871f0a91019600581d4807f00fc03c894b047a02ec0328c9c80f3022c01f807905c6007428a825b010e059c18a83c304de0f344b640938a2a10a203cc01d007e145421484a4807f022c4b080930c8e02c40b58931012600fc4a580ab016241446dc83fb07f2182c03c8239121502c64988093007e252c225801d1f76144412d86350c6e173c29b905f0b7e0a9c2bc877c815724c40498465007e252c2258157117e182c46780b9118a02c415a89b9101e0bfc34082950732151a049c093126200fc05589631fb20312067c3090349031617789248157055c005801d04b6234445f8293079e233437986cf119e231428883df02de3fba049c15712621a54368809311a222fc7d582ef118d024e00e825b032224c434b86950da200fc4a58093015625a414a81ac81570a4c1e782ef0155024e23386971b3a36e400e83e90dde13bc049895f12320b342e7905e8157237c7d589268127112c6dc8d9d15fe051c1cc8638807f24c4049803f003a0f0c12d80c511ca113c055896d01a20ae48008968818b024c01f844f094a02e600e80ab859a38c482f4093807e00741e1808b12de182c4b58511059a18ba01fc01d0786022c01f896f0c16185c4b5892b0a221d4a01fc01d0f5624c400e83c30116002c12d803f0a22049409e8a23070a37a475a8c33045e238a01fc81702d600fc41b860b20ba25aa045c00b003a096c088830706ca24c41d883810ac2371c81c8f850cc63d8c1a6803d02d6022c305896902c62482045c9650d9e247201fc2b91d3900f600e825b02e500de25380e8803b00742de800b003a09fc01b872d0fba0a1201bc00b03aa020c218803d003a09fc01b8dfb06621324045403d8c5e00f414282c7007a002c00e811101c209fc01f8626809330cc4f989fd1fc2237201fc7dd1bf61cbc26486fd0662055c01180d30012106c1448651007e0d4c400403f82ba0a2462b8ccb192a33840e38048807b04f400e827f0c6200f401b8f08807b002c39680828077092c498401d803a00ec09e862f003a00ec04781a10b660f741ba8d768077002c01d907f065d00ee00e800b03aa00ec0a6816706960d1c1ed8e4b0fba3b9444980050c4e18bc2df85651e2e101c0c382cf007a30cc3f6403d8376067a00ec00b007600f409e8135007e0d2c83f8167068e0f6c1a28e4b0fba00142df83810aca3c5c04983cb0cee157400e4093a1923ac201fc03d027a0cba01ec03d012600fc005834b068e0d1483f872d1dca0014245823d03d204fc1998105096900fe00581d5007e053409982890fe60bdc6b5403f812600f400581d5007612fc2dc823b034e055c14a80d704f20a4c5108375007d024e01e800b01f6024c0f3811680eb0ab464b403d801602ac07d80ab1aee002c0ea803b0126045c0ef8133007a0b9c0f1807505420d7c3b5839d02aa27aa03ac4e30472429201ec0ab022e04e422b809300ea138c28f84bd06aa41a4207803d06c501d60558117026600ec0ef84571aee002c0ea82a106be0abc170835b00ea2c0c15c8b16815735dc05580b91bf603140ac814d006e20a419880891a12132402e8fc1019e056c131891906b62b7a062c03b02b2053411080371726104c06e88dc817302ac6bb800b078602e406283c7006e022402e805b03aa324414482f7037e3462062c0ab02b102e60558159029902ae005834b1cc2014c05c8c2d1d9e3ad408280aa8173014c7308a1104da1cbc055cee5027d00fe0558cb6807b044c15c8824807700fc019803b017602e411e80888077031401d803f02ae418c2098033007a04547c2815f007e00ec01e8033018a055c83181151f0a08e401f80c50076002c0ea815720c60f0c0808412822b0224209800b03aa055c08a823b01a9045609e81330466188c14441018c1606ca045c133027204f41d08651050209b40458c90818b00ec0ac40ab8366182c06a403f80760cba01ec03b007e00f41978f8f011e02aa01fc0b9007e0ebc01980890157144c049403f822e1e1c0a6403d80760314047832e8077002c01d83050aca392c83f85be807702e41a3401d98660f1a005c29d063a00ec005801d07d600ec005829d007a110c0988da2807b0a7414a8349050500764148e0d0862002c00e87d90077002c01d802f050900ee2de800b005e040a015c33b1246236415589128017002c09a825b0229) (q (ReplayFast.packedGroup 6 0x1d44077852c80ef12b437d835c806f014c03b800d006e036c40681b5018a006206dc1a908f6075407a84bf001606d480d8c6902ca04d432881b90ed503160058245048e08b43ac4077801a0cbc01bc05300ee03140ea800b036a09f401b8520818b014c13e8077082a00fa03bc00b036a09f425f851d09c60062029c00d00a600bc0ea813d1a1201dc0e2817c80ef00bc0ea81330511017e0058b5280a7053413e8430801b031400684e9036a0454029807700be002c06d8c32818b01dc08a832100be002c13e81130189045603b805f058210dc21540db89c20da416082c30716203474c405f8016017c062c1b5048d017e03b827d022a017c270855906b9017e08a80b3016a01dc13e81b5018a017c010800b027200bc0ab8de901b60dfc1ab821305ba052c86840c5822a031403b4115835201dc05a80b3036a014c1b483a9022a00346f48c32822b0a7419f84a2801b06d408a90bb036a04547588077064209f408983410019044e0d4830f0ab21eba006c1b5022a01dc089800d04ea3ad4191827d059a04d47cc81a90ff63a0c1b08020822b06d403b827d02260bf4006411384fa06a4270836909820c3c1c5847f1f2e111a006c077036a003402f836b006a00bc1a6848b02020622006c07704fa06a40da8167063e0c841918eb51d623abc79882e50ff63a0c51083bb100e0e1c18784e5067a0d040ea8dff001a002c12287311b5e193477b8109061604440898467109e3f5c37a81228227264c30b89a682230c0436886d30d2a3f5c77f884a8203083410582c281ff0c3c3ac818880ef06d407f8c4b00ed03fe07f8101005e01de03b80ff050904066f8872d186503fe03b907f09c203fc0058071001600da07fc077036a3e541ae40fb8016020203bc1b500ee41fc14e80fa80ef06d407f84e500ee044408084cd1d9e3abc1d141119c960a740c683ad074e002c7428069000a392c0da80531be230b41e2824706663d7c6e882e507fa10e207fc1b500a637c461980ff074e06d41958eb5078a224c0da800b1be2091410a864d043607541d384030df2097c40f8be081ff06d40d480ff02021334757810f944209e2080c1b500a637c461940ff836a014c6f88f99186501de262807681f70c7473140f586fa045a074c94b11e6301c49940e38ea61822062c27d02cd02e61808dbb09f102c6005809e815f25dc82089ec815702ac81789fc8157252c47188bf05e62392049c13d0541022e16983dc81031384038407983e607dc120406f857a043a035c29d023d019600582cd05921482024c00b07c100fe142907f050d00de0178037050e37c401ec185003100de0178037036a0a14312815300733b141434037850a04f431540279412411c509401d83ae3252005c01d004e144412d800b1f3e0e12005c037003a009c288825b00720a9c09e82c7059a288c3048eb500160c84024400b806e009c01c82cd1d6a007412d813d14460b1c30480650a22002c1cd8c33033d002e0138039059a0074288811104b6002c8018327092e181c4474039804e049400e4037803a024c013c157003a096c0138365006e270c01c8037004e007412d83650c8e019401f80ff070500e60328467006e0074013825b06ca0f241e1803f153200e47fb4037804e00f40358b5500ca119c00e8293079e0f240ab803f00de02a401b81db152101be1e180650c1e0bbc581406b80ca00f40678065007a119c01383c9078600fc0358aaf1f9a3fdc52c86950da208f45018fab05de2c5a035c0270792019401f80a90d621a2434a9035157100f600e802705260f3c0ab89b907a60c244e040398d2e36e45ab8307062500de376868d0de21a2422783e90bae1b9c1ca8c3a804f00dc0138b590c16019201bcb55004f055c00e8065007e096c0058079060e022c0138039006e0a9c09e813b026a0bec36986d51b721abc01e80bb1f0a39042b08dc71f8e40e41338f6305a206541a6841b07fa02c40a687f301be1fe201ec01d00f2055c045806b007302741c080ae806f00dc03c8039026600f40ab808b00ca00fc1838027001601bc05d8fc720720b6416b80b919220a7c112808080df007403c808b02ae01ae12d8381192e270407a8be0806f007403c8039026604e4037803d02ae022c032803f060e009c12d83e7086e064410b82771bd6102c2218951064a17a411f80370aa201ac17681ab05361d4405f80e30cf619fc34a86d51fc6020417d406b992205fc5084039807a007403c8307004e096c1f38437029a141c27f8039015600dc11f403980f2007401e825b029a13fc1db81570116019401f8307004e0f9c22e806b0702027401c8e6d0172053c4bc89910d9e26e205cc6970d2a36e4368819505f602c415a8fb315e902c67d98a1880d701e4013801d007a096c0a6837d09fe0edc283808b060e055c032803f01760cd406987e102a20424035808192f20ad44c8406b95e6019201ec079004e00f4045801d04b60f9c005806b0102398486b8c2d14210206013801d04b601e41f38437060e002c04081670d063d84283878b076e0044002813f0b7208fc083824d01d1020600e825b00f20f9c0358065007e0c1c013808b086e06440ab800b00de0204042813902660dc406d85bf0542158411f80bb12a202c405f87670ea21fda058c0e30cf619fc34a86d51fc625c417d403d860e) (ReplayFast.packedGroup 6 0x13e0ab88cb0016000c4b1895d0112055c23489310fc6240c20a804f061a2494306821d12be02843d685e71f7e2584000868901022372050c3f1000208dc46e404f926223c418081030da21b4c3b289571196258434a8db90f5a3dfc836895f009e18340504103801625744ab822711e102260ab88cb12c6040c0448956820f08dc46f40899262256408380890c2e24c449282ed057e093c2af8ed6820f000c48c904706162582081c9631262055c4ac88cb12ae022430b892500a2002c1da8daf16c6161a044c00b0111040601a802480533cdc01440818596020207fc217062d034613e80d0809705ec02540fd8016283a077c5ad0671015e005805681cf002c4df40df80162efa06ec00b14c5036e0058b2081b3002c55b40d580162f6a064c00b17b1031610b87b08167002c43b40a58016148204fc00b048902660d483bc8103113c0e6407b8016103203bc003013210ec70b8750807b002c5ee400385160a4c00189c5007a000c14e81d50516182c4e0403d80060a2c46580030516268401e8003053a0754145845d00ee0b1c03d8301205e1b4436986d70c2a18443a38db90c9215ec04089c30f5a067421f898e8103000c14e81d5051611742178435089e16140d686cd07d226e203dc2930516000c4e2407780060a2c14989c500060a740ea828b0c2e265201ec28b001626fc001c03d0526000c14e800b03aa0a2c03b85891fc61a54368874d06020b7a03bc08100ee00f4001829d03aa117421784350c2e1a6c5478a8700f60b1c1808ab11b321b4c0d6819d039d020601e82930006002c0404089894205d2040c4a11e66109c3a74077807a000c14e800b03aa0a2c149860b01aa04643a6403d800600f4145829308ba06cc6cc403d85262d62001c293007a002c5ee8293007a2d6401e829312c60a74149803d03aa1174180902f0da21b4c5d486951b723f640a78109000629a47d980811789000e1498b2705da07ec0f88237000628545f1800105d2381201ec0770da200f41e84077853a075401e861708ba1a543a38fe3029e3ccc05f81090112249201ec29d03aa117403b83010da2366434a814f0212086c4168d77007a037c63440898af21c4c6f4882c80f70fa4180902f08921b443698d9907f2364434a86e71b72030c0608f33029e13e42bd810d014a087a03bc077053a075430b800b160a02245a6809316ae0314059807b013e032c05d821b1931031614e829303f102ce21a87ad0f822b2c00084ef13e61a2434a87748127185c5828fc3208e28fc6d78aca81130a7403b81d50c2e2c140448b570c163f0c8438b55147e2d04048d097011f08dc00089f281130a740ea8617160a0a4c0b881f88103009413e820280ef002c5a98077001610bc21a8081177e2f6c0d6905081030a740ea861704320a74005829316422f6c04890471b5e2baa03bc29d03aa0204305829d03aa002c2248d8f17b21eb45318aeb00ee0c62040c29d03aa185c3058080810b40bc5d1408180162f64590800b02e22efa03dc7ad15960a740ea87ff06322d3403bc5cf0d310196005824680c701441cb405d87b2002c121405b80a218c202ac1330049009e01389e080a70a740d48279004a0a1420e8ecc80a304d40124045a0da2f72021c285007300e4012403d805e00941b88d85010e04f46a0862f0f3a28440df8de91a4500de41681d4804b0094675802f03aa1cb441a4025804a0cbc0818037028231a2012cceb007a0a146348d8506a635ac02483a707560eb46f88d87193a348c0e082eb0d4e1aac6fc82a302ee00946848cbd065a0caa01ec03d066e109441081d4807b00f40028df71ad500f66b5907f19d6002c040861d1c6a32f42708415053a00f425e86250a3a35042118da3036a0fcc6f88d2300a2136c12c8e51020e334a01ec4151b16002c040861d0b8237c4691803d03fd00de114907f000a00b46874035853a10aa015c4410f9e0f5400ec3a7001b12bc264843b08061e8a000c00d0002007413e802b06f603d40808ee28057007413e81a9000206d40158f99021d00ae00081b521750076000800d036a007461a82871d6a3ac40ab8e2f01ae03f42188ecf1d6a055c0828c3500161484032877906a204fa00ec001001a06d400e84cd00863ad47678eb1006a00dc07f8045005610c2022c00b03a21be429084ea806f055c00581b500ae03642188daf005e04f40e8819703aa32443b581bf051100d600587eb048900ae00586f90a410076000800d036a00ac00e828702ae08640058035005e04f40e881970112075402280830192133c648876b051a068c3558d6b19d61b8c02a401d801a00ac000800b036a007402b80cd006a04f409c808900b6324c1238ebf16c618c420780628057002c0da8244803b0bb400e80cd03a20d5a00ec1d306ad000600581b500a600dc09e801d09c60004290801f0a39000601b8053003a01ec0ab81b500ba0efc2718139001609f40428001048e1564402814b0f2500060008d9a803b00dc029800d036a00740da827d01ce06d4005827d00ae091401781d5027a055c1ab82ed032e194464881b70ed500760058077003a0ddc0478520803b055c0058247048a00bc0ea8139027a02cc1098211088e0e346cd81330ea2106c04987f31922007413d80dd005502ce0ab800b048e091409c814b0772418c05981e10266))) (q (q (ReplayFast.packedGroup 6 0x1ef40054045803e03fc0228047061e0814765400789da15e41474005800a01241b98367000e18ec317400780920d9c0ea8007026a20b2003c04906e618ba002c02b0002001c002401388c6004a005c00b06ad01de00582d280e3002c045406f8196004a036cc03002501a61ac80128007000c23e4067a0e6004a031c00b1ebd011e001804680c33f84009405d8006100a02dd0870025016634d801280a73104009404d8e4a004a025cfc30025011600184ae807f0304009403d8186004a01bc0a7002500c60548012805303940094027801615d2011c00b139d008600589d08037002c4cb40198016268a00bc00b15d500460058982801f002c5d14009800609e2002c00300921cac3178627027604d409e82cd019a038c0028061058a04dc678800903360192004c0ab0c0e132c6194005801618bc15382cd027a0b1c31381d5048e027c1ec800509ca02bc6c28c33041a16840e08d22800b0d340cd800501563afc619400780920db40038425006d001e02485010a2e04d40988007025604a416281b10016000c024836d181220341bc85010a16102428b82490056000408d841f048e066c055812d02ca07d40c08eaf041a026c7c68534800f00ac09881350092142c1bc836d0812145c12480011a82001c1fb801b0396027c00480d30456205400c80aa801331a4026800b048e07ec0048d59038600c468440098016004c123809f03e242647578209041a008c0048b67052e003c6ac84b30635003e370867300fa06f46914007809214042858517001e001c0048003001618ac37f809f048e0e3c6d7819b1e91003e0058013001e012428083790a2e004408e8021002e027c12380791b5e066c0138165052e3824108820f18d22d9c11182b515de14fc56f40179bae42646d7809e8023000c00581d50212012428084090a2e04bc59781b1002e07ac07580ed0876091c7a58e1703360d5c16b87bd02224262007c00b03aa0424024850106f2102428b800f0022001402c812700ce027c123819b0156059410490990222094c16e83f500ed000601580c90002003400980dd1b1e113c22480d50102037a006c00b1746301c06e40018016004c04280130006002c0738001049209f40448051026604c4014806105de0a44004803f165e040c68783ad07560e9c194822307b2003403d85891982012c651826515d500a600580890212407c022400180a6000c0d483d707ce00f4009846915c20e440fd80b301aa00a406c8475029e042402d80db058e0bb411b879b000203f202dc4d3043a184c0f6405380160d3a015c02b00bd00ee1d2801280572d54001805b134201741f3802b03aa0184208803b005e0124012812900c637dc029406380160094084804902060a1c1d58d0f0576034c16b82db0486091c0ec82350af211ca015c00300ba0f9c10b841500d201240128063010200aa034c00300770c2c05d803b1939017600183e716c603140cd80490a0201a40ea805d062a01b46f4836f0e561dec4f9406d83aa0334099882c80d31404317833d0c7501765b187ff169a2d0418c85cf0f5a0fa400980a9080203e4565402b805604cc143405b93422d5c0098fc3210e2d0402d869b16aa2a3c51f805d03aa185c0498b0501222d3202ec3e5169a411c56585e7011d016e02d8b5500c22d6202dc013210e2d04050800b035209f40448ee5026a04cc2188287074e2d640458003001a18aa014c6950da20c0402f401da05e004e498802900261eb402d815700ba26e448d801d12d20bbc0308199124d0076005801300b6017401487ad1236055c4dc801d1296257423480a301d21f8c15a81071209017600580130052055c00e894b12ba3c0c20887ff05b22564034805d08ca185c3f18c07118223ac47380a3058e2da415a88d280bb004c01487ff00ba258a034c0130f0600a6014895e80b7000c0098029003a257c1f387ad0092246402d819b063214042e7875319d2249202dc01d04aa252a02bc00307d6163a014c15700ae00744a580ad06021b443698db903fa232c4b1800b0e8e1a544ae81610051015e005895d003a252c60388f100260bbc1b280c5078214dc18086d50cce169c2bc88310bfa2562009c9610016257400e80131295013e02a8102803b007402e804e803b013c046801d00ab02240348e8507b900760058057011a013c0d4806d07ae01840288055003a007c1ec83dd09be186c187838b050e000c3d1843a803b000c0d48083003a016a02ac08d00a901b6001800b011a013c063810c80af02340378057014a0794001800b00ae013c5b1806f011a01c449880a505a602f40bc82dd013219dc0a18959046e232c23380d70e82138c83f816d00da110c1f7802100fe04fc0848749207d01b60988541027201b204cc17b020a064a02bc00300de02340a1804f035201441ee83d905aa18ac077805709be035c2c587410716201c201809907de02d4010807f007d01be046806f021f0144317406f800624c4027808d00d6043c2188df111260b540e48e4b05e20bd480f800b12ba257c03788c2821f002c4ac895d0e5a04cc14482bd12bd0436046810380aa10c2050c00308c10236001842a809f055c027893112c6232c046808112be095c76b408d80162574465896107ca256430b808c8113000c21580248103000c18580510339013e027826b1261) (ReplayFast.packedGroup 5 0xc043698db9009a02344db4009800200140108019005a0d944dc80230dee411c00d87c7002d001e0ab801f00020014007807701f6001c09081d50c16183c4e284051329001e00f800f01f600240038133003e003c00480fb01ea002c687400f800a055c01780e6801b006c029801700060042004c00500d2039a002c005011a003c004800d000a003c03780bb016200240328087036a0c0400e80b90da61b545288843173a098460e8db90cfe09dc036802915be03cc07b803f007a196404b4009801e2d0451f805f0626150c6058db9151e0f6401a40058012012400283ad005500160048049001e327401b801501ba00140128301008a29a2004c027001e002401c83b91f0a02540198012807302ec037801f05ce03ec03a4009801206a414a81dc804f003c013800900920eac015c0250266010a013c1a9042e009a007c02b001e2d0402f805b16ae031429b803b151e0f6401a8db9009900d60008b5900be02c434b872920da13d4306810913e62154582400f803a000401583010da636e40078039076600d42778ba705de2e74588805707fe0752007c0010056003c18086d50cce02c40288217018a07bc00485370aae126402484f50b5627f4276808702f60b2411b81e907c6011a028c00107da2e9c7038309019e173c5ce839f173d011e00e8ba9001e1a445534039803a2b7a01ac0011cea0adc36980611b722ea427781831739000e10082bf1b5e000a017c02f000100ae015801f00a10016000801f000a01c4017c069071100ae5b1802b17c62d6400083010612033c3698bc502d22f3a015c00116c600ac5ab83010c161b44070869510560402015c001003e2d8c234844f0c1607541f28035020200bc0858135026209cc6df8da50dde1b045a683430b9e0c4405b401f8c3a000200ac037147d00060ab8000802703d41148166800b09f402740018056007c01c800500020c0436886d30d2a1d1c6ce80550a6e3c445ef80510ada15542b38be1002601640238f7f1e6601ac55c8109017e15e411290830029015601583010da636e401c800500aa0174035802f00262f0422484ef09f20514576809d01e2018c0bd8ecf014a0a12031c2e500c60b24118405d8056007c18086d10d2a00e40ea8fd70212022202ac08d0071013e038804e80a30224046813300e201542184047805611a439040458da211a43884039800a2e9400e802a803f00144e0400b91f6034c03340078fe610940ea4005800a00240d480b11aed00160158001000a09f40448133021e00e413e8089021e014409882490782001c31583a707560eb413e8051003e0174199832b01a60114271850300ca)) (q (ReplayFast.packedGroup 3 0x406889c280030014005827d137200040208003013a02e2001c27d001d00060008005137207540b1898f000a0024001800d009625fa006c0050016001c13e83651385000e0028007001609f41b289c3000200144dc80070dee000c4ca400980020014003800b04fa0d9432380090046075406889b902c6175c37b800c8017007c0278007800a26841808007001609f43698db9009a00144d8400b800a271400080050c1a182c0ea810b1329001e00289a1000a002c0ea802d137202e40038005006226c2003c0050016075401689b90082001c05c809d001f1fec03983b908320c8c302400b80020014003860b134e) (ReplayFast.packedGroup 0 0x157000a26840028393000a001c005827d06ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23342 : (runProg 6 (evenMask 217) (s23342,get4 s23342 0) p23342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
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
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u59 := (R (R (R (R (R Z7832 u44 44) u64 64) u108 108) u123 123) u128 128)
  have good : Claims4 f s23342 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4459,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5385,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2161,Z5863,Z2161,Z2161⟩,Z2994⟩,⟨⟨(R u76 Z176 76),(R (R Z4640 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1357,Z5511,Z1357,Z1357⟩,⟨(R u80 Z2470 80),Z6949,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3417⟩,⟨⟨(R u76 Z499 76),(R Z4817 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5646,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2662,(R (R Z7532 u44 44) u108 108),Z2662,Z2662⟩,Z3741⟩,⟨⟨Z926,Z5217,Z926,Z926⟩,⟨(R Z1868 u108 108),(R (R Z5761 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2796,(R (R Z7819 u44 44) u108 108),Z2796,Z2796⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5409,Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z6735,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u59 Z3056 59)⟩,⟨⟨(R u14 Z255 14),Z4682,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1410 u123 123),Z5544,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u113 Z2517 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨(R u76 Z543 76),(R Z4837 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1750,(R (R Z5683 u39 39) u103 103),Z1750,Z1750⟩,⟨Z2679,(R (R Z7612 u44 44) u108 108),Z2679,Z2679⟩,Z3817⟩,⟨⟨Z960,(R (R (R Z5260 u39 39) u96 96) u103 103),Z960,Z960⟩,⟨Z1943,(R (R Z5791 u39 39) u103 103),Z1943,Z1943⟩,Z2841,Z4242⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z5459 u96 96),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u45 Z2331 45),Z6812,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z302,(R Z4769 u72 72),Z302,Z302⟩,⟨Z1443,Z5572,Z1443,Z1443⟩,⟨(R u113 Z2552 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3559⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4861 u72 72),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1801,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1801,Z1801⟩,⟨Z2749,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z2749,Z2749⟩,Z3877⟩,⟨⟨Z999,(R (R Z5289 u39 39) u103 103),Z999,Z999⟩,⟨Z2030,(R (R Z5820 u39 39) u103 103),Z2030,Z2030⟩,(R u59 (R u49 Z2895 49) 59),(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4622 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R (R Z5483 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2385 45),Z6860,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3325⟩,⟨⟨Z366,(R Z4796 u72 72),Z366,Z366⟩,⟨(R u93 Z1493 93),Z5618,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2604 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,(R Z5737 u96 96),Z1834,Z1834⟩,⟨Z2774,(R (R Z7769 u44 44) u108 108),Z2774,Z2774⟩,(R Z4009 u72 72)⟩,⟨⟨(R u88 Z1028 88),(R (R Z5344 u39 39) u103 103),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5836 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2965,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4471 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1132 88),(R (R Z5390 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2183 u108 108),Z5867,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2998⟩,⟨⟨(R Z190 u72 72),(R (R Z4646 u39 39) u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1362,Z5527,Z1362,Z1362⟩,⟨(R u49 Z2505 49),Z6984,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩,⟨⟨Z512,(R Z4822 u72 72),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5658 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z2667,Z2667⟩,Z3762⟩,⟨⟨Z932,Z5225,Z932,Z932⟩,⟨(R Z1894 u39 39),(R (R Z5765 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2815,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z2815,Z2815⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1179 88),(R Z5420 u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z2297 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u14 Z262 14),Z4700,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1414,Z5553,Z1414,Z1414⟩,⟨Z2522,Z7089,Z2522,Z2522⟩,Z3503⟩,⟨⟨(R u76 Z547 76),(R Z4846 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1755,Z5688,Z1755,Z1755⟩,⟨(R u49 Z2688 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3827⟩,⟨⟨Z979,Z5268,Z979,Z979⟩,⟨Z1957,(R (R Z5795 u39 39) u103 103),Z1957,Z1957⟩,(R (R Z2865 u24 24) u64 64),Z4262⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4592 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5464,Z1254,Z1254⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6831,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨Z317,(R Z4774 u72 72),Z317,Z317⟩,⟨(R u76 Z1453 76),Z5593,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2556 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4866 u72 72),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R Z1814 u103 103),(R Z5723 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,(R (R Z7731 u64 64) u128 128),Z2757,Z2757⟩,Z3881⟩,⟨⟨Z1009,Z5301,Z1009,Z1009⟩,⟨Z2044,(R (R Z5824 u39 39) u103 103),Z2044,Z2044⟩,(R u113 Z2927 113),Z4350⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4626 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1328 u30 30),(R (R Z5487 u39 39) u103 103),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2398 45),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩,⟨⟨(R u1 Z408 1),(R Z4800 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2617 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4888 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,(R Z5744 u96 96),Z1847,Z1847⟩,⟨Z2778,(R (R Z7779 u44 44) u108 108),Z2778,Z2778⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨Z1039,Z5350,Z1039,Z1039⟩,⟨(R u45 Z2084 45),Z5844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2978,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1136 88),(R (R Z5394 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2187,Z6714,Z2187,Z2187⟩,(R u59 Z3011 59)⟩,⟨⟨(R u1 Z207 1),Z4654,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u59 Z1376 59),(R Z5535 u96 96),(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R u113 Z2509 113),Z6998,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩,⟨⟨Z531,(R Z4826 u72 72),Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5672 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,Z7582,Z2671,Z2671⟩,Z3769⟩,⟨⟨Z941,Z5244,Z941,Z941⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,Z2822,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4532 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z5436,Z1186,Z1186⟩,⟨(R u109 Z2314 109),Z6797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z270,Z4714,Z270,Z270⟩,⟨Z1420,(R (R Z5559 u39 39) u103 103),Z1420,Z1420⟩,⟨(R u49 Z2527 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1761,Z5699,Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3857⟩,⟨⟨Z986,(R (R Z5277 u39 39) u103 103),Z986,Z986⟩,⟨Z1967,Z5808,Z1967,Z1967⟩,Z2872,(R (R Z4284 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4604,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2356 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z343,(R Z4783 u72 72),Z343,Z343⟩,⟨(R Z1461 u96 96),(R Z5605 u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u49 Z2579 49),(R (R Z7275 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z4873 u72 72),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1819,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1819,Z1819⟩,⟨Z2763,Z7745,Z2763,Z2763⟩,Z3939⟩,⟨⟨Z1018,Z5309,Z1018,Z1018⟩,⟨Z2048,(R (R Z5828 u39 39) u103 103),Z2048,Z2048⟩,Z2950,Z4362⟩⟩,⟨⟨⟨Z147,(R (R Z4630 u39 39) u103 103),Z147,Z147⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R u109 Z2420 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩,⟨⟨Z459,(R (R (R Z4805 u39 39) u72 72) u103 103),Z459,Z459⟩,⟨(R u93 Z1592 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2644,(R (R Z7494 u44 44) u108 108),Z2644,Z2644⟩,Z3710⟩,⟨⟨Z898,Z5196,Z898,Z898⟩,⟨Z1854,(R Z5749 u96 96),Z1854,Z1854⟩,⟨Z2782,(R (R Z7795 u64 64) u128 128),Z2782,Z2782⟩,(R Z4026 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5358,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),Z5848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2985,(R (R Z4438 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4502,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z5400,Z1148,Z1148⟩,⟨(R u59 Z2209 59),(R (R Z6724 u44 44) u108 108),(R u59 Z2209 59),(R u59 Z2209 59)⟩,(R u59 Z3019 59)⟩,⟨⟨(R u65 Z239 65),Z4663,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,(R Z5540 u96 96),Z1403,Z1403⟩,⟨(R u113 Z2513 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1735,Z5679,Z1735,Z1735⟩,⟨Z2675,(R (R Z7598 u44 44) u108 108),Z2675,Z2675⟩,Z3810⟩,⟨⟨Z954,Z5255,Z954,Z954⟩,⟨Z1934,Z5784,Z1934,Z1934⟩,(R Z2836 u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4551 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1231 88),(R (R Z5446 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2322 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3183 u30 30) u61 61)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4726,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1431,(R (R Z5563 u39 39) u103 103),Z1431,Z1431⟩,⟨(R u49 Z2532 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4857 u72 72) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1789,Z5705,Z1789,Z1789⟩,⟨Z2736,Z7707,Z2736,Z2736⟩,Z3873⟩,⟨⟨Z992,(R (R Z5285 u39 39) u103 103),Z992,Z992⟩,⟨Z1973,Z5816,Z1973,Z1973⟩,(R u88 Z2879 88),Z4308⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4612,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5478,Z1307,Z1307⟩,⟨(R u109 Z2361 109),Z6853,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4788 u72 72) u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u59 (R u49 Z2589 49) 59),(R (R Z7331 u64 64) u128 128),(R u59 (R u49 Z2589 49) 59),(R u59 (R u49 Z2589 49) 59)⟩,Z3619⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R (R Z4877 u39 39) u72 72) u103 103),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1825,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1825,Z1825⟩,⟨Z2770,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z2770,Z2770⟩,(R Z3998 u72 72)⟩,⟨⟨(R u88 Z1022 88),Z5318,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2068,(R (R Z5832 u39 39) u103 103),Z2068,Z2068⟩,Z2959,Z4374⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4635 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1349,Z5503,Z1349,Z1349⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6903,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3388⟩,⟨⟨(R u14 Z478 14),(R Z4812 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1604 u96 96),Z5642,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2648,Z7516,Z2648,Z2648⟩,Z3733⟩,⟨⟨Z907,Z5205,Z907,Z907⟩,⟨Z1863,(R (R Z5753 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2787,(R (R Z7807 u64 64) u128 128),Z2787,Z2787⟩,(R Z4034 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2145,Z5854,Z2145,Z2145⟩,Z2989,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5387,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,Z2995⟩,⟨⟨(R u76 Z181 76),(R (R Z4642 u39 39) u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u80 Z2476 80),(R (R Z6952 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3424⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5654 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2663,(R (R Z7538 u64 64) u128 128),Z2663,Z2663⟩,Z3756⟩,⟨⟨Z927,Z5218,Z927,Z927⟩,⟨(R Z1869 u108 108),(R (R Z5762 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2802,(R (R Z7820 u44 44) u108 108),Z2802,Z2802⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4521 u39 39) u96 96) u103 103),Z35,Z35⟩,⟨(R (R Z1169 u24 24) u31 31),Z5410,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6737,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,(R u59 Z3061 59)⟩,⟨⟨(R u14 Z256 14),Z4686,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1411 u123 123),Z5547,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u113 Z2518 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨(R u76 Z544 76),(R (R Z4838 u72 72) u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1751,(R (R Z5684 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2680,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2680,Z2680⟩,Z3821⟩,⟨⟨Z962,(R Z5264 u96 96),Z962,Z962⟩,⟨Z1946,(R (R Z5792 u39 39) u103 103),Z1946,Z1946⟩,Z2843,Z4246⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4589 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z5461 u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u45 Z2332 45),Z6815,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z305,(R Z4770 u72 72),Z305,Z305⟩,⟨(R u76 Z1447 76),Z5579,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2553 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4863 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1811,(R Z5720 u96 96),Z1811,Z1811⟩,⟨Z2750,Z7720,Z2750,Z2750⟩,Z3878⟩,⟨⟨Z1003,(R (R Z5290 u39 39) u103 103),Z1003,Z1003⟩,⟨Z2041,(R (R Z5821 u39 39) u103 103),Z2041,Z2041⟩,(R u49 Z2901 49),(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4623 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z5484 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u45 Z2386 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3327⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4797 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5620,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2605 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5738 u96 96),Z1837,Z1837⟩,⟨Z2775,Z7773,Z2775,Z2775⟩,(R Z4016 u72 72)⟩,⟨⟨Z1031,Z5345,Z1031,Z1031⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5837 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2973,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4482 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1133 88),(R (R Z5391 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2184 u108 108),Z5868,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u59 Z3005 59)⟩,⟨⟨Z194,(R (R Z4647 u39 39) u103 103),Z194,Z194⟩,⟨Z1368,(R Z5532 u96 96),Z1368,Z1368⟩,⟨(R u113 Z2506 113),Z6987,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩,⟨⟨Z524,(R Z4823 u72 72),Z524,Z524⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,Z7554,Z2668,Z2668⟩,Z3763⟩,⟨⟨Z933,(R (R Z5227 u39 39) u103 103),Z933,Z933⟩,⟨(R u109 Z1905 109),(R (R Z5766 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2817,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z2817,Z2817⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4526 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1180 88),Z5426,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z2303 45),Z6776,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z263,Z4702,Z263,Z263⟩,⟨Z1415,Z5554,Z1415,Z1415⟩,⟨(R u49 Z2523 49),Z7101,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R u76 Z548 76),(R Z4847 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1756,Z5690,Z1756,Z1756⟩,⟨(R u49 Z2693 49),Z7689,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3829⟩,⟨⟨Z980,(R (R Z5269 u39 39) u103 103),Z980,Z980⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,(R (R Z2866 u24 24) u64 64),Z4264⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4776 u39 39) u72 72) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1454,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1454,Z1454⟩,⟨(R u113 Z2557 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩,⟨⟨Z724,(R (R (R Z4868 u39 39) u72 72) u103 103),Z724,Z724⟩,⟨Z1815,(R Z5724 u96 96),Z1815,Z1815⟩,⟨Z2758,(R (R Z7734 u44 44) u108 108),Z2758,Z2758⟩,Z3882⟩,⟨⟨(R Z1010 u24 24),Z5305,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2045,(R (R Z5825 u39 39) u103 103),Z2045,Z2045⟩,(R u113 Z2928 113),Z4352⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4627 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1329 u30 30),Z5489,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2409 109),Z6871,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩,⟨⟨(R u65 Z446 65),(R Z4801 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5628 u39 39) u103 103),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2626 u123 123),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4901 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1848,(R Z5745 u96 96),Z1848,Z1848⟩,⟨Z2779,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2779,Z2779⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z1042,Z5354,Z1042,Z1042⟩,⟨(R u109 Z2110 109),Z5845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2979,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1137 88),(R (R Z5395 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2188 u108 108),Z6717,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u59 Z3012 59)⟩,⟨⟨(R u65 Z221 65),Z4656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u59 Z1380 59),(R Z5537 u96 96),(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u113 Z2510 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩,⟨⟨(R Z533 u12 12),(R (R Z4827 u72 72) u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5675,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2672,Z7585,Z2672,Z2672⟩,Z3773⟩,⟨⟨Z944,(R Z5247 u96 96),Z944,Z944⟩,⟨Z1927,Z5774,Z1927,Z1927⟩,Z2828,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4538 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5438,Z1193,Z1193⟩,⟨(R u109 Z2315 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨Z283,Z4722,Z283,Z283⟩,⟨Z1422,(R (R Z5560 u39 39) u103 103),Z1422,Z1422⟩,⟨(R u49 Z2528 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4852 u72 72) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨(R u113 Z2726 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩,⟨⟨Z988,Z5279,Z988,Z988⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,(R u88 Z2873 88),Z4286⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4606,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z5474,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2357 109),Z6845,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4784 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R Z5606 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u59 (R u49 Z2586 49) 59),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u59 (R u49 Z2586 49) 59),(R u59 (R u49 Z2586 49) 59)⟩,Z3615⟩,⟨⟨(R u80 Z755 80),(R Z4874 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1821,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1821,Z1821⟩,⟨Z2764,(R (R Z7747 u64 64) u128 128),Z2764,Z2764⟩,Z3947⟩,⟨⟨Z1019,Z5310,Z1019,Z1019⟩,⟨Z2049,(R (R Z5829 u39 39) u103 103),Z2049,Z2049⟩,Z2952,Z4366⟩⟩,⟨⟨⟨Z154,(R (R Z4631 u39 39) u103 103),Z154,Z154⟩,⟨Z1342,Z5500,Z1342,Z1342⟩,⟨(R u109 Z2421 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u14 Z465 14),(R Z4806 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1593 93),Z5633,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2645,Z7495,Z2645,Z2645⟩,Z3715⟩,⟨⟨Z900,(R Z5197 u96 96),Z900,Z900⟩,⟨Z1856,(R Z5750 u96 96),Z1856,Z1856⟩,⟨Z2783,(R (R Z7797 u44 44) u108 108),Z2783,Z2783⟩,(R Z4027 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5365 u39 39) u96 96) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),Z5849,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2986,(R (R Z4439 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z5401,Z1160,Z1160⟩,⟨(R Z2211 u44 44),Z6725,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u59 Z3023 59)⟩,⟨⟨(R Z244 u77 77),Z4666,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1407,(R Z5541 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2514 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨(R u76 Z539 76),(R Z4831 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1736,(R (R Z5680 u39 39) u103 103),Z1736,Z1736⟩,⟨Z2676,(R (R Z7604 u64 64) u128 128),Z2676,Z2676⟩,Z3811⟩,⟨⟨Z955,Z5256,Z955,Z955⟩,⟨Z1936,Z5788,Z1936,Z1936⟩,(R Z2837 u103 103),Z4226⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4558 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1234 88),Z5449,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6807,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3202⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4730,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1437 u12 12),(R (R Z5564 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2549 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4858 u72 72) u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1791 u39 39),Z5707,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2742,(R (R Z7711 u64 64) u128 128),Z2742,Z2742⟩,Z3874⟩,⟨⟨Z993,(R (R Z5286 u39 39) u103 103),Z993,Z993⟩,⟨Z1974,(R (R Z5817 u39 39) u103 103),Z1974,Z1974⟩,(R u88 Z2882 88),Z4318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,Z5480,Z1309,Z1309⟩,⟨(R u109 Z2363 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨Z354,(R Z4790 u72 72),Z354,Z354⟩,⟨(R u93 Z1486 93),Z5612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u59 (R u49 Z2590 49) 59),(R (R Z7346 u44 44) u108 108),(R u59 (R u49 Z2590 49) 59),(R u59 (R u49 Z2590 49) 59)⟩,Z3620⟩,⟨⟨Z830,(R (R (R Z4878 u39 39) u72 72) u103 103),Z830,Z830⟩,⟨Z1828,(R Z5733 u96 96),Z1828,Z1828⟩,⟨Z2771,(R (R Z7758 u64 64) u128 128),Z2771,Z2771⟩,(R Z4002 u72 72)⟩,⟨⟨Z1025,Z5322,Z1025,Z1025⟩,⟨Z2070,(R (R Z5833 u39 39) u103 103),Z2070,Z2070⟩,Z2961,(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4636 u39 39) u103 103),Z164,Z164⟩,⟨Z1354,Z5505,Z1354,Z1354⟩,⟨(R (R Z2459 u16 16) u64 64),Z6906,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R Z483 u12 12),(R Z4814 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5643,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨Z2652,Z7519,Z2652,Z2652⟩,Z3735⟩,⟨⟨Z920,Z5207,Z920,Z920⟩,⟨(R Z1865 u108 108),Z5754,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2789,(R (R Z7811 u64 64) u128 128),Z2789,Z2789⟩,(R Z4038 u72 72)⟩,⟨⟨Z1095,Z5378,Z1095,Z1095⟩,⟨Z2156,Z5855,Z2156,Z2156⟩,Z2990,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4466,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5388,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2179,Z5865,Z2179,Z2179⟩,Z2996⟩,⟨⟨(R u76 Z182 76),(R (R Z4643 u39 39) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1359,(R Z5521 u96 96),Z1359,Z1359⟩,⟨(R (R Z2482 u108 108) u128 128),Z6956,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3427⟩,⟨⟨(R u76 Z501 76),(R Z4819 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R (R Z7539 u44 44) u108 108),Z2665,Z2665⟩,Z3758⟩,⟨⟨Z930,Z5219,Z930,Z930⟩,⟨(R Z1870 u108 108),(R (R Z5763 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2805,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2805,Z2805⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z5411,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6742,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3093⟩,⟨⟨(R u14 Z258 14),Z4688,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1412 u123 123),Z5549,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u113 Z2519 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1752,(R (R Z5685 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2682 49),Z7620,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩,⟨⟨Z967,(R Z5265 u96 96),Z967,Z967⟩,⟨Z1948,(R (R Z5793 u39 39) u103 103),Z1948,Z1948⟩,(R Z2863 u24 24),Z4252⟩⟩,⟨⟨⟨Z88,(R (R Z4590 u39 39) u103 103),Z88,Z88⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R Z5462 u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3209 u125 125)⟩,⟨⟨Z308,(R Z4771 u72 72),Z308,Z308⟩,⟨Z1448,Z5580,Z1448,Z1448⟩,⟨(R u113 Z2554 113),Z7216,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4864 u72 72),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1812 u103 103),(R Z5721 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2751,(R (R Z7722 u64 64) u128 128),Z2751,Z2751⟩,Z3879⟩,⟨⟨Z1004,(R (R Z5291 u39 39) u103 103),Z1004,Z1004⟩,⟨Z2042,(R (R Z5822 u39 39) u103 103),Z2042,Z2042⟩,(R u59 (R u49 Z2908 49) 59),Z4342⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4624 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R (R Z5485 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u45 Z2394 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3331⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4798 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1531 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2613 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1840 u44 44),(R Z5740 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2776,(R (R Z7775 u64 64) u128 128),Z2776,Z2776⟩,(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1033 88),Z5347,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5842,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2975,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4483 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1134 88),(R (R Z5392 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2185 u108 108),Z5869,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u59 Z3006 59)⟩,⟨⟨(R u1 Z195 1),(R (R Z4648 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u59 Z1369 59),(R Z5533 u96 96),(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨(R u113 Z2507 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩,⟨⟨Z525,(R Z4824 u72 72),Z525,Z525⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R (R Z7565 u64 64) u128 128),Z2669,Z2669⟩,Z3764⟩,⟨⟨Z934,Z5237,Z934,Z934⟩,⟨(R u109 Z1906 109),(R (R Z5767 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2818,Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4528 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1181 88),Z5434,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6793,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u14 Z265 14),Z4705,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1417,Z5555,Z1417,Z1417⟩,⟨(R u49 Z2525 49),Z7120,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨Z557,(R Z4848 u72 72),Z557,Z557⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨(R u113 Z2708 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩,⟨⟨Z983,Z5270,Z983,Z983⟩,⟨Z1963,Z5806,Z1963,Z1963⟩,Z2867,Z4266⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4597,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,Z5470,Z1278,Z1278⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6836,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z326 u39 39),(R Z4777 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u76 Z1455 76),(R Z5601 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2558 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z4869 u72 72),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R Z1817 u103 103),(R (R (R Z5725 u39 39) u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2760,Z7738,Z2760,Z2760⟩,Z3885⟩,⟨⟨(R Z1011 u24 24),Z5306,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2046,(R (R Z5826 u39 39) u103 103),Z2046,Z2046⟩,(R (R Z2942 u123 123) u125 125),Z4354⟩⟩,⟨⟨⟨Z139,(R (R Z4628 u39 39) u103 103),Z139,Z139⟩,⟨(R Z1330 u30 30),Z5491,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2411 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3351⟩,⟨⟨(R u65 Z447 65),(R (R Z4802 u72 72) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1590 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R (R Z7396 u64 64) u128 128),Z2628,Z2628⟩,Z3672⟩,⟨⟨Z883,(R Z4902 u72 72),Z883,Z883⟩,⟨Z1850,(R Z5746 u96 96),Z1850,Z1850⟩,⟨Z2780,(R (R Z7790 u64 64) u128 128),Z2780,Z2780⟩,(R Z4022 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2983,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4494,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z5396 u39 39) u103 103),Z1140,Z1140⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,(R u59 Z3016 59)⟩,⟨⟨(R u65 Z227 65),Z4660,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,(R Z5538 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2511 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨(R Z535 u12 12),(R Z4828 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1712,Z5676,Z1712,Z1712⟩,⟨Z2673,(R (R Z7587 u64 64) u128 128),Z2673,Z2673⟩,Z3774⟩,⟨⟨Z945,(R (R Z5250 u39 39) u103 103),Z945,Z945⟩,⟨Z1930,Z5775,Z1930,Z1930⟩,Z2831,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4546 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z5440,Z1200,Z1200⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R (R Z3181 u30 30) u61 61) u64 64)⟩,⟨⟨Z292,Z4723,Z292,Z292⟩,⟨Z1424,(R (R Z5561 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u49 Z2529 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3524⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4855 u72 72) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1763,Z5701,Z1763,Z1763⟩,⟨(R Z2731 u125 125),(R (R Z7704 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3866⟩,⟨⟨Z989,Z5281,Z989,Z989⟩,⟨Z1971,Z5813,Z1971,Z1971⟩,(R u88 Z2876 88),Z4292⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4608,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5476,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2358 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4786 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R Z5607 u96 96),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u49 Z2587 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩,⟨⟨(R Z776 u77 77),(R Z4875 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1822,(R (R (R Z5729 u39 39) u96 96) u103 103),Z1822,Z1822⟩,⟨Z2768,(R (R Z7748 u44 44) u108 108),Z2768,Z2768⟩,Z3963⟩,⟨⟨(R u88 Z1020 88),Z5311,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2050,(R (R Z5830 u39 39) u103 103),Z2050,Z2050⟩,Z2953,Z4368⟩⟩,⟨⟨⟨Z160,(R (R Z4632 u39 39) u103 103),Z160,Z160⟩,⟨Z1347,Z5501,Z1347,Z1347⟩,⟨(R u109 Z2424 109),Z6890,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3372⟩,⟨⟨(R u14 Z466 14),(R Z4810 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1594 93),Z5635,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2646,Z7498,Z2646,Z2646⟩,Z3718⟩,⟨⟨Z901,Z5198,Z901,Z901⟩,⟨Z1857,(R Z5751 u96 96),Z1857,Z1857⟩,⟨Z2784,(R (R Z7800 u44 44) u108 108),Z2784,Z2784⟩,(R Z4030 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R Z5368 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2133,Z5851,Z2133,Z2133⟩,Z2987,(R (R Z4440 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,Z5402,Z1161,Z1161⟩,⟨Z2230,(R (R Z6730 u64 64) u128 128),Z2230,Z2230⟩,Z3052⟩,⟨⟨Z247,Z4670,Z247,Z247⟩,⟨(R Z1408 u123 123),Z5542,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨(R u76 Z541 76),(R Z4835 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1737,(R (R Z5681 u39 39) u103 103),Z1737,Z1737⟩,⟨Z2677,Z7606,Z2677,Z2677⟩,Z3813⟩,⟨⟨Z957,(R Z5258 u96 96),Z957,Z957⟩,⟨Z1937,(R (R Z5789 u39 39) u103 103),Z1937,Z1937⟩,(R Z2838 u103 103),Z4230⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4559 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1240 88),(R Z5455 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2329,Z6810,Z2329,Z2329⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4732,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1441,(R (R Z5565 u39 39) u103 103),Z1441,Z1441⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4859 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1799,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1799,Z1799⟩,⟨Z2745,(R (R Z7712 u44 44) u108 108),Z2745,Z2745⟩,Z3875⟩,⟨⟨Z997,(R (R Z5287 u39 39) u103 103),Z997,Z997⟩,⟨Z1975,(R (R Z5818 u39 39) u103 103),Z1975,Z1975⟩,(R u88 Z2885 88),Z4322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z5481 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2382,(R (R Z6856 u44 44) u108 108),Z2382,Z2382⟩,Z3321⟩,⟨⟨Z357,(R (R (R Z4791 u39 39) u72 72) u103 103),Z357,Z357⟩,⟨(R u93 Z1489 93),Z5613,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2591 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R Z5735 u96 96),Z1830,Z1830⟩,⟨Z2772,(R (R Z7762 u64 64) u128 128),Z2772,Z2772⟩,(R Z4003 u72 72)⟩,⟨⟨(R u88 Z1026 88),Z5340,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2073,(R (R Z5834 u39 39) u103 103),Z2073,Z2073⟩,Z2962,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4638 u39 39) u103 103),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1355,Z5507,Z1355,Z1355⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6911,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3393⟩,⟨⟨(R u76 Z488 76),(R (R Z4815 u72 72) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5644,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2659,(R (R Z7521 u64 64) u128 128),Z2659,Z2659⟩,Z3738⟩,⟨⟨Z923,Z5212,Z923,Z923⟩,⟨(R Z1866 u108 108),Z5756,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2792,(R (R Z7814 u64 64) u128 128),Z2792,Z2792⟩,(R Z4039 u72 72)⟩,⟨⟨Z1105,(R (R Z5382 u39 39) u103 103),Z1105,Z1105⟩,⟨(R Z2157 u44 44),Z5856,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2991,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4470 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1122 88),Z5389,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2182,Z5866,Z2182,Z2182⟩,Z2997⟩,⟨⟨(R u76 Z187 76),(R (R Z4644 u39 39) u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1360,(R (R Z5524 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u49 Z2491 49),Z6982,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3428⟩,⟨⟨(R Z510 u78 78),(R Z4820 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5656 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,(R (R Z7546 u44 44) u108 108),Z2666,Z2666⟩,Z3759⟩,⟨⟨Z931,Z5221,Z931,Z931⟩,⟨Z1871,(R (R Z5764 u39 39) u103 103),Z1871,Z1871⟩,⟨(R Z2810 u39 39),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1175 88),Z5415,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z6757 u44 44) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u14 Z261 14),Z4692,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1413,(R (R Z5551 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u113 Z2521 113),Z7082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩,⟨⟨(R u76 Z546 76),(R Z4842 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1753,(R (R Z5686 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2687 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3824⟩,⟨⟨Z971,(R Z5267 u96 96),Z971,Z971⟩,⟨Z1951,(R (R Z5794 u39 39) u103 103),Z1951,Z1951⟩,(R (R Z2864 u24 24) u64 64),Z4254⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4591 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z5463 u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u45 Z2335 45),Z6830,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z314,(R Z4772 u72 72),Z314,Z314⟩,⟨(R u76 Z1449 76),(R (R Z5590 u39 39) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2555 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3581⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4865 u72 72),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1813 u103 103),(R Z5722 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2754,(R (R Z7729 u64 64) u128 128),Z2754,Z2754⟩,Z3880⟩,⟨⟨Z1005,Z5293,Z1005,Z1005⟩,⟨Z2043,(R (R Z5823 u39 39) u103 103),Z2043,Z2043⟩,(R u49 Z2913 49),Z4346⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4625 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R Z5486 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u45 Z2395 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3335⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4799 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2614 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1845,(R Z5743 u96 96),Z1845,Z1845⟩,⟨Z2777,(R (R Z7776 u44 44) u108 108),Z2777,Z2777⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1034 88),Z5349,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,Z2976,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4484 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1135 88),(R (R Z5393 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2186 u108 108),Z5872,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u59 Z3009 59)⟩,⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u59 Z1370 59),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨(R u113 Z2508 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩,⟨⟨Z530,(R Z4825 u72 72),Z530,Z530⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,(R (R Z7581 u44 44) u108 108),Z2670,Z2670⟩,Z3765⟩,⟨⟨Z936,(R (R Z5239 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1920 u103 103),Z5769,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2820,Z4202⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4530 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1184 88),(R (R Z5435 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2313 109),Z6795,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u14 Z267 14),Z4710,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1418,Z5556,Z1418,Z1418⟩,⟨(R u49 Z2526 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3512⟩,⟨⟨Z564,(R (R Z4850 u72 72) u96 96),Z564,Z564⟩,⟨Z1760,Z5698,Z1760,Z1760⟩,⟨(R u113 Z2713 113),Z7692,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩,⟨⟨Z985,Z5275,Z985,Z985⟩,⟨Z1966,Z5807,Z1966,Z1966⟩,(R u88 Z2870 88),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z5472,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6838 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z340,(R Z4781 u72 72),Z340,Z340⟩,⟨(R u76 Z1459 76),(R Z5603 u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨Z2575,(R (R Z7272 u44 44) u108 108),Z2575,Z2575⟩,Z3613⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z4871 u72 72),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1818,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1818,Z1818⟩,⟨Z2762,(R (R Z7741 u44 44) u108 108),Z2762,Z2762⟩,Z3886⟩,⟨⟨(R Z1014 u24 24),Z5308,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2047,(R (R Z5827 u39 39) u103 103),Z2047,Z2047⟩,Z2946,Z4358⟩⟩,⟨⟨⟨Z141,(R (R Z4629 u39 39) u103 103),Z141,Z141⟩,⟨(R Z1332 u30 30),Z5494,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2412 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3352⟩,⟨⟨(R Z455 u77 77),(R Z4803 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1591 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2635,Z7490,Z2635,Z2635⟩,Z3675⟩,⟨⟨Z894,(R Z4903 u72 72),Z894,Z894⟩,⟨Z1851,(R Z5748 u96 96),Z1851,Z1851⟩,⟨Z2781,(R (R Z7793 u64 64) u128 128),Z2781,Z2781⟩,(R Z4024 u72 72)⟩,⟨⟨Z1065,Z5356,Z1065,Z1065⟩,⟨(R u109 Z2116 109),Z5847,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2984,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5398,Z1146,Z1146⟩,⟨(R u59 Z2205 59),Z6720,(R u59 Z2205 59),(R u59 Z2205 59)⟩,(R u59 Z3018 59)⟩,⟨⟨(R u65 Z233 65),Z4662,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R Z5539 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2512 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨(R Z536 u12 12),(R Z4829 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1723,Z5677,Z1723,Z1723⟩,⟨Z2674,(R (R Z7590 u44 44) u108 108),Z2674,Z2674⟩,Z3800⟩,⟨⟨Z953,Z5254,Z953,Z953⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,(R Z2834 u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4550 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),Z5442,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2319 109),Z6803,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4724,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1426,(R (R Z5562 u39 39) u103 103),Z1426,Z1426⟩,⟨(R u49 Z2531 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3525⟩,⟨⟨(R u76 Z599 76),(R (R Z4856 u72 72) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨Z2734,(R (R Z7705 u44 44) u108 108),Z2734,Z2734⟩,Z3868⟩,⟨⟨Z991,Z5284,Z991,Z991⟩,⟨Z1972,Z5815,Z1972,Z1972⟩,Z2878,Z4306⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4611,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z5477,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2360 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4787 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z5608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2588 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1824,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1824,Z1824⟩,⟨Z2769,(R (R Z7751 u44 44) u108 108),Z2769,Z2769⟩,(R Z3982 u72 72)⟩,⟨⟨(R u88 Z1021 88),Z5312,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2067,(R (R Z5831 u39 39) u103 103),Z2067,Z2067⟩,Z2958,Z4370⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4633 u39 39) u103 103),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1348,Z5502,Z1348,Z1348⟩,⟨Z2435,(R (R Z6894 u44 44) u108 108),Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u14 Z476 14),(R Z4811 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1595 93),Z5638,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2647,(R (R Z7500 u64 64) u128 128),Z2647,Z2647⟩,Z3724⟩,⟨⟨Z906,(R (R Z5200 u39 39) u103 103),Z906,Z906⟩,⟨Z1860,(R Z5752 u96 96),Z1860,Z1860⟩,⟨Z2786,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2786,Z2786⟩,(R Z4032 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5373,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,Z5853,Z2136,Z2136⟩,Z2988,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4507,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨(R (R Z2236 u108 108) u123 123),Z6734,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,(R u59 Z3054 59)⟩,⟨⟨(R u14 Z249 14),Z4678,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1409 u123 123),(R (R Z5543 u39 39) u103 103),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u113 Z2516 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨(R u76 Z542 76),(R Z4836 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1749,(R (R Z5682 u39 39) u103 103),Z1749,Z1749⟩,⟨Z2678,(R (R Z7611 u64 64) u128 128),Z2678,Z2678⟩,Z3816⟩,⟨⟨Z959,(R Z5259 u96 96),Z959,Z959⟩,⟨Z1940,(R (R Z5790 u39 39) u103 103),Z1940,Z1940⟩,Z2840,Z4241⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4560 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R (R Z5456 u39 39) u96 96) u103 103),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u45 Z2330 45),(R (R Z6811 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z300,(R Z4768 u72 72),Z300,Z300⟩,⟨(R u76 Z1442 76),Z5567,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2551 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4860 u39 39) u72 72) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1800,(R Z5712 u96 96),Z1800,Z1800⟩,⟨Z2748,(R (R Z7715 u44 44) u108 108),Z2748,Z2748⟩,Z3876⟩,⟨⟨Z998,(R (R Z5288 u39 39) u103 103),Z998,Z998⟩,⟨Z1976,(R (R Z5819 u39 39) u103 103),Z1976,Z1976⟩,(R Z2887 u128 128),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z5482 u39 39) u103 103),Z1317,Z1317⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3323⟩,⟨⟨Z360,(R Z4792 u72 72),Z360,Z360⟩,⟨(R u93 Z1490 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2602 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,(R Z5736 u96 96),Z1831,Z1831⟩,⟨Z2773,(R (R Z7767 u64 64) u128 128),Z2773,Z2773⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u88 Z1027 88),(R Z5341 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5835 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2964,(R (R Z4391 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4639 u39 39) u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1356,Z5508,Z1356,Z1356⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6925 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3395⟩,⟨⟨(R u76 Z489 76),(R Z4816 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5645,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2660,(R (R Z7530 u64 64) u128 128),Z2660,Z2660⟩,Z3739⟩,⟨⟨Z924,(R (R Z5214 u39 39) u103 103),Z924,Z924⟩,⟨Z1867,Z5759,Z1867,Z1867⟩,⟨Z2794,(R (R Z7816 u64 64) u128 128),Z2794,Z2794⟩,(R Z4040 u72 72)⟩,⟨⟨Z1114,Z5383,Z1114,Z1114⟩,⟨(R Z2159 u44 44),Z5861,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2993,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23342 ok23342)
