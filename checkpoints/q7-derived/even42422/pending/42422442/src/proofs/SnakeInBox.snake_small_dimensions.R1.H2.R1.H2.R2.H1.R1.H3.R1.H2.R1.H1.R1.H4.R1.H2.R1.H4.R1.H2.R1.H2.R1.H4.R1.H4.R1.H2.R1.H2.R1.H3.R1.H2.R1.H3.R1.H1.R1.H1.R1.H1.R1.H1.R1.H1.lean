import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 15838961772) (lf 57349)) (node (lf 125905424130181) (lf 1135023667417153620) (lf 125905424130181) (lf 125905424130181)) (node (lf 5167996939) (lf 954849988058923038) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598604) (lf 9298276011418640646208) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1188989884648439812) (lf 3441023) (lf 127552879132686) (lf 1188989884648439812)) (node (lf 129753983254668) (lf 136350717313144) (lf 129753983254668) (lf 129753983254668)) (node (lf 8929188018558074372242) (lf 13691584588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260727) (lf 1130494775062216712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96217938911371) (lf 1144021518340046878) (lf 2097220) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 138548129792078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604055) (lf 9372062976718496792620) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 698140415546802196) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 963869282075697204) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 9150503880653881835548) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 12080234548) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 1098969578946330662) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1108013062084804712) (lf 1597575)) (node (lf 100616656707719) (lf 16912449603) (lf 100616656707719) (lf 100616656707719)) (node (lf 12248998395249496195084) (lf 9298275992726942973982) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139654017630382) (lf 138551887888456) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7379454313395251101828) (lf 100065222246435) (lf 1153035863883120662) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 864786795630952494) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 16912810108) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421687) (lf 1098953084124430344) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026940557) (lf 123158389915744) (lf 17181573200) (lf 14026940557)) (node (lf 66524279136309) (lf 6420178592157042720796) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623114832) (lf 9150449847353957941294) (lf 23623114832) (lf 23623114832)) (node (lf 141304359002305) (lf 738675561106538518) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 92369580572702) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 9371810780636921724982) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 138004682096696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 1153012773199069192) (lf 9463472261)) (node (lf 127554691580068) (lf 85771571281948) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028197556295) (lf 900815594260594734) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329300533) (lf 1117015860944044110) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 136352529252472) (lf 140748628983846) (lf 42334217805837)) (node (lf 12282388627) (lf 1116991673299042356) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844098957338) (lf 7822239236948668891180) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 66528306077753) (lf 10403020812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645083369476) (lf 954857684640038947) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 1134999475544096796) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 9298113871936450363438) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 140747891458070) (lf 3219847) (lf 3219847))) (node (node (lf 1302685) (lf 1144019866924613667) (lf 1302685) (lf 1302685)) (node (lf 118210990497927) (lf 8264925058224903012382) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899561) (lf 138550679928886) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 130852286480452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3211639) (lf 90169349013516) (lf 4765048839)) (node (lf 3020251173) (lf 10604380190) (lf 3020251173) (lf 3020251173)) (node (lf 123709085524113) (lf 1008906383364194358) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 136354475212896) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6346382602072256233604) (lf 1135014318951071772) (lf 140751447654456) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 12886081600) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7822338316140471222316) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 1130494775464869902) (lf 1007723) (lf 1007723))) (node (node (lf 30238650327059) (lf 107214061289518) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009373) (lf 7084369465202851627036) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 7527136372163099492404) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1107975678689460260) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 112161125417036) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 8264961087021922041886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1135012667535769664) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3277139) (lf 16375832692) (lf 548871)) (node (lf 8412526040113757855906) (lf 1117010363385823299) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 1134993975838097438) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 112163608428616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11342520455) (lf 107213926793251) (lf 9932668948) (lf 11342520455)) (node (lf 7449468971) (lf 810742500590780460) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 138549740404814) (lf 64327135043605) (lf 64327135043605)) (node (lf 113039213253971786519593014) (lf 891787501265010696) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 783705509597364358) (lf 107214062026798) (lf 8560226107782356140102) (lf 783705509597364358)) (node (lf 135801968418983) (lf 1135023663994601556) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 7084369475098456277038) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 85222083723284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 1135014320561684532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 116558702215196) (lf 17114325175) (lf 17114325175)) (node (lf 7047274567) (lf 9150593965840568942644) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 140748629696550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 1108015261108060268) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 17047249022) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960662733) (lf 819749701456150572) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577896691) (lf 13690847308) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 109964250185800) (lf 11006410788) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 954858788178526254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 6715398563727063498796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310192311) (lf 698136016963354636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3422724115) (lf 136350717116483) (lf 1153056758496673872) (lf 3422724115)) (node (lf 1405189058262908980) (lf 7895918118056491204636) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 141302345474257) (lf 900815588220796974) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224751841) (lf 85222218039318) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10478020865789331144716) (lf 1144021519950659638) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 1144006674933071902) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9371846809433940754486) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 17181139000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 140746615717896) (lf 11074117765)) (node (lf 127554691563656) (lf 1134992877669023772) (lf 127554691563656) (lf 127554691563656)) (node (lf 100948774286038799349235726) (lf 1008901985317683246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 17046683726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95117487743115) (lf 878288799225069596) (lf 129753513033766) (lf 95117487743115)) (node (lf 1482805) (lf 900819990696493110) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 9371765739143089799212) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1062934733606715404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283283) (lf 1135001672419213347) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 7527046286976412385308) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 9150593962542034059310) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 90170355908644) (lf 3326211) (lf 3326211))) (node (node (lf 12953313425) (lf 109956397858851) (lf 12953313425) (lf 12953313425)) (node (lf 1035937878814244998) (lf 7527082316872943042590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425576) (lf 900825483825446976) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178809) (lf 135250333057092) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 114358605185036) (lf 13355786375)) (node (lf 3020201997) (lf 94569275457580) (lf 3020201997) (lf 3020201997)) (node (lf 123159329734800) (lf 1144014372185554998) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298276040563618513108) (lf 139654620758136) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7527046286980775231620) (lf 878296495940796446) (lf 936857579513495620) (lf 7527046286980775231620)) (node (lf 99517749035156) (lf 109960827093064) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980353237) (lf 11543363628) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 891797947900542990) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 11677491246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 9150404801462079504412) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 105565196386356) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 91269867536422) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 9371765731446508404766) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429645) (lf 9298113881832055013440) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342661) (lf 140750777180230) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 16846340214) (lf 1106053)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 117658348077086) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 13422411848) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 110510650499205) (lf 11275624592) (lf 6125057705276382412822) (lf 110510650499205)) (node (lf 61026049810447) (lf 94567664304172) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283858) (lf 1144030864859971668) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775538359) (lf 9127813128) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 79724190736521) (lf 100066832965686) (lf 134153707094086) (lf 79724190736521)) (node (lf 135801968320663) (lf 16644178040) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 7896026214343152943150) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 936833944576983060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10067542152) (lf 900819985864613942) (lf 10067542152) (lf 10067542152)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 139650057355316) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 138001997414456) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 1130538762373087342) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 711654512695427100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697804) (lf 94569274916908) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16309182643) (lf 123158993305676) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 116561319952468) (lf 127554355527716) (lf 11476787339)) (node (lf 20401471532) (lf 1135002773273673774) (lf 20401471532) (lf 20401471532)) (node (lf 135804116066455) (lf 7084360466799689891884) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968232630) (lf 738675560435449868) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14161436819) (lf 783720904101576748) (lf 134156257230956) (lf 14161436819)) (node (lf 499739) (lf 9371657643955939688476) (lf 499739) (lf 499739)) (node (lf 1153045214564942032) (lf 9298077843139431333934) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124410560) (lf 16845553686) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1302559) (lf 963875879145439267) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 774706002561171486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 12214452278) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3244331) (lf 114359611818052) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 8560226073697495678984) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 783713206245113886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 918833291304992820) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576181) (lf 138552693194836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835723) (lf 878297595318222876) (lf 17181229094) (lf 112711552835723)) (node (lf 31339638464533) (lf 12214992950) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 7896071249239915102252) (lf 2056415) (lf 2056415)) (node (lf 140754200477940) (lf 1098963530625744908) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12147925125) (lf 864786790262095907) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372394033306) (lf 9150359765465805717532) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1892515) (lf 9298276001523035996206) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 11006861348) (lf 3482023) (lf 3482023))) (node (node (lf 1843357) (lf 963880284506996808) (lf 1843357) (lf 1843357)) (node (lf 44535120453701) (lf 8264952079822667284510) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020815994978472) (lf 9371846814931498893376) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391803) (lf 936857584546742342) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 90169483231246) (lf 11208417415)) (node (lf 59926403915789) (lf 105564391735360) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 918844286421270600) (lf 5839167571) (lf 5839167571)) (node (lf 9298262528114529304756) (lf 138004547862555) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43432789794827) (lf 107212987547678) (lf 1044949469739221060) (lf 43432789794827)) (node (lf 134152566636692) (lf 112159850348620) (lf 134152566636692) (lf 134152566636692)) (node (lf 16980353181) (lf 117659287601196) (lf 16980353181) (lf 16980353181)) (node (lf 1711436586065690684) (lf 16845488142) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10671546503) (lf 1144021519413788718) (lf 10671546503) (lf 10671546503)) (node (lf 4228309039) (lf 7822284264148849655836) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 7527172400960118521908) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 936839992360697894) (lf 3326223) (lf 3326223))) (node (node (lf 10773348927599370608674) (lf 136352529055822) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 114362699792520) (lf 7896071241543333707806) (lf 114362699792520) (lf 114362699792520)) (node (lf 13429720636300764741676) (lf 9298122889031309770816) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342663) (lf 1044949473161969744) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1062977065811017832) (lf 1597573)) (node (lf 10847144912192639614982) (lf 15033983072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 9371954882630858309662) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 9150548940839411433544) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11342585993) (lf 107213927612460) (lf 8560027923010472411158) (lf 11342585993)) (node (lf 131403384971407) (lf 1135001673762045996) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 15033761888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440087) (lf 1130531058946473992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 114908697059465) (lf 112163273637964) (lf 129756331606096) (lf 114908697059465)) (node (lf 1107986125593821334) (lf 1144050654458658936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818512) (lf 9371765740242601426990) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099197104318) (lf 1071941933398343700) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286299) (lf 963870381587324982) (lf 1286299) (lf 1286299)) (node (lf 1597507) (lf 9372080982320913285148) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 8265006136212335362102) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 2056248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 140753998405750) (lf 4630618117)) (node (lf 128104447402149) (lf 810733704497758236) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806795) (lf 1116987276863143980) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329415221) (lf 1008923970718318670) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 24740957888523) (lf 1335440) (lf 135250937036836) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 918833289694380084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108003719927611542) (lf 98967589650476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 85221546950668) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 17181818990) (lf 46731190509587)) (node (lf 1007679) (lf 918826693429919772) (lf 1007679) (lf 1007679)) (node (lf 827427) (lf 1008901980485697582) (lf 827427) (lf 827427)) (node (lf 1157563659344150720) (lf 1130534358420930582) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98530627489893313900199942) (lf 9150359766565317345310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 123157516910646) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244337) (lf 127553751547972) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 134149546344456) (lf 1543626759)) (node (lf 11745452171) (lf 900806796556959774) (lf 11745452171) (lf 11745452171)) (node (lf 1513254010252525640) (lf 1144013272673927220) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104933028021) (lf 9371954913417183887446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049477) (lf 954870333855924252) (lf 17180426296) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 900825488254632000) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728667) (lf 9371810775139363586092) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 698140415144149006) (lf 2056315) (lf 2056315))) (node (node (lf 117110136348821) (lf 900827139535339566) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 100067638165556) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1130533259848810532) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880251736208) (lf 1117002671837872200) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120453641) (lf 9371756724247253647390) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 9150503900445091135552) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1130531063107223622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3539325) (lf 140747018371086) (lf 1122313)) (node (lf 95119165653132) (lf 116559508013140) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916691) (lf 13423149128) (lf 14295916691) (lf 14295916691)) (node (lf 69827109511255) (lf 1130480481410842632) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 15838576708) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1144026465202847820) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338127) (lf 123156845821996) (lf 6510338127) (lf 6510338127)) (node (lf 1153060609606975724) (lf 1130534357884059662) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642887) (lf 900818886352986164) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 9371810766343270563868) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 918833285265195060) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 1130531060959739942) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 963886881576763476) (lf 95119098552453) (lf 95119098552453)) (node (lf 127557309112456) (lf 9371810767442782191646) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127590605) (lf 9371954901322555981888) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391821) (lf 140751448268880) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 16846258284) (lf 90117)) (node (lf 99517413499013) (lf 1144030862041055299) (lf 99517413499013) (lf 99517413499013)) (node (lf 7181295691) (lf 963857187447881758) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413930598572) (lf 9372062987713613070400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 145140366778374) (lf 3473791) (lf 17181032462) (lf 145140366778374)) (node (lf 1433647) (lf 138549740568700) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1135019267558703180) (lf 1744981) (lf 1744981)) (node (lf 69826975162455) (lf 85221278515208) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 96217938911367) (lf 94569275613228) (lf 140753058463812) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 139647641436238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 9372080991117006307372) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 738675560972320788) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100615985488007) (lf 12080144436) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114341567) (lf 9371864809538799108124) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 9298113875234985246772) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1130537658029604902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1071986464089030764) (lf 1204363)) (node (lf 127005875314855) (lf 16913031292) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 9372080983420424912926) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144045712696983726) (lf 139651399532616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1006739467) (lf 100065222352950) (lf 17181098006) (lf 1006739467)) (node (lf 1071952929991475342) (lf 900815592649981998) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 17047027838) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 1107970729612066824) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14026940553) (lf 1376291) (lf 1153049061915164752) (lf 14026940553)) (node (lf 66524816023607) (lf 6715326497336932417564) (lf 66524816023607) (lf 66524816023607)) (node (lf 141302345490641) (lf 9298023799943902789678) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358969569) (lf 747682760361295894) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1279038238836817932) (lf 1116992771199623222) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 963862689837924382) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7896107283534492270646) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 138005084799032) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 9127264264) (lf 10000343173)) (node (lf 1044928033423917192) (lf 954848892573876252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 43435743043599) (lf 918829992770109486) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 1144037459110920270) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797121270128132100) (lf 139647641436227) (lf 108862791794726) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 1135006071808557108) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 100067101294636) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583224) (lf 16845471756) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10537312403) (lf 11544059948) (lf 10537312403) (lf 10537312403)) (node (lf 2056383) (lf 1144006674798854172) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 8265105211006091182126) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 747687708499165220) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 1144019866924638272) (lf 1302673) (lf 1302673)) (node (lf 127008023044231) (lf 95668115193886) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 139650191573046) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424565) (lf 138004682096708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9395699724) (lf 9597689991)) (node (lf 3020251149) (lf 1116979578671136798) (lf 3020251149) (lf 3020251149)) (node (lf 123159329734856) (lf 12215189558) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 138553498501216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7526974222789667537028) (lf 1144003926019784732) (lf 15838576696) (lf 7526974222789667537028)) (node (lf 134702322573477) (lf 1116998270368809024) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101305037) (lf 112161729380396) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 85221681070094) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 1008901980485435427) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107757) (lf 7527091322972686172188) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 7822284277342989189172) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 140748495478820) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 100066161770526) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 1144019866924728384) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 1098987171132375110) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 16375570548) (lf 286739)) (node (lf 8412490009117514285188) (lf 1117010368419266646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1144001175227056158) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 9298077857433082495048) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13490004103) (lf 1597475) (lf 108861583835156) (lf 13490004103)) (node (lf 3154436111) (lf 819749699845537836) (lf 3154436111) (lf 3154436111)) (node (lf 1531287650685304900) (lf 14228455508) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 113038991888536552793096246) (lf 1130512367248523272) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 783713206245908618) (lf 98967321337908) (lf 1153035867104346182) (lf 783713206245908618)) (node (lf 135801968418967) (lf 1144030863249358932) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321431) (lf 7379517380278345973806) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 137998641856532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1237141) (lf 1144013269854871604) (lf 1237141) (lf 1237141)) (node (lf 12819226783) (lf 9371900838335818137628) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 9371954894725486215220) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 10402431032) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490145) (lf 140753327317100) (lf 1089541)) (node (lf 127005338427527) (lf 1144050657881211000) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306155323533) (lf 864785697729937452) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 1135019264605536332) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 112159850332195) (lf 140748494766116) (lf 9597722763)) (node (lf 4362461229) (lf 963865987433283630) (lf 4362461229) (lf 4362461229)) (node (lf 12618104422856248672278) (lf 7527055302971760164908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 1130481581190922252) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3422740499) (lf 136352529449080) (lf 129757942218856) (lf 3422740499)) (node (lf 1405189058732695604) (lf 86871887822876) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15101305041) (lf 7822320302841473335342) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751809) (lf 891797948437413910) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10537312397) (lf 105558351282211) (lf 10537312397) (lf 10537312397)) (node (lf 46734143692805) (lf 6715389548831227346974) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 112162400469046) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 17181925432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 3154485291) (lf 1144000076923781148) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 11678318638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 123159530176596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112709673787531) (lf 92369916755996) (lf 130853024677926) (lf 112709673787531)) (node (lf 31339638579221) (lf 918834389206007862) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810587) (lf 7527136367765052981292) (lf 1810587) (lf 1810587)) (node (lf 141303956300009) (lf 1130533258238197772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312389) (lf 1144008871808172067) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 774704903049543708) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 136351119769646) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 891802896575283236) (lf 3350935) (lf 3350935))) (node (node (lf 15101075615) (lf 109964249645128) (lf 15101075615) (lf 15101075615)) (node (lf 8486466154191170060422) (lf 810734799580200990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 109964048269376) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211577) (lf 138005219033156) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1153035863212032012) (lf 10134610055)) (node (lf 7315234853) (lf 95668787085358) (lf 7315234853) (lf 7315234853)) (node (lf 123159329702032) (lf 900825489865244736) (lf 123159329702032) (lf 123159329702032)) (node (lf 9298276040563618513076) (lf 139654889193596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7527046286980976582788) (lf 878300893987373086) (lf 13288128580) (lf 7527046286980976582788)) (node (lf 134152566751396) (lf 13422952520) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832803997) (lf 1144008871808450604) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 1130512367651176462) (lf 2072701) (lf 2072701))) (node (node (lf 10671546515) (lf 13087653934) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 9297978754052024352796) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 9150449850652492824628) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 137999849914406) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 116561319460942) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 7527136360068471586846) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 9371900858127027437632) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 140754334302278) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 2097307) (lf 1138821)) (node (lf 10846928735012479320070) (lf 15033172003) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 9298122870339612098590) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1135017065582280776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11342520453) (lf 13087604880) (lf 738672806019235862) (lf 11342520453)) (node (lf 61026049777679) (lf 954857688666898476) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960574963860) (lf 14362673238) (lf 120960574963860) (lf 120960574963860)) (node (lf 140204444672231) (lf 16845438984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9731956877) (lf 109962438402120) (lf 135253218738246) (lf 9731956877)) (node (lf 855784546461073558) (lf 16912613500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587295) (lf 8264961095818015064110) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 10403086356) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 900827140072210486) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 136349911810076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 9372080995515052818484) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 114359611818040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 140753461534830) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 92369446895644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132620) (lf 954857690277511212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 136353133035596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 117660831580246) (lf 129753378816036) (lf 13624270987)) (node (lf 20401618988) (lf 1144009972528431150) (lf 20401618988) (lf 20401618988)) (node (lf 1108007568553951430) (lf 7379508371979579588652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 1130493675819008012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 135255768875116) (lf 7748434236364146507923)) (node (lf 1007677) (lf 774711505353801756) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 9371864819434403758126) (lf 843877) (lf 843877)) (node (lf 9482770506747171569856) (lf 1044920335768289302) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10551960965571011592206) (lf 963875879145463872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 7822194193255813709854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 116560447045686) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326251) (lf 138002668585028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3260783) (lf 1153035862943596552) (lf 1543577607)) (node (lf 11745468587) (lf 810734804009386014) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 1008905283852566580) (lf 53331750412365) (lf 53331750412365)) (node (lf 134706483601589) (lf 139652204838996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95117487743109) (lf 878300893853155356) (lf 1153052357631524902) (lf 95117487743109)) (node (lf 64325255864357) (lf 1116992772810670134) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 105564659515436) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 1107970729880502284) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295408773) (lf 900815587817930787) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 9297933718055750565916) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 7084369478396991160372) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 16845668388) (lf 3514795) (lf 3514795))) (node (node (lf 1581201) (lf 1008916280780783688) (lf 1581201) (lf 1581201)) (node (lf 57729259987013) (lf 98966650126366) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 918839882334961728) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 13288824902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 1153012773601722382) (lf 13355901063)) (node (lf 95119232770189) (lf 109962438246472) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438002440724053245970) (lf 109962437705800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040562678857908) (lf 129752774959212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 25840603750407) (lf 954870333990141982) (lf 1098992666072973380) (lf 25840603750407)) (node (lf 1499191) (lf 13691387980) (lf 1499191) (lf 1499191)) (node (lf 9298167940976408625308) (lf 9150548925446248644652) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 1044920335231418382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282224791) (lf 819754092724666420) (lf 12282224791) (lf 12282224791)) (node (lf 4228309023) (lf 105563585773596) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 900818886755680308) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 11141341222) (lf 3178773) (lf 3178773))) (node (node (lf 10773348923200854310916) (lf 138546787237923) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249747592) (lf 105563719991326) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639757) (lf 9371909865326282195008) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457353) (lf 1062963871671484496) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1130533264412213352) (lf 1138823)) (node (lf 100617059377319) (lf 16643981347) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 136350046027806) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 9298122893429356281928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490069641) (lf 95668451541038) (lf 9076536757075279380502) (lf 13490069641)) (node (lf 105015105872015) (lf 1144008873016803372) (lf 105015105872015) (lf 105015105872015)) (node (lf 134155184283796) (lf 1117015864165466208) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905775440055) (lf 1062934733338279944) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14026940559) (lf 13087604814) (lf 130855843250256) (lf 14026940559)) (node (lf 1107989974220062870) (lf 1144052853481914492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556818512) (lf 7379562416274619760686) (lf 193520556818512) (lf 193520556818512)) (node (lf 9408965512754617893054) (lf 1098963531162615828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 963877534855512118) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 774711505488019486) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 105565330604086) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 138004279394360) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 140754334695542) (lf 2483200005)) (node (lf 128104447402121) (lf 819740903752515612) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 1135001675372658732) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 14362001486) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42333143932939) (lf 1179715) (lf 17181212708) (lf 42333143932939)) (node (lf 12282405043) (lf 98965710815284) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 9297969755648862617644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 891797947766325260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004465157) (lf 918841537910636588) (lf 17181868148) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 954855490448949276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843843) (lf 11677581358) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1130537656955863062) (lf 3162371) (lf 3162371))) (node (node (lf 10671546511) (lf 13087801408) (lf 10671546511) (lf 10671546511)) (node (lf 98531217785703672605851654) (lf 9297933719155262193694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 9150593966940080570422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309873) (lf 138004279394372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 135249057988616) (lf 2617368583)) (node (lf 15772016811) (lf 918821195066474526) (lf 15772016811) (lf 15772016811)) (node (lf 123709085556937) (lf 900819992307105846) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205973) (lf 136353804124246) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112710479093893) (lf 1008913529384468508) (lf 13288128568) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 918839886764146752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056395) (lf 7527172396562072010796) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1130485979371716622) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283269) (lf 918829992434565166) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074925) (lf 95667980976156) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 9297978767246163886132) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1071946881670430756) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1135017065582231587) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 7527091324072197799966) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 9298077853035035983936) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1062958374113345606) (lf 3440961) (lf 3440961)))) (node (node (node (lf 145136138895364) (lf 3359103) (lf 108861181181966) (lf 145136138895364)) (node (lf 129753983303844) (lf 117659019640918) (lf 129753983303844) (lf 129753983303844)) (node (lf 16309215443) (lf 1117002670025932872) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511223) (lf 698136016694919176) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105863866925062) (lf 1116999920575774750) (lf 15972810820) (lf 9961593105863866925062)) (node (lf 65424767508503) (lf 116557896908878) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 136350985551916) (lf 8523620447) (lf 8523620447)) (node (lf 1153060609606975708) (lf 1098963530759962638) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 900827139937992756) (lf 14429905047) (lf 14429905047)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 112162266251316) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 1062940781927301158) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 14227767331) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 109961766567966) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 136352327729216) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457357) (lf 140751448006736) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 15973179502) (lf 548869)) (node (lf 125906229502117) (lf 14362001443) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214667) (lf 10603839518) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 9372081002112122585152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 145140366778372) (lf 3506559) (lf 1153052356020912142) (lf 145140366778372)) (node (lf 3154468903) (lf 139649252196478) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 123156577386574) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975162423) (lf 137997836648456) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6420178585566483398790) (lf 107213927809068) (lf 140753863868484) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 14228258900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604047) (lf 8264952088618760306734) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902529118) (lf 1130493676355878932) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 10469621788) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 8265105214304626065460) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 1107976778201088038) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1130534364192292972) (lf 1597579)) (node (lf 127004935774343) (lf 17046683683) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124497688531337228) (lf 783720904437121068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986913395) (lf 9372062992111659581512) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885804043) (lf 107214598701110) (lf 91270471270436) (lf 2885804043)) (node (lf 1071961176664260750) (lf 918829991159496750) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 1144050656069271672) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 1130538755527983112) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 936828446616682632) (lf 1376419) (lf 1153051260938453072) (lf 936828446616682632)) (node (lf 66524816023605) (lf 7084261378811794538524) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321425) (lf 9371810776238875213870) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969537) (lf 1130494776001740822) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1279055281468424212) (lf 1116999922186387510) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1663171) (lf 11275583518) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 109963377180726) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 135250333057080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 936823494653018120) (lf 11074084997)) (node (lf 1044928033423917192) (lf 10470162460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556239) (lf 95668786544686) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187077582389332) (lf 16643981390) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887797121271134789642) (lf 139651064135806) (lf 114360350015526) (lf 9887797121271134789642)) (node (lf 16308920467) (lf 1144013271063314484) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 9150404810258172526636) (lf 1810643) (lf 1810643)) (node (lf 1693419988130267192) (lf 1044920335097200652) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 12147925139) (lf 13087637548) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 6715389547731715719196) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 117659421818926) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 90170355810340) (lf 3260675) (lf 3260675))) (node (node (lf 1581215) (lf 918844280247222307) (lf 1581215) (lf 1581215)) (node (lf 1035945575462789314) (lf 9371729702649489375262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835670185) (lf 9372080996614564446262) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359031) (lf 134150821412932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 9395798028) (lf 10134560903)) (node (lf 7315234859) (lf 1134993977180651550) (lf 7315234859) (lf 7315234859)) (node (lf 1008921229187940496) (lf 1116992774421282870) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 139653010145376) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7527046280383705464964) (lf 1144021518205829148) (lf 15972810808) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 1135012668878323776) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 9298077842039919706156) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 137998239203342) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327047) (lf 11677319203) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107741) (lf 7822239228152575868956) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 7896071253637961613364) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 91269867438118) (lf 3178765) (lf 3178765))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 12101532526851584983048) (lf 9150404802561591132190) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1941613) (lf 116561118134336) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1107994370387132486) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 16846323828) (lf 548883)) (node (lf 8412526037914533249156) (lf 1135024766928781398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772246155) (lf 116558836432926) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 954873077803106376) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 107212853870620) (lf 114359142055956) (lf 9731907717)) (node (lf 7449468967) (lf 864785696119324716) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1117009267095699540) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204444672243) (lf 9127026696) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 783713206245908614) (lf 107214464679988) (lf 127556637229126) (lf 783713206245908614)) (node (lf 105015642742935) (lf 14362476630) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 819750794927980590) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 85222083821588) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1237129) (lf 864791188308672547) (lf 1237129) (lf 1237129)) (node (lf 17114325167) (lf 117658213859356) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 136351522422836) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 16844881976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1099009161364930670) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1144052852273938467) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472298815690) (lf 900814494748966956) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577880275) (lf 116561923440716) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 112163273441356) (lf 108862657576996) (lf 11476770955)) (node (lf 167130062766124) (lf 11678122030) (lf 167130062766124) (lf 167130062766124)) (node (lf 135804116164807) (lf 783720898397323308) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363734) (lf 698139315498287116) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12013707411) (lf 139649252048963) (lf 130857453863016) (lf 12013707411)) (node (lf 516157) (lf 9150296715071022415900) (lf 516157) (lf 516157)) (node (lf 17248821469) (lf 109962840309806) (lf 17248821469) (lf 17248821469)) (node (lf 141303956119745) (lf 936833944711200790) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 14832345229) (lf 954868679756505152) (lf 14832345229) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 7084324430306089467934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 9298077847537477845046) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 108862053597252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 738671712145571973) (lf 3309933) (lf 108860778528776) (lf 738671712145571973)) (node (lf 3020251147) (lf 92369581113374) (lf 3020251147) (lf 3020251147)) (node (lf 100949364644899552838074382) (lf 1135002774884286510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 9371954912317672259668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95118293049483) (lf 107213659275292) (lf 134151559610406) (lf 95118293049483)) (node (lf 64325255864371) (lf 100065222443062) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827027) (lf 864785691690139692) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 1071941932861472780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147990677) (lf 819750793317302307) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 7895981168451274506268) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 138550143057966) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 1130512369127571492) (lf 3416479) (lf 3416479))) (node (node (lf 1286289) (lf 954873085252239432) (lf 1286289) (lf 1286289)) (node (lf 1035945575395639430) (lf 7822230222052832739358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150634525732254580904) (lf 9150485886046581620800) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277113) (lf 17181139012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 17181016076) (lf 11208351879)) (node (lf 4094009357) (lf 98967321968692) (lf 4094009357) (lf 4094009357)) (node (lf 1008921229187940496) (lf 1008911880922333248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298276040563618382004) (lf 90170356359204) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1171471) (lf 878301993499017246) (lf 140750776483908) (lf 1171471)) (node (lf 134152566751380) (lf 1135017066924834888) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353229) (lf 116559775957036) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 936833944174329870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12282159251) (lf 1116999921649516590) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 9371765730346996776988) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 9298023803242437673012) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 891803996086911014) (lf 3162383) (lf 3162383))) (node (node (lf 29140078338053) (lf 117660831105102) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035209) (lf 864777995108745246) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 117660629778496) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 13959913552) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 2097275) (lf 1204357)) (node (lf 10847144912193109418018) (lf 15033720928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928551710733) (lf 9371909846634584522782) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 9298113886230101524552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004101) (lf 94567664025635) (lf 738672806824542230) (lf 13490004101)) (node (lf 96218744414351) (lf 11543904300) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 1117010366607327318) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672215) (lf 1044920334828765192) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059469) (lf 109964250382408) (lf 17181491270) (lf 114908697059469)) (node (lf 1107989974220161190) (lf 17046831230) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1144037465621446814) (lf 100067235512366) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106302) (lf 16845537300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237595) (lf 954863182198366262) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 138548935098396) (lf 17248559295) (lf 17248559295)) (node (lf 7986798631) (lf 7379562420672666271798) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 138002668585016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1108019659154571380) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 774704907478728732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 1008900885806055468) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 139651667968076) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 123158389719136) (lf 130852890460196) (lf 7453250302387237781643)) (node (lf 1466419) (lf 819754097892048948) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 7527082324569524437036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957162926262) (lf 747682759690207244) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1220629) (lf 878307491996762156) (lf 17181802604) (lf 1220629)) (node (lf 516147) (lf 783718704608559132) (lf 516147) (lf 516147)) (node (lf 876645) (lf 954858784151945262) (lf 876645) (lf 876645)) (node (lf 1157564759124213952) (lf 1130531059885998102) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10551960982613777399830) (lf 12885426211) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311496) (lf 9298113876334496874550) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3178801) (lf 1269828) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 127552476479496) (lf 2617319431)) (node (lf 11611234443) (lf 819742003264143390) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412361) (lf 12080971828) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028069) (lf 9372081013107238862932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112709673787525) (lf 878301993364799516) (lf 1153056755678101542) (lf 112709673787525)) (node (lf 64325255864341) (lf 1135007171320184886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 9150449846254446313516) (lf 1728715) (lf 1728715)) (node (lf 140754200477928) (lf 140747891376140) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295670933) (lf 900815593925050414) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 9371720694350722990108) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 7379517383576880857140) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1044925283906158628) (lf 3547567) (lf 3547567))) (node (node (lf 1843345) (lf 13422362659) (lf 1843345) (lf 1843345)) (node (lf 40136939708425) (lf 9150395795362336374814) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7822338327135587500096) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 16845946950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 9529917454) (lf 13356032135)) (node (lf 130303739125925) (lf 112161461502028) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 954873083440300104) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 130852286586990) (lf 2023543) (lf 2023543))) (node (node (lf 43432789794823) (lf 963877533244899358) (lf 140751447654468) (lf 43432789794823)) (node (lf 31339772796951) (lf 1117004867438575692) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826911) (lf 9298122878036193493036) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 1062934733740933134) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429708439) (lf 864790088998453300) (lf 14429708439) (lf 14429708439)) (node (lf 8523341879) (lf 9150449837458353291292) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 109963242962996) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 16845684774) (lf 3195157) (lf 3195157))) (node (node (lf 10773348927598900822020) (lf 139651063988302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127556839325832) (lf 9150449838557864919070) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 123158187999296) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244363) (lf 1071971070926241872) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1071984265065775208) (lf 1204359)) (node (lf 96218610196615) (lf 16643981379) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 138549069316126) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 123158724870216) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 110512261177481) (lf 107214061830190) (lf 10066886678) (lf 110512261177481)) (node (lf 131403384938639) (lf 810743600102408238) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1144037461929738336) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1071941932593037320) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9731940489) (lf 116561320149076) (lf 134154378182736) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 756691609286066204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114846) (lf 864786791201767470) (lf 23623114846) (lf 23623114846)) (node (lf 141304359002361) (lf 1130537656821645332) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1269907) (lf 12214255651) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 819747501761806366) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9150449851752004452406) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 129752774836280) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 81372987424776) (lf 4630683653)) (node (lf 128104447385737) (lf 864776900026302492) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523106831) (lf 1144008874627416108) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 1144031961552699470) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957888517) (lf 1597584) (lf 11140530214) (lf 24740957888517)) (node (lf 12148170899) (lf 954862086713409588) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 7084369473998944649260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 1130512367516958732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190509573) (lf 94568939372588) (lf 17181884534) (lf 46731190509573)) (node (lf 1564851) (lf 963862689703706652) (lf 1564851) (lf 1564851)) (node (lf 942147) (lf 8265096203806836424750) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 1107970730551590934) (lf 3187075) (lf 3187075))) (node (node (lf 12819095695) (lf 1135012667535654947) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 7084333437505344225310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 9371954895824997842998) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195187) (lf 129752774836292) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3195253) (lf 17180983304) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 86871082909726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724066449) (lf 954863187835650102) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641205941) (lf 138552827412566) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112711552835717) (lf 10469531676) (lf 13959299128) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 105562780581952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1663131) (lf 109962706092076) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 738675560569667598) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957683957892) (lf 918841538044854318) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 98966515908636) (lf 4094074909) (lf 4094074909)) (node (lf 1597603) (lf 9371765743541136310324) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 1098968479434702884) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 819741998834958366) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 9371864829330008408128) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1130533262130511942) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989884648439812) (lf 3383707) (lf 114358739402766) (lf 1188989884648439812)) (node (lf 129753983303820) (lf 123156577779808) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430134419) (lf 1135017068535447624) (lf 14430134419) (lf 14430134419)) (node (lf 66528440148023) (lf 698139315229851656) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 16375513156) (lf 96216999387275)) (node (lf 65424633258007) (lf 1179726) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 138550008840236) (lf 6510338079) (lf 6510338079)) (node (lf 1153060609606910172) (lf 1130538755930636302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 100615985488019) (lf 918841538447507508) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 109961632350236) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 954862082686828596) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 1071947981182058534) (lf 3326231) (lf 3326231))) (node (node (lf 99517145063557) (lf 14228676692) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302231115) (lf 112160789856286) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 138551351017536) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359055) (lf 15570526312) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 16846274670) (lf 90119)) (node (lf 6641602578041397330052) (lf 14362894422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291179273090748661770) (lf 1116979577060179998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930401964) (lf 7822338331533634011208) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731907719) (lf 3539327) (lf 90169885884436) (lf 9731907719)) (node (lf 3154468879) (lf 783720902826508332) (lf 3154468879) (lf 3154468879)) (node (lf 64327135158293) (lf 1376334) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 891797947497889800) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 711647915559436422) (lf 95668787241006) (lf 114362497499206) (lf 711647915559436422)) (node (lf 100617327796375) (lf 1117009265485086804) (lf 100617327796375) (lf 100617327796375)) (node (lf 6375989279) (lf 98967723868206) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902398014) (lf 747682760227078164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145159) (lf 1135006070465789987) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 1144000075715428380) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 123157382692916) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 1130538757541249062) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1130537662727225452) (lf 1597587)) (node (lf 100617059360903) (lf 17046683715) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 810742502201393196) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896979) (lf 954875276826361932) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033287691) (lf 109962102702152) (lf 11006312484) (lf 5033287691)) (node (lf 1071961176664227982) (lf 95667175931950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672326) (lf 1144052855092527228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323383) (lf 140754333794312) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675923) (lf 1597608) (lf 1153052360450097232) (lf 1543675923)) (node (lf 1405158271937331252) (lf 7822131141761518780444) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17248821471) (lf 7527172397661583638574) (lf 17248821471) (lf 17248821471)) (node (lf 141304358772929) (lf 137998776074262) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1279055281468424204) (lf 1135007169977434147) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1728707) (lf 1116985077168799774) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 9150485880549023481910) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 138005219033144) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 9127362568) (lf 10000375941)) (node (lf 127554691580040) (lf 1116978479159509020) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028197523471) (lf 954858789789138990) (lf 61028197523471) (lf 61028197523471)) (node (lf 112434676557187077582389300) (lf 16912449614) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887797121271134789636) (lf 734173611149213724) (lf 1153035864956862502) (lf 9887797121271134789636)) (node (lf 8929043885775664726162) (lf 864791193677463606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810635) (lf 9297978762848117375020) (lf 1810635) (lf 1810635)) (node (lf 141303956300021) (lf 1130531059214909452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295408787) (lf 1116987273641295907) (lf 14295408787) (lf 14295408787)) (node (lf 1466523) (lf 7084324429206577840156) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 123156980039726) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 137999715598372) (lf 3293443) (lf 3293443))) (node (node (lf 1843359) (lf 918844288233209928) (lf 1843359) (lf 1843359)) (node (lf 963880284776317062) (lf 6715425577628246376478) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425608) (lf 7527172407557188288576) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424567) (lf 138005084799044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 108861046964236) (lf 11208302727)) (node (lf 59926403964941) (lf 1144001176435408926) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912656949392) (lf 1135007172930797622) (lf 114912656949392) (lf 114912656949392)) (node (lf 134705544077493) (lf 138555109113976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7527046286980976582794) (lf 774708756708950046) (lf 2097208) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 1144019868133081152) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 9371864818334892130348) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 85221681168398) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 11678277678) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 100066027552796) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 8265006135112823734324) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 137999849816102) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 9297978755151535980574) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478797) (lf 9150539929242110165056) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293509) (lf 1130538759688732742) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 16510050422) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1144031961552699459) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 9298113863140357341214) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438324271) (lf 963880277192065096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 92918464454789) (lf 107212988088350) (lf 17181081620) (lf 92918464454789)) (node (lf 7449468943) (lf 918828891647868972) (lf 7449468943) (lf 7449468943)) (node (lf 1531287650685304852) (lf 1135023665605214292) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775538391) (lf 10402988040) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 783713206178758790) (lf 100066832859171) (lf 130855172161606) (lf 783713206178758790)) (node (lf 135802505322663) (lf 15033565280) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587351) (lf 7822239238048180518958) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 891797948303196180) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1220745) (lf 864791188510081078) (lf 1220745) (lf 1220745)) (node (lf 17114325151) (lf 123155772080156) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 138550545711156) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 108862053597240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1108016360619688046) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1144052854756982908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 990906280989769868) (lf 918828893258481708) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577880243) (lf 117661435084876) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 13087408206) (lf 114360215797796) (lf 13624254603)) (node (lf 167130062766124) (lf 1116988374764159022) (lf 167130062766124) (lf 167130062766124)) (node (lf 135804653068487) (lf 95669054717996) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363702) (lf 698140415009931276) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12013723795) (lf 139651064332414) (lf 17181769832) (lf 12013723795)) (node (lf 499763) (lf 9297870667660967264284) (lf 499763) (lf 499763)) (node (lf 17248821457) (lf 112161863598126) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124410592) (lf 10403102742) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 990878240020267148) (lf 954870336271843392) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 7527046288075924013086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 1008906378532208694) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195179) (lf 138001997414468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3162479) (lf 114358336749576) (lf 1105927)) (node (lf 7181017131) (lf 774706006990356510) (lf 7181017131) (lf 7181017131)) (node (lf 1712209) (lf 900818892795478068) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 136353669906516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112710479093899) (lf 783715955829489692) (lf 135251071254566) (lf 112710479093899)) (node (lf 64324987412501) (lf 954863186225037366) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 7822284272944942678060) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284712) (lf 1130534357749841932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295474325) (lf 878301994572759086) (lf 14295474325) (lf 14295474325)) (node (lf 2056347) (lf 94568469331996) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 139649654702126) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 11007123492) (lf 3449251) (lf 3449251))) (node (node (lf 1581213) (lf 963880282359513160) (lf 1581213) (lf 1581213)) (node (lf 1646665) (lf 7896017198347805163550) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 9298059838636526469184) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359035) (lf 17181925444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 7315234829) (lf 100066833596470) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 12886278208) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 2056219) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 25840603750411) (lf 900827138461597726) (lf 13959299140) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 1144024266179592264) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 9371900847131911159852) (lf 14832738461) (lf 14832738461)) (node (lf 1711436586065756220) (lf 10403037198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14429642899) (lf 1135002771930857507) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 864776895597117468) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 9371810779537410097204) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 1130512369261789222) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 1597518) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557309112518) (lf 7822284265248361283614) (lf 127557309112518) (lf 127557309112518)) (node (lf 13429788191944845590572) (lf 9150548936441364922432) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293511) (lf 16846028880) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 2097403) (lf 1335429)) (node (lf 10847144907794593103878) (lf 15033172035) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162629) (lf 123155906297886) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 117661166649416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110512261111941) (lf 94568939913260) (lf 90170020102166) (lf 110512261111941)) (node (lf 131403384971431) (lf 1116987275252531244) (lf 131403384971431) (lf 131403384971431)) (node (lf 134154714497172) (lf 1144031964371599446) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204444672183) (lf 1044909888595886088) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9731956873) (lf 112161461657676) (lf 127557308317776) (lf 9731956873)) (node (lf 1107989974220161174) (lf 1135043455203901560) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 9150404811357684154414) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 1044920335634071572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 954870335600754742) (lf 253979) (lf 253979)) (node (lf 17181450430) (lf 139648446742556) (lf 17181450430) (lf 17181450430)) (node (lf 6912794663) (lf 864791189248278582) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1269816) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 140753864188020) (lf 2483134469)) (node (lf 92919941079177) (lf 783712106733486108) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298815628) (lf 11544100908) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727329415253) (lf 14227767374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1155085) (lf 1179683) (lf 134151425392676) (lf 1155085)) (node (lf 3691421747) (lf 864790094165835828) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 7822230229749414133804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 85221546852364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004465171) (lf 900827139401121836) (lf 135255903092846) (lf 29139004465171)) (node (lf 516123) (lf 819747501627588636) (lf 516123) (lf 516123)) (node (lf 827459) (lf 963865983540903982) (lf 827459) (lf 827459)) (node (lf 1157564758855778496) (lf 1071941933532561430) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 47834058006599) (lf 94568603549726) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598295112) (lf 117659958689846) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3211569) (lf 2056260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 130851011411976) (lf 4764803079)) (node (lf 15772000427) (lf 864777999537930270) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 1135006073419169844) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028053) (lf 123159664394326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552868493) (lf 900827138327379996) (lf 557112) (lf 112711552868493)) (node (lf 64324987297813) (lf 1144014370574942262) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 9298023798844391161900) (lf 2056403) (lf 2056403)) (node (lf 140754200461544) (lf 698139315632504846) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 99516339626117) (lf 900815587818102830) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 8264961099116549947444) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 1062939682415673380) (lf 3383707) (lf 3383707))) (node (node (lf 1843393) (lf 13423370312) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 9297969747952281223198) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 112163071557696) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 1044943975603830854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 9530015758) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 11275468878) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 963880282695057480) (lf 16309199059) (lf 16309199059)) (node (lf 69827109511283) (lf 698134917183275016) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 43433863667727) (lf 10603749406) (lf 15570108484) (lf 43433863667727)) (node (lf 31339772698647) (lf 1135019265948090444) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 9371909854331165917228) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 1071941932995690510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159239) (lf 878307492533633076) (lf 12282159239) (lf 12282159239)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 9150485879449511854132) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 1044926383417786406) (lf 3277077) (lf 3277077))) (node (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747592) (lf 9298023791147809767454) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 9150593972437638709312) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293515) (lf 140751447654427) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1130534363923857512) (lf 1335431)) (node (lf 127005338443943) (lf 16644595832) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 139648580960286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139654017663150) (lf 136352864600136) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13490266249) (lf 98965710725172) (lf 114359276273686) (lf 13490266249)) (node (lf 855780147877691534) (lf 819750799357165614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 16644374648) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 1130534357481406472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114908697043081) (lf 117660831776854) (lf 135253889826896) (lf 114908697043081)) (node (lf 35737953558581) (lf 6346391615862070296604) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556818512) (lf 105564793733166) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 1107970730417373204) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 864783498035593246) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 9298023804341949300790) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 130852286480440) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 82472499068936) (lf 4630814725)) (node (lf 92919873962120) (lf 918820095554846748) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028331806735) (lf 810743601713020974) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 15033172046) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42333143932933) (lf 136349106503747) (lf 11140628518) (lf 42333143932933)) (node (lf 16308936883) (lf 12080775220) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 819749695416352812) (lf 778323) (lf 778323)) (node (lf 66528440295481) (lf 936833944040112140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46732801187861) (lf 107213927071788) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 11275567132) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 116559910174766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1130538756467507222) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 783713201815928862) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 136351656640566) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277107) (lf 138004547862596) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 1153049057083326472) (lf 2617434119)) (node (lf 1417261) (lf 954849992085504030) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 963870387090407478) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641074869) (lf 139652339056726) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552966797) (lf 13087506460) (lf 1071971067906097208) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 954868683783176256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956932425629850) (lf 918828887218683948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007731) (lf 747682759824424974) (lf 1007731) (lf 1007731))) (node (node (lf 1237015) (lf 95668451000366) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 7379562419573154644020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 1130537657895387172) (lf 3260681) (lf 3260681))) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 7822239229252087496734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 12885540928) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 1071965573368102982) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989884648439812) (lf 3408255) (lf 1153035863346249742) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 1376400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1144024267790205000) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260759) (lf 738675560167014408) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96216999387271) (lf 1135014319085289502) (lf 16509747268) (lf 96216999387271)) (node (lf 65424633159703) (lf 136349106503758) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 139649520484396) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703836) (lf 140747891392526) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118208171532435) (lf 954862082686738484) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 112160655638556) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1008905279020580916) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 1130534359494672422) (lf 3375389) (lf 3375389))) (node (node (lf 125906229469349) (lf 1117009263874179139) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181279307) (lf 9298077834343338311710) (lf 7181279307) (lf 7181279307)) (node (lf 139104127393965) (lf 139650862661696) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408207) (lf 16846225512) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p38154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9430052c38c521bcc33452c18f021e3295fc25b06a1490e92187e2a57b07742cb8218a547077417b821925461e8a95dc28b042d4ae6141810ea56f1fbc9598216a56b189434552b390421eaa958c5630b654abe2a98622a55b0eec955d22f10794aa61468216a54f180c952c5530cd14a8e4368759010512ee35786150abd12e625c84cd0975473603a91cca54311d425b529f808e06ac930528d85fe4a3294ec593094a0ef294dc84301024a6641087608637169c03483ca86330c6419e831a8077076c01d52978cd20afc305528d83ba4a3294ac1dd05f2086491e85b4a5271e9c3b7c8630edd4a460ee8217251f4924040528d8b16017c10c43c587460f12945c1690f521dee42a877aa51301bc1e451a980ea46a2943c1750a2212da942c14f09d6125265dccbb1ada0d8c6584cbb86b20d4c1aa8cba8ce7132426183890e2d19b634b91f68c1719cc2a2866c8c0f182c2a18606a50718f431f8de8a50316242d9527f8156038293ec6290cd549ee1c28312a4f3156c0144845a4f2445a138c7d5108907ce0ed803704e207ca93cd11d0d82437293bc62924cd49d605580e4a4e71b943718732a4e313441a846b58c5219ba358c6b10a9a1ad2937c1e5046b16a411a526d86fe4702935c10904aa02ac13f47d386761f843e95269860a22043e3c86b0f8d499e2d0870b0d5d499613d828104aa038a931c6af0d5a0c4425a52618156038a92fc19f0332038a92ec4770c652176437885ca4b702ac083525983ce0954014525780ae48ea92ac2f90431494e00f855e87770e741dd5251873a01841de485f90aa217a927c2bb06a149361a58278a49707942d2855ea493187c3ac523387b248ca923d247158618ec55e52478c7a18fc584524580fe1e663cc924390de1d6a420c8410f73218c3dc52418b6248fe10b923d8c3e20f291cc86d0f6948ce919923900fd48ee1ce83bb0fd701fc3f5923990da1d628f7c01d23dd48de129829e9e3b3e8c1688f1c901f21ac40752358abe1b9c31684dea4670e740ee87a30fd6086433e83bc90e716642e4474d90e61d34918c8250a3921a61ab83928e9f1d3c43443af87360eba917c86d0fd548b626584dd085d48ae0ed81f2a4530a7c30e52278b32171a912c39b0ace0f741d75223a2b6187201dc2d10ad200ec0fa47c986521e8c43687c8a443094c0588104a43f199437d521d87fa108290dc1750a2206fa075c513071e1c62073c0e7002603aa90cc4e7085d485e372850f0d521c5a90ac19706ee03dc0db52138cc2193c2af52118dba19e4382520f86c617b4378520d905620b43ee520b8dc613a432b86fea4130e0c38c519d895646743c746fd89da1bf23a0c6e30df61bf4314857d0abd1cfe00787410e7d481e2ef840e879b01cc1e652058dca1a3438b84cd0c65480e28f8709240321ec41143cd874612c42d383cca3ff0e3438d51fd8af608e42e551fb8b0a16d28fcc56903e547de1c48714a3eb145c0ec51f38a4a11aa8f8c0b1052a04128f7c023020d47b61618350a3d70e8c1f3859d079547a615d8314a3cf47843e541af833206ba38dc6e50e351f3642a87cca3cb11d426f477590de1dd2427c86d109d3be677c8ef709bd478e8f0883e8fcf20843f351e190de1e628efc1bb021547761f391db8b3a47623d0c12d06a11d2e3a587a0816b067c05a519f8166041a3c5d19f0f150f1e1d183c6a3b30e8c1e451d78b4647562d582a0a39b0e8c8e651d385c616043158670a3a307e401451c7a38e1e2a8acc60d05491e463a887908eaf1d5c3c546ed8db61bb2400d1591001473e37282350b4a16a438d51cd8b560f228e5c5a9046547260f28234a38f21f441151c5828e054c01451c38aa619aa8e0c253054946fe27384928ffb13e422487570ff946f61d183cca377468428f51b9874616ac1e651b783ca16ac11a51b589c6116c21751b38fca1da64318768a36321f43fe477790aa1dda425c863109546be3148668a35b1b8c37e51ab90de1f8a8d4c5ab0465469e411881390fa204a8d2c78110491d463a888008eaf1d5c8d1c8230a3d46868a98824a33f21f4438519d8e9e20528c9d19317f2073c5985193838a464a8cdc7e710421e7a8ccc4ed0869465e2e283f8a32b1f0c4358782a32707045bc51918b8a1b5238ac6e50e29463e3f1886f107d46360cd819f020d462e1b783791a351bbe31e835f0ddd462612982a0a30f094c2fe81fb04f517462a086ae8b9f173c2a085d0a30b15342a98618a30715042a18618a3031d4c43b517f816e45f62f29170a2f721ec4385179a2a645ae1ae916aa2ef0c748bac345055145ce0f381e906a145c6129827ca2df1b8c2ff86fea2db1b6c377516b8db618f4377516990620e4a8b3c7d90f0321d43c0516583ee09e23e0c8750f81458e1d283a709bd229e45488a70051458623884aaa2bf04d431a8494a2bb0aec8adc25306a106960ca81a49063454c3ec47df856e0c12310c7970c3f21b43d1410d8c3e152c310410b8216006c08647558eaa1f7a39ec73d106214fa8acc85b1105455e23a8494a2ab07f4122515390ea21ca8a8c7d7229f21f43c5514d910a1e4e416879290f721f443d514b816e09f28a4c87b10fa1f5a3c3c4f909fa301a3a9c7530f0d451e54b80c115e945160ca83570349450e0cb84fd06da06d28a0c409085944fe71984531c89) (ReplayFast.packedGroup 6 0x41c48578ae9031a0c6c99d818f212e016485690a920c2421c1ce843d0072028c20c81271391424e27385b789261354217431ba15e2ba418d85b6a123201c3f2431ba15e2ba40c68069063648748488059215242c485c90a52422429a848d0992126425484d90910ace016c43652118ace21b2574d23300d2484485483dd216127264e4873f100a11622dbcae9087a42b22dac5b70a6616d2574cae9013231ca9a0c0a30e7d4cfe41e85aea67b01a41e351cf8d7e473a99dc069242129f653b845514f94ce62cc85caa66f166c2e553258d661ab41c3931b8a2606fa419c12710654c0e20580b49e9b3d2c7a684dea2ef0e148bb530188320eba979d18f256d4bc602d931aa5bb162c10b52b78ace16c2954d2b325794a7613182cb06754a5620c9224a527159436085b6a4c74614356524181f64a4c10b47f1887e34ea3d6c05d266a165c14587f10f5a085a91fc5a5046148ce85683d12151487e3bb800ea43b16ac1e552118b3a0f2a907c595246512ee2d084baa3f316a493151cf8b164a5243ec58b248121d62b185b090df162c91f486d8b164c92435c58f256d219602a930090670184419486383ca473a42dc0512635215617c92f090770154981483980aa4aea41bc06125b920d61ce929c905b0184979482b83b647e2410c6db241d207e371921e90371404908481988a648720dbc197036d07c60ed81f083eb076c0fa41a7832a069a0d4c1950351068e0ca81a2875b0e6c1d643b387360eca0dcc197037106d60cb81b48367065c0d9421383ba084a1dec39d0779085e0ee8216842b077410a47078dba1c1a382c6dd0e091bbe36d86ee87730e741dc46f18db61bc2384c6dd0e111f8636392a88f2b1f843ca47898fc21e223eac82d10551d163ea87448e931f543a447718faa1dc23b1c7d50ec51ece41087b28e8f20843a347ef90421fba3b5c8210ed51fee42d87fa8fe7216c3f947c390d61f0a3dfc8750f7d0cee43a833a8ff321d43fc47d190fa1f423e2c87d0f891ef642a87bc8f6321543d8480b90aa2192203c863080d09464318250900f218c40342b990de0ae23d7c86f0f5d1d9e43787668e7721b439d453f907614fa404c8390a7d1fde41b853e8feb20d429f44c1903e13023e8c81909811efe40d84c088e7202c23947bd901211ca203c7f5080d1ece3fb840686771f4419d42b98f7a0ae23d8c7bf057109463d882508f5f1ebc12847458f660942007c745001d1d0e3a1800e8e771cec00747478e8e003a3a4c749001d4a9e379857d254d4cd62cb8061087a0eea97bc05d25ed4af603092bc86370e8c18d528987464a2292ec6e724b907ce2b781f2a437066c90d5207874a481a37ec6e30df948562839214a4131b9490451fd8b3e47f28f8c06d23e104ce0ce81328c671b9c319425d83ce0972389c6e50e251c5e37287168e331b9438c423183ca08c2117c1e5045d103e1d2840e841f078c107420d83c60832104c1e30411082e0f1820a845b079411645e38dd2178a37dc6e30df51be637186f88def1b8c37b43cb87460f2a163c1e9058d12061d38480840f078c10341bf833606fa37fc6e30dfd4cce1b2916ca39701c48e553098b4e4c2290bc389242d03ae37280eaa36f01d48db516f89da45ba837c05d00c241ba998c345067e0c52997c47509654cb60b580288a6b14d4309532b8e6e195c39a532980d24762993c5a323b145761c2915c8f5b1f543d6523f83ba47ec146923e8efb189425282ff0ef94b0e2d092c2a48307741469240a47b48f42d852d18a1e47fa40ac5a10bb2157a3bec1690d164b443be44ab8982205425553258d7e495491e85b2a397079418891caa5574aac2d8532387f24762990c825101b21d4406531f8066020298ec1b103b10ec61cd83b08433077410c52b783ba4bdc14992b6a5871c2c356423580e207941888234a55315f4961481d83ba4aa240ac81510d6207298dc58b25754c6605784dea62f01bc8de53158ace16142d853138bb24c463858618a61f01d48dc530d8bb21bcc30042718ec609c42d852dba49201ea3ddc4af25b51d8603d826f0ec20ac441087baa6171eb429f87d510750f262ce83a307914c261d1807309620f2a983c4e709294c1694281d887930f3c1e452f180aa165435e92f0a40713ec901400b8b1a002a981c2d50d7a4c02424c86f10914c0617c87c924a91db6436876ca5cb09bc2b6841d25c94bfe3d182b0a517043c14182b090670bfc252928b25791f3e43e87cf0675002e2e9868b10c2219c43787d510661df429f800b02d14bf62e0855ea577077495d52fb8c521ab297cc57701094bde2c7844707754bd62a9861ca5e70bdc95e51a983ca46a2978d2550c4a1a2c96887ac89371a7418c4497892e131424d52ef8d3a12e2976c3bb0fdb03ec3b787eca5d7150c30e52e98b36172291cc4d5099e12ca3d1d2390f454b9e2a286aca4ab077492a52e58ba617c2971c12702d14b860dd8106a5bf153c2a88028a5bb0e7417f929d257a4ace95987ee8fc71f8c43792cca5b712b426f52d98356011c07152d78b3e172296ac7a310da1d6404152d38c320c3e346855e86130c241878350a5a31f5443352cf90de20cc29f423383ca08ca966c75b00f94b2e0ee805524ab165492a40858bb21812041c08300020212964c39b00660ec2963c5d90c394b162cc861ca54b)) (q (ReplayFast.packedGroup 6 0xf4c4158937120a1e7c04e92991d36015c03f54bba97652e2a5ec057275552ee1358944a973151c1d194b904de2512a5cceb91d763ac42b6820b046e08e473b8ec500660f8402b94b78b124a6aa5ac19d033e24cc4988028a96709ac75854b19d72011473b83e1274d207e274881ea95f03040d354ad8436091aa55c155032152a61d383a30969529e2be8490a94b45a437854a38a221a740c284b68fb71f1c3ed54a18dd2177c26f549f83ce079414f549d89f61b740ca87bea93711d4249547f85ce51faa4cc6510cc6157aa4bc4fb084a5256900851ca92715342a0866ea9230fe41f8859d237910961ba8424a91f036c0d7548d89aa133c25b548b836e52268e3851ca90f13ec27e8bf8a2130e041c78736a1e311ac2185051a1e241441ea9108a0bf0f7c1ee905ea20743d482483e32205521690384dea90713c48d65481829a0bc2a3fc581041d51f610e823ea8f70e34153c6950a1e1c5a151c2a7067e0a8aa34c21b063135de35494689aab51ec6bb83231aa951ee192831f1b4d51e60a78492a8ef086ca3ad331054151ce33c9160a8e30e3438c546fa2a6501aa36c5a9045d51ae23e8132a8d305ec18b546786f614243845423826a508a957c54d255d519631793d6a2b303b48ac54638d2e1c5aa30c2b706420b6aa2fc5810afe1bfa212c4fb08495176394945b8cb21beaa2cc22724f550ce2809432a8af18d4999545586de1c1aa29c879280d51461af864322d9513e0fb82bd05d150e6272850d0e3e0e248d687170e3217d4a1c40c981a60322a26c253071a0a92a25d099063151260fb82e8a88f167c2e340c9819200a2a22c1f7047d510e15d82eca88319d40af8318a7ff14249ff543f8e52139437d543d82aa12520dcc3730a06059c33e81b9060a50ee3e3878ea87316843a0543790f61c22a1ac479026520463c48810a86719e438354318a0e03dc0dc542f84f250b62bf820ca857053417654298de609eaa13c1f705d5509623a84b4a84718d4176542180da00a2a0fc7d50a31507606b827c8f231e44225541b86f61c1ca0cd14d036d505e2d086ac900314141fe8800a82b02dca09c5e504f950463088708a81f21fc8a986ee90031c24400844aa81b0d1413d540b88ea1242a04c63b22d9501e31d9332a80b45ec8b641a9818206a2a01c37f054950063438706a7ff0dd4212c67b0e0d06a61d481a927fe10920d4c35b018204fc0d453ff8ff61e129fec5a726514fee2c08208a7f3103c26f53f784f24fd612b8600a7e7154c30053f182be19d418b53ef976e030459553ed84360a7a9f5ccaf0c2233fa9f4c57b04114f9e6748e2901822e129f2cc8701ee312a9f1c57526f54f862bd933b808a082a1f5c3eb2675479e9c982d323cd4f7e2bc93d0a7bb014403d53a3a7464de29edc597042d4f669d285b4a7af04b4163523f80da48fa9eac031248a4eda9d1d3a30f3d4f4e2c585690b614f462cc86cd0b914f3e2868716a79b01bc99353cba74a16ca908c4892421426e24e82f3213542660369098a793028c10993c781f24f160b0873ea7871d6430f885aa7831d8c04152f58a9a4bd29dfc57305ae01ec3cc81f4a77b08e410653bb8c560b1a9dcc04b0b020b9c10653b78ad24dea903c0af240d4ed63dc82b0a76716241ed80310ad24a6a2f0c5e104b94ec62a985430cdd4ebe2b4858526ca4dea9d6c02d00a201fa9d5d3ab0101463e8c783aea7571d6c8f0937aa75310441d753a78b624e9642193a3a532020a970c56725374a6c2d852ab8b0a10ec95544c180d64b82211c3b1075e11c421187fb09814e8608d8106a5c3046c970539f84d20ac29b0c23926c120762c8881ca73b06ac089927ea737164441c539385a64e4a9ccc5790d9a171a9cbc411272b15d41d7538b8b3a4e2a9c9c57303e94c062ba9300a7230554176538f8812178a9c6c2bb062d479e8f38328a7170f9c944538980e24d829c3c5ab04614e160169382a477163c02b802d087648ea9c1c0510fd64bda9c0c3d70b614dfe3b280c2a6fb0f443d652aba5560eea9bdc03704d248aa9bcc03d05a207d210cc05f05ee08629bbc5810419478e01f83d303ea478c940537585760e1418b5373856221042da5371898612da9b7c54123b14db606b8430a6d705548ab536982de04ca9b3c57b04154d968f0883f0b610cae8f3832aa6c70b0418b53618b3e15ec9afc233046208348ae820aa6bb0cfc13e4c5f808a081a21bc31905ee317a218c431098e10da91fc29d0b4a472284cc29d247d425e84c9096a5e74bcc920535b8d6e11fe23f862f02650c6e18d9070a6b319242af52b39046147218dc31b013642bc959843d15f94d5e28e93558f7e20923f6c05d25ee0a3c3f6535385760ba29a8c5a904614ace85792b30636026c18d809f14ed4d3e12d855ea69b20fc2d7534b851e2a9a931c5a124c542468489240a36715b4051803904de030c8d983aea69316642bb85c8a56742b403492b2a68f105c91252a78d9a4a9a9a2c38906a14d0e2d191bca56710fc8de85a321694a562b286c10b65490601c9294a42315c41d8509b84324acc1de47438e8603ea574c28b24810c6e574831b023a2baa84cc4a52171425621e8c729a6f02bc0714ae995d242ba686cd3702ce3432843c23b00ce0282830c59b0d924bea4e4cad102ce2c323b7c533075d1d0e3b787428637) (q (ReplayFast.packedGroup 6 0x1b24249866e9cfb06645a48cb50996136473e8f129deb132c26e84350332136437f84991dea32d45a48ce519c24066321813f1e353bd620e8f8b1f8a3c3416a8cb89d9301e411f48d184de0d2c13e8c36909b09bc0f98413069609f426e84cb068e2134468804b0af64fa421a82ed185e4f4420e8fcc91a3166411990991dba028c468484d83e608e44268cab833e066c14e810e909b09bc209802b1dba028c426802b27b92346137802b203221363ad8767018610747a4484b883a46ca2f7c41d19c50ace42687e7075d07ce1a582b30506104c13e85ef005623440f98e77008a3ae4a598eb10ada212a424d1e10f6d07ce13782b10f6e21248f092e503e63a0c0228f4891a313742658ecd1d3a09bc21a8fc1083a3dea425d22b0ec34ed43cd45ef86960d0415982a1054a104c141802b0bde212c3b08eb907aa2342425c84b00fd17be2f7808310971d743dc82b104de3b022f7c057079e234442585ef1fbd23461e785ef1d75212e13782b10f6e21249728fad0bdf16ac94442b388260d2c13e88d129663bd465582b31cfe17bc7648f428bdf234465582b31cfe0d2c13e84131dea52cc015819f0336212c8e490190eba1ee47de85eea04713f4a455019810600ac26e84d3099613641e7807b00ae014c7a68f2102f64872425c5830b56167c7a58f5500ae158c1ed929a8bdf043c76e42b39d820d2c13e841311a23bd42e994b30ade07cc3cd884b0be2106c3dc8fbd0bde0ac4159828d20321044a59819f0336408c0878eeca0470d2c13e83910dd60664269834127ce4fac38d88630e321a5c2978738a033067c0cd8edf1ee23fce08d810499570d2c13e841311a23bd4a598cab1d6215bc2e9802b24561e6c42585f11ce63f6c754828f012630927edc19f033640aa655c4cb09ba104c21a834b04fa234477a85d32966067c0cd8cab0ade07cc3cd884b0f724b942f88e731f7a40ac7734fbd851e0ac2655c19f03363d2420e8cab185e0a3c04781051db93dee0468a8e9deb52cc26e84cb1d9a3d6c77a84351f8210746174ef58ade3b340f9879b0f3e1da43f38ef49eaf043c77c4ef59d9a00ac26e84cb033610d47e0841d19562ebc1d78ef501263a7277ac4dd09a6132c26c83d507be0f840618fdf1fea4074077938b1df12346209834b04fa13740cc84cb09b2012c21a88d11f823b3478c841d04de2d2461781fd196a39f609f849319c124fe2cf823091a3132c26e843508260114015834b04fa24fc73e8eb91cee15b44688eb50462160c2cf94b11d8939f61378c36927f012c022802b03fa24fc73e8fb49d930a342c8805505621e8c10b4e7d84de066420e856d25ca32ac5a48cb5109a0a343f383af076604fc7838e7d04720f8478b493f808a00ac75c8e770ada234475a82391d8a1614a5848d1833e066c146859100aa085c3d59299021e4f747544413869609f40ce8341033e104c7ab81e303d6239c014893f11a209bca5c8ecd1d6a0a8474dc28d12d523461d184cb09ba10d41a5819906823b248118fbd1fb63a6c1508f7b051a257406088d09d37163c01c823704723a6c80c83d500ae4b8249fc34b04fa3d5c0cf819d03c600a426584dd086a104c1a08939127e3b248118fbd083222647f98ef5296a046c1524ef5851e046c77a493f869609f426584dd033e06747ab843503c600a40f58413068252e4150893e9eaf104c1a5827d033a0d040cf94c329663d5c15081e5128a00a27abd4b3033a067ca5a94c1127e408c7ab828d006e3dec0f294bd005124fea5a819f0336043c0ce819f297e079449f8028a98352d40cf819b1d9a0a3c0878ea8a9675304a598ec8a98713742658434a98309a41378f56a97f52fc147828b1ef952fe26e84d30996136476f828d1df14ae60cf819b021d3e767b4828b1dcd239e0ce819f2571104e209834b04fa3e7426e819d0996067c473826b04de3ac40f18029086a52fc73989e6a97f09bc1d18ebb1d723ad4a5f80610b2e24cc73b803307aa4a42a5fc5550a9e52ee1a5834124514a460cf819b021e0a0c94852b98416078c2a3802891cf0d2c13e8f9d0826132c26e843511ce463449c811b1ce524ee1b68392927306740cf8939127600a2739ce730836105c75c4e739d7e10747d8493d822e4632473c34b033a0d040cf819b053e52d449f8029127a239c7398938927f066c49f893b11d239ce07b8ee7083a3aa2499c11923191ffe1a583410c3a0a7c225c11b2319104e0ce819f1d92104c01481e31eae09a41a5827d1285104e1a5827d1f3a3dec764860d033e066c1d18fbd1fb600e42cb806108263d5c13485752456112c3cb44139ef60e8c7ed80610b2e3ef401c8547033e066c1058413203208f474d83d500fe1d64225c61f2576085c95c8ef488273dec1d18fdb00c2165c7de80391ce60d2c0c9819906820f4c2b3902929761f9c3f783b1075e49041dd83bd082611c427f87bf0ffe112c076828b053e23440608932a97701842cb819f03361eac42192f1042e4e0477a82831fe640ae08c8104a05316b41234f9d833a067c0f285a500520e8c2a3855529763b247de8fdb007252fc7ab820b046e08e47ce8e9b20320f8402b85890ace01fc94c88430b661afc30c902b0e1640a2a5fcfbd007209a4a5ed4bf20323ef42ba826900720e8c7ed890504763a6c1ea94bca97f22641d18fdb1f7a) (ReplayFast.packedGroup 6 0x40be77f8007033e06742bb86050aaa155c014860709961bec2a58e8f04120d2c1a085cb0b8e08fc3658ff3054a40ba9d0c3e71e8a020c3ad91e127263f149f18ed09dff067c0cd93a11dfd3d1675b8f8f1f163d1402b857527553bfe1a5820906820a9400385770c0a152c77f8231278352fc6254eff9dfe0f9c104834109a6001c30386f30e32067c0ce85770c0a15542ab80290aa6132c26c85c5278241848fc823f009607f4a4d866ea7830d2c1048341054a3bfc1f380070c0e067c0ce85770c0a15542ab80290a96134c1a384d9033612cc8178315047e06240258190a05f0d041a391b5239240bc0264eff800e181c379819f033a15dc30285550aae00a4015854b1d1e08241a58341068e171c3648eff236a01347f982a5239240be0c583169fe74e2c8ea811b15d53bfe747820906960d040cf819b05423fcc77f902f1efa3bdc2ca93c09dff3e242c88eff2783014441c87ab253247748ea807ea62311748c647ff868e4fa43ff88e6a36b0d1c2cf82390b924fa447386590fff012c1764209800e17643ff91b50aee02143018411278208249888e771cfe3a0c13493e3006e1e6c3b485ef195639ea988c0070bb215dc3018085278208248ee93cb23aa4c429e5c031005a3ac2988c19f0336001c2bb80850bb2180c9e093cb08ba041c10484112622015c9ea8f491d7209a403f8ee70eb61d9c2f753e78c321c74a3153d5a622015c00385d90aee180c04293c10412104403f875b23560ebc2ba8f4ea797001c2ec8577010a180c9e081e50b32132c2e393cb0df61c7430c53cb8c0619244eb855e8413166411c8208a78316642698341099618649e585c70e3a1bec3648716a62347747e951b592d23ff281cc04b28fd08260f184cb068e13644738209003252642af86fb262218ca3ffc9690ffe3ff280cc5990c311ffe2cc80070bb20d2c13c93c109a60d043ff91b5207213642cc834b04f2001c2bf81e30bb2132c1a386cd092218cc2af861900321b342cc8007069609e42bf85d90e3a180480c91650b964f4622e88bca36b477426c84d3096616640ce857f0bb206641a084cb068e066c2e485c7047207e40fb83152796062430086190e2e1bcc248815d03211ffe2cc8007069609e42bf91b50b9208e42ec85990ffd4f2e1a58341033e066c22e861d020e0a7a8dac599000e17641a582790afe4f040cf819d03c613740cc8341099613640cd86cb0d920e5c24886fb0c024f2c014901922ca172c8da845d03b140660ce8199041a05742e289cd13ba25ec80c88d6a79716640f1801925a54f061e7932724f33a3c8eacfb507aa3f4a4b4d27912d20f3c99391d5276b0f847da51d59d0e0f4c74143e39d1e0f8c7f64969a4f20f3c4b48e8f07b63b047e9900523aa3d3c7778269276e21247de4969a4f23a3c0cf819d03c60f3c1f083db1d723eb41d1802912d247561a58341033e066c08791d5251125a60258f0d005a3f041a5819906820a9477380a300a20a3c4b48c4b16b625940fe8d07026e1cfc9d9c75b00f549e693c8e8f261b4e9494dd005262a3ed293cc0071d1e4a6c93c930d1f6a159c7e985a32626403c7cb85870d7e4f2a986c5d90afe078c26983411fa60e8c2d1855f237a186434f8716a4f33ed4747930d253649e4016805700fe1d6c8d583b50b5a159c1d7841107ea404c2978462a4f349e4003529b9d1e3b0494d8f4ea61b4c3476053ad85064ae2986c4dd099610bc2d68fed1f6a0fe420c8e08a5bf3eb48d98f48a5374f549d7805500a240147b98cab1ddd49e693c83a3033a067c0f1857f00523ae4015804b1d5a020c3ad92992356210c9089315256e3b4476685870b1617647698eb50c52492a93ccebb0b12015c75c803325c148767588ebb2367015c9d947ed8146111c3f650398e2e186281bd0370b4a16847c25037a05e16a47be503580ae0ef27d4cf9f1f4a4c4c7d45033a06640b481a9313206d40ce2be9033205e4c3481c50338afa18a43f090331f1240ae2ec924a9fd33f947f487e11fc5273e0ce819f139e27440144f7b840609e277ac19d033e156493c4ec9833a067c96f4e7388322a3a003c0072001234617983290d721722209c05300f5001e209834b04fa13742658ec1000e10d446880911f6a09bc20e8a8e91a3132c26e84351d8209bc4688e731ef523460918466800f001c74745ef8146030a219d3c10fd1001e0038ec084e3015c0cf819b021e0a7475a81f38b2e4a42003c1f3082600ac1a5827d000e10cc2f7805704e2234477992b9053a3ddc2cb929107aa3ee2468c0570ac60f6ca5b427184e23ee41ea884a84e3158c1ed858904e24eb22f7c02b0bde09bc7eb88d10eb61edc158828325724f7477448d18ac646ac7d6841d07c20eba2f7c4dd0996168c8ec83cf086a2344225826f0bde3b9a468c84b1f6910ce73984dd099610cc1a5827d04de338a426c3cf07c64f347eb400783e6104c015884d0ade4dec3cf92991dea3b242b7937b0f3e4a643cd876904de00ac81583cf00f6001c02880c308362342815c56f26f61e6c3b4826f2756001c73980c29deb213420991dd0ade4dec3cf929900563f4c764c05700f539f67e983d91fd9234677693cd1fa12136137841300560d2c13e84dd0996136442688d11d92012c2bd81fd086a3bd473e841d1f163da402a807b0eb2187c92a8fc90c52)))) (q (q (ReplayFast.packedGroup 6 0x176430e85991d923fc402293b7215d08261a58341022e0a7a0d4d18d1ee23afc03e834b033a0d040cf829f1dda0a2c44e889b0052011413c90af04d22a1a03ec1a91fda14d419382ad12d206a4104807d000e09c422881f308323aec225853883e73eb402b843b087a3f0477385d90b32187414e81f31ed114e63f58eba84e314d410485391d760f640d482ad0822001c4b4807d0aee132c92b85830b1e165c2c98ecd1d6a3b4c2ec827103ca4c4c3008125115e1d0229cc209055a106429a8fad07b206a410483f11c2114d61568e7708323a0a156c00712d206a4104807d09ba132c1568e770a7239fc2178e830a6a4be40f1819d033e279c01481f9190114d674383d10072067c0cd8e9d0876163c3f68c511cf62014401810f2356213c1418535075d14e61a581eb04f20ab473b8269000e25a40d4820900fa2dec7438e9d087648b466f42ad8352082473e8209055a14e475d47eb88763b3229cc057064e3ae403f875b0eba46ac40383af18a214cc7669257089710f41388ea8855b25a40d4820900fa001c26e834b099600b415681eb089609e42178fad25f248ec7e043f383ca08fa156c1a912d2082403e800709ba0d2c26984cb09b20ab413c8f4d24763a52156c539005a06a40038969041201f426e84cb085e1fac1f982391eda3e3c02a807f0eb61d643ae87670c3e1ee42f7881d05591fae01680570fd625f24e2cfc116723b9a4bec05709ba06a4265842f0a7200b44b4820900fa001c4e2807f24761d6c3ae87670f7217bc78482ad8472078c0ce819f18e217642cc92f90c3a07e40fb8283005225f415689c7064a17144f44f0989ba06a4265842f033e066c53a928b02492ce684c8f68938b00b44e28b3898e313741a584d30682132c26c819f03360a847ab4b3980ae00b459c4c518876116259cc19f033a3e2c0f1819900fe30bc59c89190eb600a48d5804b04060eb4784813f18a1271602b82391eca4cd42cb92911dc514e604187590c3e1d6c134825f005a06a40038969041201f44e28c71247614e474acf5b16f748b497c4539a4760e748d5825f005a13740cc84d30996136421792f91f820ebc29985390ae2495c816843d20723be478c92911efa08e45bd4c71a35609a412f84dd0332132c7a5842f1f5a4be41cd83af1fbe14e42b8881d1fc63db481c82391e1e2dee59c80b91ff127160d48969041201f426e84cb00ae01547b68f4b047210bc1f9c3f118e101f626e819d0332132c0cf8ec51d2a3fc47eb802d07b20e7402b8f6300fa09a47aa81e3085e0fcc7dc8b7b138a271c05c802900963c5c9668ff9a3561cfc09c83ac80fb3b1474a8ff11fae3d8c02b83d9005a13740ce81990996067c7fc8f5503c610bc1f98fb916f6336c4e380290096080c78b8d71027e01f492183ac9ff33d8c02b83d9005a067c0cd923b00fe4eac80e875b0a661d9c2f78ef32522043c14e8f769ec710647dc420992d208247fe444b87be112a7a2c6490c6508261e482089dab3ed41ef8fec841306a474784dd099610bc1048f451daa020c7fc875b23c23f3420c93e3190208e47b14f459d8206a47f681a91d1e1374265842f033e06741d1820903ca00a4015800723863e2c041875b23c24b6c11c804b23523d148dc52db869609e47a4860727261bcc7e251c386961064640823904f23d3c1348ce29fe714c41cb81d89e8b05ec0c8420984123a3a77fc42f0c0908261048ec0921301fc924881c841308241e48908987f4e7c7a44b3580aa4b6c40e4909835208242ce80070aee0e8c26e834b033a132c1a384d9033e10bc48485d90c0a180413c81e30052157c0fc93490c9218cc36586fa921300b47b9805500fe1d6430f881d2009112e9f1919b260108260d489691d8a3a547f88f771f720154016841907be01fc3ad87592356187c1d785331072085c9d68ef2835325a47fe8e8f08960d2c1048341054a06a42cf94bf1fe6312a0d4cf4508960d2c1048341054a067c0ce81a904f20c9c0f180070aee066426584d91dfe3fcc11894bf121200a4101804b092640bc02a8b35187e01fc6238759027e187c78c939b1dad40be75a8f7d1eda1fb476f4909a97e24227f9c20908960d2c1a082a5033e06740d4827903c607e411c8029297e25aa77fc1e3033a067c1d183e71dfd3d160cf819d069606a413c81e3000e15dc1e791d50746167477fc02903f2172a66ec2a125710c9e01680331d7106a6104834b068206a422582a4835308240038e8f03520c9c2bb92b919ba074c7a294bf1dfd3d161a0859f0b8e0e5c396846a9dff2a8c8ed91d499bb06a41048e8f064e477466e91d51a59337677f82ab23aa337277fd1d51b950c9e1a5834108ba4c4415283271df72ab457087ff85562a52193c34b06820a941f383cf000e15dc1c88aad297e167c11891c90b8a08e41cb82f327963d14041875f0f9a0c9c16487ff0de63b468e186028fff0f3c9e593a08353001c30384cb1dfe067c0ce85770c0a15542ab802900563a3c104844f0bca0d2c0cc834109b240bc8da804b0ffe07f415084991da23fcca5f8d2d195e2d6c6838d2f035234fa768c3cf07ce4ae4041875b23563bec75c93d51da13bee77d93d51f823eb49c28ee69df73f8c81693851df54f569088f12a05f001c77f819f033a15dc30285550aae00a40158e8f205e0f3c9d0d3a11e9d) (q (ReplayFast.packedGroup 6 0xab62238960821f0e8c1a58341021e0a847ed94bf12b20f4c7b68ee91fbe4bc43d18fbc821f3b2404bc34b06820246499829f258d023e003834b03c6155c138405d80ba00ec03e834b0122078c13c89030fce023c134893303ca3ad41a0949f1d520a2c483408f8332232c2a881e31d62030448b889108ba4764047891281230d2c03e8091008a09e401d80970086048c0878ead04d229a2087c4d90996010c2498045021e09a4760410f83320d1c6198b33027e0ba46134097808a3d3a048c19d033e249c014408f87a63d2a02ecffd007601f4003834b068215dc1f685cb0b32167c1508fdb297e0d2c1a082a102462ab201dc07d000e1374265810f085e023c2d2803b00ba3fc411d80910465017603e810f03ca00ec7d8819d033e017404b804500520e8c7e883d31126026c48a409780763afc047805d00fa3ec400385d909ba132c217834b0332136413c88cf055a30bc021884f185a0ea43028c330afa126202ec07d021e0794003808f0bb21374265842f069606740cf823704f2024c01485470c0900ee03e810f03ca06740cf803b00ba08ec11b8097074608c60498028812f025c7dc8f551fae106401c82690aea48ac1e8919b075d025e26e84d309961364118809724824bcc3f485890e964edc7a640979f5a3d242c493b70ad24d9202ec0970ec20174118c3d707ba3eb202ec761012e043c04785a504620a0c01d860d042214e47d689c50b120174051843d25d914e60cf819d021e079429c802900761374265807d085e1064456809b138d14e63b08097021e1374265807d085e023c84c803b0696011413c8539083249043f287e9100e1d2c22c93b71dba10f47a54761821e01f40f2808f0b4a06740cf83a3005202548ec4539808a06643f3884f1859025e003810f09ba132c217808f0b4a08cc7fe80918b4a17642698341012d00ee087808f0b4a001c2ec84dd099610bc2698341007608cc0488ec5012f15dc9a493e70c010246087808f00764264754807d03ca3ae40ce819f07ba0244022802907463aec21e89cb013622ba048c1e51d720f74754819d033e024401483a31d7610f448d409180863ab475883471d6e0ba41688c4f012229b201dc07d021e079475c823b046e3b1475b8eb1012600fc2b383dd033a06640cf802907463aec2c49381107e46ac8f083b103ea00ec24182c902ba3ab2047c07d021e06740cc893d0ec208dc7f6808f1d623b147668eb91d6e00fc2b483dd262a20fc8d591e1076207d401d848305923ab4021815c811f01f4087893d0ec208dc7f6834b04f21374265842f012e212404787e703520f744ad408f89ba01f408784cb03ca10bc49e8761069608dc13c8fed012e001c4ae808f0a722a42424cfd71eaa40747dc843b04d2106466f409783ca06740cf83a30b5600a404b91d88ec324f403e810f03ca06740cf88e710923afc7f8890507464e1c0148283008a42bc3b093b6920b24f44248ff11fea01f47d88ebf033e066c7e883d30fda2414776484980fa043c1a58341033e066c42480451d9224c2424c07d021e24f447384dd099607942178007069609e44ae89690b564e1c1418ec1109239cc04891d890933ee47a48c3f10924eda4b4c4dd099610bc61885398a7225a420c8e730122336c1e883dd1fad25a67d6843b1f8125760ce819f0052151c2aa860491cf097c473895d119d239e02288e692bb1f9c4ae83dd1d8a09a47aa495d8fce3b041348f551eb61614979495b84d210647aa8f5b2122314249ec07d021e0d2c1a0819f033608ec2cf893184620a94482c117020d233e75f880384d242ba3f3c8031d71112e0bd869d062d043e087918d021e045c03e41a989ba134c26584d91d7609a47a6410f8696112c087800706820a7c48281a9297e08243f588cf276e1e7c3f392411f39233e779828b1eed1fae7a1828b1db908262ec92c4835324141a0834b053e112c13c8199035224c446780c1245a256a0d4c10f06820d2c14f820900fa13740ce84cb033e10bc0d487eb005124161a0834b053e0824087807d1d763ad4754828b120924e638e86fa920b0e8c0ce819f0fd63b2401491d9120e027444d47eb89ba132c21787eb154a2a9c5358451012e2a8a3f5c091011e3114620845118850826087807d069606741a0819f0fd6082414f89051d6a3aa421e828b188a257c553808f005124161a0834b04120a7c26e87eb089609e4087807d099624f42178905083224e44ae826919b60244739495d9e8641bc76e8597087a028c14592ec927306740cf802912722784134843d1db924f61e889059e923b9c7b48269087a0a2c656484f812e02445198a75018229a2402c34b06823372401c2691e911fae2aa834b089609e4003854709ba132c77f444b821e01f400384dd069606741a084cb033e078c022842f1d9200a40d48209053e112c3f592c7297d1fae4ae8961083214d621e8ee688973ad4754843d05162582104c93d00f906a61d1807d1d763eb420c88ad022e0e8c7b6834b06820a7c774828b12b9043e03e819d033e043c7e883a30352078c0228028835306a47b88ebf00fa0d2c1a08279215e09a408b829f1dda0a2c612808f2969043e7b8807d0352082475f807d021e001a156c19d033e240c482802884e309e4302410f8b2e01840cf819b021e3bb405192bb15d21e9422391e11fea) (ReplayFast.packedGroup 6 0x14d20edd0010bb2004402486df03b6104406a8423235620e496f46df8092004405b84dd09a6132c26c825f01a6108c8d591e110563d340c98f4888474b34082c19f0336015c02a80511eda3ba414e810483b7012402380b703b60ef63ad808283b740048f081db1e1a3d242b481f50c0a0b5c2be8fc483b746ac80081931e1e48447f1857d0c09064e2b3839b0326015c2c4807f24ae1d6494c922f10860ef421186df0dc239b40ed873c921303e448489e11fbe3eb4534d3a52629278605b819300ae162492b807f0eb61d6494c91ab245e210c1de89e11cea3f04211c4ff0b12159c9c083af07fa108a4f0d001088e10ec98a91b313c2012496f49e1926606640cf8ee701c603a408a8277215d24ce2158fb0921340040cc819f000200ac019802f1f823eb496f8f0d04ee51fc0748fc5085615949558fb0909b04548c6483784ee03a23b3d3c300fd043e123897c81f3001c07c806d1ee6001c07c806d021e2784612876700d6013c2c58837005a21347574837800e013c03f87590c3e4b7414690048ecf001c0278ec51eee40740168908821f278461280f920021764003806b00da27840278837021e3aec7b68f2b005a01fc3ac861f25ba4a34141893d1fc9043e003804f13c203e4036806b200217643b388370b12043c7578eb5109b4a8c75b410f833600b403f87590c3e48bc4268f2325ba0a0c087484da002176441a884d25ba0a0c49e900e909b183480090371f0a4c4c7c448379fae3b147bb8f33005a165c41b807f20421d64499893c8ecf40042ec800701f201ac03689e1109a29a43b38fd71eee3ccc41b893d20411d9e4f080f9109a4b544f080f9109a29a480085d9000e01ac036893d0ece3db4795928d1fc91d9e00380f900d601b4027876694d3001c07f807907ee2baa426c84d1fe20f6c7e847678ece00b45348bbf1eee3ccc41b902094d30f6c03f8759253248bc42185b514d23c8c796920f1e7929a641a900e8ecf3b147578eb51da60f6c41b40f993c203e47e9453989a60d041a384d90c661bcc38b40f981f2001c027853907b616245348ec1005a01fc92b875b0eb24a648d58767245e210c777800700e240042bf801f002200841a384d90146111c5cd8f370bb21694925861d0c320874106820b04be030c20886011e82526438586329737013c41a8fb5042240dc2c490010042159c1d783b10822120c7d4903720024a548194a69864e3bbc1ed8007009e01fc3ac861f25e23dca41cc567075d14e6003804f1d8a3bcc0168bbf00fe1d6430f85391e6601c47bb8597107114e67798ec5000e03e44f0807902be01dc8008011177e1fb480e85a50bb2013c2bf801f004214e412f820b121f087430e4539a0021764051802d099601fc3ad87590ece48bc061883508224084156860081f32784003804f06960d040cd924d2796309403f875b0eb247849178a69073a14e4141829f044e01c410e80f91eaa3b147798f3303b64eac13480a30e7e14cc5cd8163077903e61ce8007009e4f2c03f87590eda48bc2c483bd23663b747588f21014603e40b18167121e1cea534cfd7035220ac7a54539800e14e403c8243044a013c9e589e1184a01fc3ac922f185a29a48d98b7a985b001c02793cb13c2309403f875b23c23d5476293e31f7130967e98bbf87b63ff25bdcedd25ee3d6a59cc44724ad14e64f0924d033614e461b8ba504d24f9476e4ae98d5212f24f0c00700ea01e412389e094db3ddc7be93151ed129a6963900093c3001c1a0806f069601d414f93c10682001c037834b00ea0a7c02e9000939f168c30e49c586960d0403682a5045d25f6024857f04ee082a4b4c11d010e001a4b0c0110082001a4aec42b24bd0a4e14984471a1a2efa4adc19d033e15542ab8028927b168430e49338506187c10b493185160bdc9ee92490425245e3b4875c92270d2c0cc819f01c6039c024827a920f0f541dd4905823e240e02080a091cf06740cf81e500ea00a2467c575007e491491548cb8226042a456c4a513d9229e1458aa4913314240db489780de4ae2426c3d910990f8e1f192e11f61213e7fa881d1ee121261b286f08fd3059c3438f3c8fcf45441c947a38ec210fc21e8fde8f3701d49c3476189ba134c26584d91dda3be421d8ee88e9706640cd81d88a930e440ec4539a43a3b12156d3130e8109c61468d1484630a3497f881c821f046c085408fa43e050203ec43f154d01762d192c680771a54259400780fa001c04f805c800f001c03e805d069600ec13c81f91d9207ec0f18ef5011e17dc2af83a3047a08dc0fb819909a60d041a384d9033606340c791bf01220c4c25a89cd11ae23bc4bd8993139e04fc0b38f00807701f401d805d033a067c08781e3008a08f401483a3033a067c0918091114d043e03e803b00ba06740cf810f0fce048c44b88990461043e7608039011e3d3c20893e304d21e6c3b485ef00fa00ec4998eee812f12dc99e408f80fa0174049808e81233ed47fe83d31fa5023e0ce819f011e151c2a48028811f001c03e805d069606740cf808f00521554048823d04e102460cf819d011e00a42aa80070c0a067c0ce808f00520e8c764800700fa00ec02e834b0682097c13c82370122043c7d68f69012e0a847e08fdb051a0ab4773409186960d0404883a31fae3ddc1a58341054240747ed828d1de6))) (q (ReplayFast.packedGroup 6 0x4b0c7e646e180ae01fc3ae87b90563097c15846df80ae01fc3ad91e1076a400491588cf0a663ec40f992568d6b400400b81130332067c07185ff01c1156e0109252884716642ec85590ab6108a156c5d909960ab2117c0072002000400b822f079201ac03685990bb2015c03f8759245e187c30e861905064f6c79188351f0a1c2c7c443c98b3217641a583412452001c00f85770b3200842ec855f068e13641e493490d6a18cc3268649277a493430146b5803e15dc2cc80210bb24b4a29cc0a3278d0f262cc85d9121e001a117c05700fe1d7c3e68759245e187c00b9001000215dc1a583410a720a941e4859f0d6a14cc2c78ecd27562dec11c93bd045e0b244688f9e8d6b495c80284471ddd14e602b807f0eb2187c003806d200a20747b944338b1e165c7be43c9876a40bca5f93da8327007c01085770bb216642af85c70c32134c1a0834709b21a3438b93990c6500ae1d7919b2455005e00880070092011c0158193002e475421983c900ae14e435a86df01020ef43ac922f16f51b7e7e093831dcd1ad60088007008e00ac78c93831dad14e67cf93831dc50ef692283bc87933eb47878f4b07923e3a29ac11324b50eee3ad875923c248bc1dd85330b1e48ac7ad44338022076c00340178002005c2cf8011000e006480085770bb210cc92540178a72064c0088007002e006480080010aee14d40088f691eda0f540158f7d100a163c59c8ede8a73064c00880012002084402a91d50a722014a5f86b50eb2187c40e82170b2e3f7a35ac02b010114e60088007002e00642bb85358bb216642af843383ea176400b80190847132c30c82ad855a14e21f1c055042201fc3ac861f245e207442793351fbd07d630080dd0c05064e000801123ba00440038049032607d47da8f4f1f2e0f262ba93a2877b15d49bc41f5832600440038049008e3c0c78685751e2200ac00090010332020c3ad91ab23c24e54915841104be4be40738011000e011c78c834b0682044c1528ed7051e1fc20c9c0110792000600093b51ff9043e090895c820b10443b740f983c60124014400180023ff2042c43d24ad00be2ba80330332067c03f88cf0eb6097c8d593a901d1000607c8079200200041d1802f020a000407c9001021e064c0fa84230326400449983a311ce32ac02380491dce3c347a4805100fe1d6c9df91e1010a3f120fac0f90002043c1d181f511ce01241de41f581f20004082810f03263da40fa805500fe52fc1f14193809e01d4037807f1ed24f0c773410f820a000407c9001069606641a0819f0326043c008804f00de0a7c219842b00ba03a412f827700fe233c3f583e2886710cc7b8410f8326041400080f92002043c211c5351ee20154211453586960d0402e884d053d108e2c5842288671d9c7764423a0020d2c1a0805d25220a7a087c1930ace041407c81f5297e043c028807f07c71d6494c861f10864b74536410f9dbe043c02a887c83eb01e4076918d021e04542c28f7100aa0f8a0c9c0f900020e8c47380471e2600041d188e701f201249d281052002020c3ad91ab23c214d4908819320023d3c8048085905615f412f8084832701d41d188e7009201e41a5834103260a94124879a832703b498a810f89ba134c26584d91df221347fa4105800203e408781050022064c0fa8cab26190ef67a485691f8216149d341f58092011c1d19001077a3d247868ee70ad2014403f875b2532478442181f50b620b5c2c385851f8a3f2436f8fc0877b0124023801708660ef49d291e10ace0ec42419001256e16d42c386b908463c0c78f81f5059218fc78d857d0d69108e2da86b9256e161c98a91e10ace0ec424185ab0746400490886e103ea0b2480084cb20124a6c211900e8dc33d6c7b08f5d0dbf1764314857d2495108e2ec860b0fc21d020edc1130336496a0c9c08301f204140248047002e043c00092991086064c0ed929910861d6c8d583a320023da45368f070bb2168c90892b71f02161c2be8f850c52157a0edd29910864f4a0c9cf491e86159c2c585b0820b043c00083a3033a067c47381050822064c0ed807f0eb61d648d5861f244a3d247b481e310b600a40378ee683b706740cf804f00aa00a40f18f42832703e4087810500020e8c473807903d6090c0ed807f00a2064c03f41db88221d6c94c91ab108648949e98f68832706740cf804f00aa00a476f81131121041600083a311ce043c07c8199033e03a492f825f020a20ac3cf929900fe015402881131dbd0416800819f033203a413b83a311ce3d0c02a858b00fe1d6494c861f1086216c96e92b70209043e00083a301f201e4800802f805600cc01888e7005d04167738283112d00be0878f48800303e48008199033e24240828001005600cc018802f1f5a16240c992df1e1a09dca3f80e11f8a044c7c58ee7252a10f49564193a00206640cf893301d209dc7a74105820a076c800819300ae01fc3ad91ab084614d620888391265108e02b807f0eb647848008199033e03a412f827710563d3a0c9d0010332067c7e8842b12ba04540748ee904be09dc0288f4b00fe1e64415410583b6064c3ad807f009e015c028810502263ba20c9c0b7200213740cc84d3099613640cf91ab23c2108c912841101d2097c13b882b03263d32211d0010332067c96f8fad04ee162407092570226) (q (ReplayFast.packedGroup 6 0x136403284b50682019c1a58063053e40040c994bf009e08f4535404f800e01a4031834100ce0d2c14f94bf009e2a8c5558aa7076e06a200bc9612002134c26c802f01d20414764806900ce018c03284b5063600ac0488599002d00ae0cf819901c2097c92f841100560212082d00112c203a4017810f020a028402e83a311ce090202ed25f2002067c0cc80e10bee024402e402b8aea00aa082c96124be40040cf819901c217dc017806900ce018c082410f92c2497c800819f033203842fe85cb011240044b0802f24be067c0cc80e10bfa171c9949087033a134c1a0834709b2066c087802903b61b2c2598315031208bc39281f2845f066c0ce84d909a612cc1a08347062a06240ed819903b21c8c0f9c19b11f2281c4d087e91451076e0cc84d30682132c0cd8ff2821f066426983410996066c7f99001033e0664070925f0bfa171c0ce84d306820d1c26c819b0d9612cc18a8189133e3cbc7b982f705fe3e92082d4bb002d03a60cc819f04ee0382042cfad1f623da43d68ee680bb067c0ce8ec900ba22f4014405da31a0172015c03f005501760f28341293e52ec02e94bf12bd01763d1876100ba3f447fa806110d5013e1a58a8714d608f413c4017802e137426984cb09b23df47e08ff51fbe4df477c4017a97e0d2c1a082a1002d00be08f895c803f00fc2ba922a8003007c00091d4802f066c0858aa70f461d842238fd08003005c000807920020d2c1a083a311ce00bc003807300de0a7c1dd94bf009e0494553805d200a01e4092834106960a7c1a38313153e021421f8f2d05ee3e4a042ced905ee3b8a02ecf711dbe10fc7be404f8746005c4738f7300020e8c00b88e7005e001c039806f20020d041a5829f077607cc02e804f1e5e24c47cb405d9dbe2cd477b402f803e3b548008017021d007e00b900100020d2c0ce8341033e076c0f9801f0746239c1f3938b053e0174a5f89550052013c039810f06820d2c14f94bf12a6255c1a3807f0eb61d6430f876d005e207475a8edf1e4614e41898d0a805f137426984cb09b23b347be8ef927923cda00fd0010002005c0ed81f3010a15dc7d6802f000e008400f804f00fe1d6c3ac91ab0c3e03a40368f6d103a3f7c2ec85990c32157c30e82ad05061804082821681d3134c04284cb09ba13648008001002e076c7d6802f1d7607cc003804f00fe1d6c8f093e31e9a1d7c3e687590c3e15dc1e48fdf103a3db42cf8239277a27142e482c905e61ae41948f8e805f40040cc819f0856257408a80e91dd209dc028802f1e95076e0428017000240040cd822f03b60c9c1dc8f4b1f5a00bc02780510a6a3ba2193c08503b608bc00b90010332067c7b68055064e09dc7d680e900663e3c208807f0eb61d648d5861f075a0ebc92a84830ae23fa2193c1db010a3db402a822f002e3d2c0178fac83b708bc1f181db0746005c473832700aa014476f432786820e8c00b88e706960a7c0cf819d07c600a40f1895b045e00042ce861d064d0f8e117800120020e8c00b88e7069606641a0819f009e01cc037829f077652fc193827701d21044211803300fe1d6c3ac91ab0c3e0eb41d783e3090614cc95382171f11108e7948f691f823e2c2c892a287c700cc1d785330ae2085c7c043bb8b3a4b1a193c3bb064e3ec44278033251d0eee0cc819f1eb63f0401888cf00fe097c3ad80e923564e5a193c199033e0c9c12f80e908220eec40e87a70f56201c94c845900fe10fc0198ee687773d0c7b480310fc64e52193c2311e86233c7b4422f864e005c0428007045e48b4027801f00424004000857700f23aec016807f0eb2187c1f1806d1eda20747ef85d90b320eea1f1c34b06823ba409283c91fbe1e8c152934a864f005c0428007045e48b4027802100f20d2c1a088e700e601bc14f8125064e01fc3ad83e31d6a3abc75489311d6d0f8e1a383410626066c1f18f691e463b7c1cd8419014622ac52d93c515950f8e21983e31e52108c76c44339f163b8c211c419114d0f8e1a0834705ee24c41898ee708322b2a117c04f00423f4475f88e700e601bc0168f711e5a3bb44988f92810b02140168ec1010a00c4019822f1e910eee30c8601055a157a117d0010002005c04280330332067c13b83b901d203844998f690f5a044c77341f3806200cc0cc819f064e3d242158836810b015c00b90010332067c117808503e610ac4ae811501d2097c13b807f0eb248bc5bd88cf1dce4bdc7e041f3810a08bc02b83b5002e000480081f307720f8c03f8759245e2dec1dd87610f464bdc7fa43bb80ae01fc3ad91ab0332067c92b83bb0b1e097c0748411272a3f021f1c19b00da14d21dcc23912f907ce1a5834103360a844658433076a495c3b087a307c63dc2042c22f200200042bb85d90b3202143008603082210ac12f827701ae07cc800842b0b32176402b861d05060ee414e86df119e08747d88ee7087a29da1dcc05700fe233c3ac8f690c3e4f6a0f9c057215e3d2403f875b0eb246ac30f83af0a66495c21e861d1dba0a0c14e93db1e8502160008599200217641178057002e15dc1a581990682067c211855b00fe1d6c8d5861d05061ad414f924b0dc203a48da8411085607cc9ca83af1dba42bc299808483e7015c03f8759245e40042bb85d90b32156c1da8fb103e6495c1dc89cb1236164c24e85c51f92) (ReplayFast.packedGroup 6 0x4cca7adc2bb1eb540be2888185037d40b62d386aea03b1aa49c650098b521aba802c2bb1155400626184929ffb135c26484929ff307dca404fa98b323ea27fad1670725164633e84710a0616427f9c06300ce0a7a7f8c17728b13fb61a282e304f53fa6371842301d6144c2d08f329fc70b9c13b81ae9ec3080c7b04fdf8a9e155430c4f7384063dca7edc5a50c353f5e39083969fa3198c2fd86f89e2719d40af8f129f930d940d24fc588f61a3c3268e7c9f831b343974f1186f6142478894669f730f4c8254f6586f63d9277fc3651dfd3eb615d8312988701946214f7d816e3df2780c3651e013ea62cd871a9f4b07140854f9f8b9221cc2cd87149f3b166c3574f9386ca06943c494528903120426f4f8f8a060dec3b381671e213e2e1bc94329f13184471f4f8585c20d427c0c13503213df63a9885a9eef0aec34b83149def0d9477b4f73808209e27b2c253053e4624076860d1eca22627b8c2a5053e16947b6c06704653da6124824100ce49ba7b2d14d28cd3cde1c68f369ec71a5c2114f6181b209e27aec69d1eb7061418b441b88361bc27abc73d267d08b6a3691b7045a3d5603884b89e930aec777915d0dce3d2211ac513071e08d27a6c35922d93d2e354871a9e930aec8ae83850dd2257a7a1c65f1e830554178495d92ba0ba279ec1f705013cde30b86151cd919ce38e86970ce61bea1ddc65d03fe0bc214ac385033605cc1dd8351052a0622799d1630e813cb60fe82e89e5707f41784f29871a185c1508f238b5230ca754c38d0a26458c2af8e870c2e0aa211ac2351d5230ca790c665092d3c7e10d83ba9e371414a084f19984a221a78bc179078212e2789c7b91e2345340da4f0f8f724fc40da4f0d898a135421a4ed982aa0af476c4f09831a06240ec4f0783d239ca776c36f1dd93c0ea33915911313c06378918110b53bfe8a9878110b645fc3784ef7a2a61e043d1885b0de20d14a0a4ef5829a35da779c6e904ae0d42777c2050cba0baa776c87110f23ba63ae8c249dcf05c49964ee380c602826bbc0df1aed3b7e0c782f09dbb081432e82f09db305aca1a4ed782be4a8276ac47525093b4e0ce82bd22b53ae61b28eb903493a1e0818e869d9b080c0a882f09d93431c85082f721c13b160ab948e9d7346049994c9b9d72326a760c06903213afe0d680df29093aee33482ec9d730c8c6304eb7868a0a8275ac4e708593ac62ec827a9d5f0d141708278846b08d4431806d03113ab62a092ea9d5348fc4318071037d3a7605b885a9d2b0d141a58d0a9d1f0d141754e87820200a2741c1ff013e092273fc5c50dad39f615f86329cf70bac176804b0415285650a8a190abd39de15f864d240939d634a92d09ce70af40144e6da2b645cc15f855e938b139c4e284909aef13bc0d742ef8c6a0bba350c6a70d41343612c82a89a1745cc9a7835099bf0db41b48be099bb01b41194cdb857e0d42656c5450a821aca655c35122e6095c2af4c7180e2218a628c62d0abd310e0318188987f108c49e80ea9867144c1c7871a9863185c2af46a18d42157a617c257271d30b61b49168984b1d541c94bbfa66604d45cdc635092d2dee1b681b69673037c13e4aa78c2a4e3a551c0df22e12a1e1c3835094db059c4f0c5030369271626a842c933f055424b496983fe09224b0c2bb02e60c5a4afc55f12aa08a418a495d868a09fa4abc2e104fd2556348869b0abd254e0fb82489267094c13d49318dba480a48dc0551261243e1ac94a49213015404045758aea478a483c5892701241611c938891cf0f7497948d189ee4582467c5852561232e02b890691570e246bb48a788ea51e244dc5092835225e02d92ba8f7b0e843de4473874211ca3d8c1e10f610ae60f082b88e8b077c3a2425183be09423d7c1df0f5d101e1cf84068f670e7c3d9486b86c252ba3dcc5090f711d9e1ba876690b70d940d340f980d203e2427c06127b5213601e9210906f15ec9de410585ca041241ac3a311cd20ae27886fa902b08f49f048078706482440a8716900b0dec8a7887b0a121ee40da867502be12da3f8c39322ce52ba3f5c35922da1f8e2848871229e21ec0db87cd851e519a3dcc37b0e0d1e8e1b2878122a60694a1193328edf086c93d47678a0250023b0c50d07121c5a3aec509229e21ec0da82fb0e0d1b8627d851c8dbf13dc28e46b59d863b0426f4591a33a06d22c7c33f04f5156e289838f0e3605cca258188811f028c01a808e8a73147422cd2010e0d10ce1c293ec8847144c1c7871687c7197ca1e43c9a41a147a1ddc173070e0c4a1dcc6590df10eb61a281f704f50c9e15082a501565082187d40d05d50ab60fb940d284d08be1ac940883e71a5436841db8bfe1bf20d4c5070e2e1c4c1b3860d0f2206da0c9c693061d06261c7931a825b044c94f410f837a0e340854105825a4eea07cc3e9120903a60ce819f01f102162ec805d8b461862027c57d254900be91e8216802f195c37d40018002005c747402b9fa63ed41e88fec802f25a44b09001033a067c0278007005e005c0f280290746017411d8892802f013c003819b24b6013c0038961200203a40cf834b033a0d0414f80170fd6226c44e8028802f005c1e7900112c2013c003802f033e067401583a3117200a2027c08b002f005c003804f00d202440448a72809f005c003806909a6))))) (q (q (q (ReplayFast.packedGroup 6 0xaf615e8349057e1202a71c4ef085953860af94d087e7078c1f9475789fa1d5c0d940d581aa00a2a6fc2bb07120c4aa6ec57f26754da615e9368a9b713f4a4481b2a9b3472c1514aab953e29b45554dd98cce0baa5d3c80d09152dd66ec8cd510d62dd25cfcb9f174e0c8c5ce4b3580662cd2a6bc15100992d4e1ab835506b22d4aa6ac16729a1534e03480450141471e8e381b4a9a313f4a4481b4a99f0bdc8f34ee3808a3b8a9a2c6e505764d12a66c1bb0321532e5278a56a99308142bc830ea75f4ebc85754c782ea12d2a62c06b00da3eb2a61caa505562a3aa60ca6d158d39ce8b98e7306a1432e147828b219552fe2a685410cd152f60358063032152ee117835922d1293e52782ab14a152e627e836d296f147c8e381b6a96b1f9c0db54b397560c8c5dc50e5a17a0a3487254b189fa0db4a454ebb85da18a48ac8ebaa95f1f5429044a789ee129a781c87b229e094c1c28f02a3e302642dd91f0a5834ac49608a6ca94b0074008815ca517192c945531189d24c42a47c36f06da3062629c19b18a606faa42c071096951fe27492130df5465631f9194a8db18d437d546382ee089c18c5459a4b606ba367c5770afa1b3aa29d46506a1512e0a781aea3e3088c12348a789d6229a1dec03307790c268f8830898db086c998843298c301c48e44c53825e0d42185cc6118a60c7c636412f861604baa1ed377041a15fc37c530d80264c32a1dc0130022041a628d16318a2137aa11c2c706a150862fd86550df1506e1fa846aa8333a1c49e54158a1e51c2097c12f281d50460fe8093047d503e31782c6a8030adc94dc37325354fc62748490a7db0b4485752ed82da4bb29f5c65f272149a60b39268a617144495052d1870a4b4210ac2b7232907760ee930b04290c061ac86f0850b0a1418052358b4e48d2837c5410afe41ba789c38504360dec284876f1e260c529f4cdb914da395a3edc2b706d24ab43ed8302a7cf07e49e353e58c921bea9f1c4e708694f862bf8600a32b0d748ca92b0a7b745bc2ff870b0d4a30bc9094fe9871e1b940cd91731fd246b29eac023003a04229e9c69525414f2e40586889fd317d47f4466b8c5619aa9e4c6a925414f1e06e8278a78b0e0c3928396a7873bfc3ec53c18c6211f416353598bfe4a148b752cda50a1be26fbc37f2599366633d904a9acf36646b38d891aad36666cc8d8926b136666fb83211b314efe1618314a77b086c1c28f64a76b086c1c291889e330dbc78c53ada72a1c229d5c2c70c5e1b4a162c6e7058a0d422abc5510aae18629d4c023002a038a9d1d14f10f63c0a282c5010a0a38e29d0c35326f94e7e32b916ea5ef0694999813525ed4e6e958918128a14e561b29394a72f07e40498248a72b21fc4438c25a54630929c4c1e303ca090200bc4e9002d3e267c48e64a70f1cac1cb5195827e46529c2c1f901ba0a027c4cf891a8d4e0e02080e2a70321c43bf835d034a0b3c999537d86de4de61928392a6cb1f5c43d94329b130c7c1918d88a6b30c946dd533fa29e21ec44c946701da4cfa133c2670f9d4d3e9968192a6970f3c235532d89da4cb29a4c5031cb14cfe30682a8a67b05cc0c453358c521aba996c5f90caa1bda7a5c3891e954ca627686fd0df617cc2fc9358a6370df41cb42dd827e18fc16e53138b3a157a988c6570ded3d8e38e8f62a61b0044084502f870e40ba14bc21b08660a8c1a28296a603171412352ff82be4bce9798432a5ef18d48ab4eb78366057ca34876f0e163ada979c3450edd4a8e1b292a2a5db0b043b740b1853202c2934c3750d0e49a43b34ed18afa3b422adc6970ab54bae113829ea5bf0c1c14f52dda306083296dc2c106a14b562bd820ca4bb192c92e52d3831e0fe2968d14f10f63c3c1a28f02a59b094c77f887f0f1a3c0a962c69d02f6126c3cd84b8a58715ec14052bf8c6a1b4295dc65b0c9630c295cc04503214ac61ae813f03494ab61b483929e070dec7814a6d86e629b2955d40f27fd4a9e2cd86b6a54b1e040d252a38f02454c0d2929f85aa4cca94dc1670a060c14a1d81b4a52315e4335528f86fe0e5a8cad19505b94a2e32d855ea50b09f413d804926ed495e1d38490a4a7012402382e8a097412c3eb4c318c2a30c2926c5a50c31492684886fea48b0bb402582eaa47f0dd43ae877ea47b14241bd81b4a4770dec3ae489986f622620adc15b237d48b6273843509aa1262915d1e5008a0ba2686c54f0b4234340144f9f9f3e48a62bd857905e1489630680ed0545487e2a9854b0d65487623a91bea42315f43014f199e321c2214bc70b052d483e0f381e505414816287871aa407519c1bd85092831480615282a100da496a8f2c2e922b2082a8f1c57f0c051c16306870492bf0aec32e864d12bd477637492be852f0a5c18a51c388ea060e273849082fb060c0be8028a3734674038829ea36b0aec78f42fd86ea14243dc82fd0369336e3738cdaa367011c02482f0a33b0a9414f85a5046524e632c89388bc3139c8f240b181621782796c6590e3a20aa762c4ef1d89174631485d10cd1055e0ab8f2c9ebb0e1c7ae50a18cbe13ac8504f0f8a120dec8a7887b1e1d45861c49462a2b30ba42c082ec950f0aec54350a182b2455a848c2eb0afe39ea837c2410492019c8e4504b90f61ee2795c1511e5540e628881bea06f1a5c18b50339062) (ReplayFast.packedGroup 6 0x3cc437282f71352266c4d2867920213cfe26884d7074612f41a4834306261b944c989d113be3cd63438fa71f0e0bdc79f47ef9d263f541ea8fb6812f1ba437384d10dca166c35b94a90abd017e02f83cf1f56025c9fe82188c473edc1ee8fee812f3eac02f8219031a017c1e784d109ae025a2c5c28d1a2109c617c827084333f541e98fb684271ba4372862280bf08f411b858b0fde187c7cd8f7900be063479a405f8dd21b9402f821905ee20742c182131f2a407a2c5c7ef0c3e1ba4372818d239e162c798805f04324a3410b881d1f423e9c141953aa39f08dc7ba46238b46188a813c6bf1f311fbe11e8237107a1fbc7ff4fab847a3ffa7cac2830c45077614685d303b91fbe3f7884f8dd21b944278f8d262a01747d0484f87461ba426d86e7069e134426481e3109e48d42af85830b4616cc7e18fcb0d7e47ea2d9c567262a16cc35f9030920f409498a8fbe909f15fc2c0884f0b164a4c7c1484f90ea4a5481347ef8dd21b94a2e95412a5e0a0c48387ef299e168430c47ef8fde4adc7d747ef8dce1b94030884f0f561fbc928849d1f2a16d48e786b9282e3f2a7cac0610dca159c99b886d0d72498c80849078dc61b947c88f8d266e159c35c89071f2a3eac297872eaa8316242c58f6eaa77168430d552f8dca0432a67cf6f1ed63e1c35f9336a8bb401c98a8fb6a7bb165c44b8621003d419683383d320c94dee58985ed15e54cde2b383d325014c262cc85a504854b8617093d6a5bf162c2d952bd8d9249f2017c58b005d477e1a292dea20b1b8490692aca1db0dbca974f378dca3cda868d3370b9d4306272945ca1571f743ea851ca0f30c8c956504980661624970479fa2b63bcc30e476b8d9655143b5879f208308ec868479f8d961e7c48dd53b22291e7e36586c92a7a0f3c3b5953b2a821e7c9c5891b239a410248dc3cf0066420c89d90d127ba47f43ad90bb23c24e4a3cfd1052182412487691fd271642ac83c803127ba1e663cc93928ed71ae436586c92a7a55143b58211079e440489d91210f3e54ec82e911526124e2c48d90828f3f08f485d803f27261e5c30f879f261244542cb884f112e0a0c841811923bd1e7ea6790a28ed70f3c227954125ca08f411d930921a2440489d90bb214600fc17b805f27261e5c30f881d042644e414593cd210514ce3659016806f00dc13485ef0f4e1dac299879f26f51e9e44b85ef0ed21e9a3e4c7c9257955161e7933786564cdaaa1d05d222a0f6489052e5a5ca445248dc03321a2246c8515541a0ba44041ef9120aa7f00c48f3553ba0ba0f5488052e5a2020f4489052518b2e4942159c41d00720acc972541f85a609ac0f84f43a166438c898803f27253b7e135801e87570b4c87e432b8b8216fc63c86cb22023d0c1d5953d0d9215ec36585bf0b820cac82e83d51dbe318c88a93092352428c17b90d09dbf1ae4179913b23ce42ea195c6c90af63b7c1954f43865617042bd8f4319150cae2e0832b18a945ee27d941f28a90caea9f832b0d9645ec16990e6a2f715ec85d432b8b820cac63786c9092e1b2c2bb86f92a7619d4a9e831f18c61a7434b814f1926328c59f8501266645eca2a553f8d961b242bb85c10df254ec6458643227554f636590e6aa771704650553989c21242a9bc46b224154d61ea90a8aa0f13542638490aa072bac22b8af29207544c481519b86ea158627d950686571b2c36485bf0af615dc2e095032a6a0e442b086b918f244048cd8c8b075642ec89d90e70c860caa8cdd1010822120c85d913b21ce00fc9c9919b076554d66409135217644ec87385ed05a630dc1878c5486570cac9c955038b821b242bb86cb0df2328295ad503072d425e85c9097256954ce2709156aa6314648d09332aa5f0d643708539104a20bc8a987551e9a1af41c9539185764e429a7c6590dfd4c4638e9311084617cc9a7552da95e1f72a95c72b002d1c561c68714aa531484906937ca71f17cc9c755278bf2198437f543386f650caa92c35326f153f61ae81a4a8f30de429c4f2182aa3c82a09c4eb28f149de1ab94fc8a0b13ec282520f8d8e49da553c25b154d3c6e1bc8f1a86970d2ca098000864f483c193443782be10da3bec0610ef91fae1bc87ea9a130dd46844ff586ae3fd2162c19d05891f8e1b587e2a86f13eca1b851caa470d8c8b6552186c2069a977c17b25dd547e4108b46a9fb0d84a7e551d93a2264c4ef8f8f11dd535e10194d6aa373364a4b8cbc9feb3fd40d35369828a4da260ac4fb09fa13dc60a551989f613f45335181a3022082555c7810f46216c1a2914a90d30db44344a5195562942a8bc3f30b995456412851eaa27006c00880e0a38f471c28f55118b56157aa87ccbd1f1e3342a86c5410795542e26a84c7092954261b081a4a83f507c442550788b2147aa1bd4371045541627d9454aa070cf417540158046005407254f383c653caa80c4f10dfd53fe1b78930a9fb0d9466b54fb84060132a7cc0e3040650349294a8783362a1a3f8c3610fe153de13b9480a9eb0d5c0d35275a4ea43dc1ea910ca9e7079c13d54f1a4ea411c1e9904ca4eb0f6c1f090ea8c1315fc30451b3a36649d29b4c47d26d153be0bd8faca9db15e42bd82eaa987530c56d54eb8cf61a1c6f754e995362acc1558ae6a9cf0df41bf91b6a9cb526437f453989f614e2240c4ed0859)) (q (ReplayFast.packedGroup 6 0x31ca27fc57b00ae1ba437381e309fe015c02d84ab0af61b9435c8ca325ae19ec33c894f1ed513fe4938a69193d12ae032831d00ae13fc25584171901160e03283b500b6015c1f78c788acb400c4be86b489ff019418e82a9200512ae0328fee85531ba437193e084e31604154406580b6160c39e80651f6e3e6473785650b121b6494a883f107a210c8d5922f253209c42558f15031e3a4a255c58900664b242c5903511960ebc23884ff07fa12aa39ec5830e074044806858105521b1c80b45b398fa31d43218c4e8b073edc0328583200e159c02d86e90dca3e642d9924d1ee916ce030886c8b07405c0328fb70ace160c2a0860d0b2619d402d80570dd2136c26884c90dc6135c7cc870312fa180435a84110072463c2d9470380b601948139003119e20f47db856709a20ed433a84d70966113c02b852f0b260e7436c86e5194632644918c930e06146424f867f10461cf42e985d71ce21f42032c0651ffd160e2c9867500ca0ed41ce805b09a2135c7ff8fb70966159c2c1857f0b02400c80685d30c4a1aec2d7883f259e1b4c50d45838ace016c02b86e909b61b9c26884c90dc61b9426b81e30abe160c801897d0c021ad42088039075e28a450391ab0cf24d322c1c5d3111628a450386790cfe3d5a032c0650af60ed402b86e90dce13441a186e50692135c0f185830cea12cc3f682a9201a3e6435e8ca5192a24ac343855f18ca167c18a47ed8af6015c37486e703c61fb22c1c0650af6015c37486e703c6160c3f6c5b90f4f249c2af45838af6015c97490108553015c37386e327723ff4334406580ca016c575406582360192149ce110c22388a032c12100ae15ec99c8343069a0a9402d80651d9e3aac14784471a51019602b857b26720d0c1a682a500ca016c26d84d10992135c154827d26ce004449f82931df23f0c4259024855300b402b857b26720d0c1a682a500b61ba426d84d109921b8c26b89930b96478c8fe84110b06097c1498f7f0f4e3be2149c7ed05523b82032ce930246015c749804507da3b8c050806505250aa61468c40852713441da80570af64ce41a6834309ae43448fe82a9052510de1a6843694d316e42af49938dd21b8c300431d80ae136c264842f12fa10b202dc31d00b61fba21bc11f04f90c764c9808706860194033805706923e641898f751e620bdc5374293897a0d0c1a4831d09a206fc1498f251e723b6c145844718890a4e1498ee11dca10dc77e429385263d9c7c38f7f094a0bec1478d1085270a4c7d09031086f129421b499380ae01141e780a10246016c118cfb71faa0f447f74207a46a4042041c6bf1f19016e7db808307c2081c1e783dd1d26078c37386e90746157c2d18d1900ae0114a69820b04be3fbc80381191de23dd402d8230840f020c1f083cf26de01a474940978746015c1a684db03c603e405a827d00524da410340839ffe017e0f1857b1f4d015e04b805f079e473402b8fd480bf345c04b823900ae020c7ec805f132629a47f0458b80a6162a041c0970472017c0f18d190b023ffc7cc80832532210c7ca85b49a2f017c02b80970472078c7d78f8d1f7634642c08d169abf113c2d580752645355601993469a331ba437383a32a21345e7e386c127b1017e02f8e92934b1ba437191e30c0209dc2088e79007220e202bc05f1d26015c04b82391ffd264e37486e52499015e7db83db00ae4122426c6e70dca16a435645338dce1b94816427187a6213204bc05f048e09c47cc84d106860d2426b81e30af63e9c04b85bb0b3616f42cc83150a6612cc1a186e513260e5c4d28d171b52368c33c903a9a2f1b941918dd129d640ea4d2c6e51b4e389470c86872075264e37189718dca1cbc0eb87308f5735546ca8d5f06423732299c34906860c540f1857b1f4e134426b85331fce12cc68b453387b2405c37186e50e5e14bc7f7409783c615ec7d382711f32025c02f86e90dce157c2998faf00661fbc37386e50f5634643658fea8f573dbc7f392cb0f564a64484453389a20d0c372834909ae3edc1ea8533062a25c44d285c513be264c34384b313a126961a48343062a1b944d28f749d03276433d8992934b0be44d489a50cf2253a4b8c34d06863e1c4b882a11d3640c2299c5330dce1b9468cc6ad02f61aba4a7d2a924a109c679f8f9900be078c74c857b129e3a041a683430692166c2cc83151d4a0a841388e9e929f3e9c7458e810dd21b9c2af894f1d4a1fbc2cb80610dce1b9468c86ad21361aba68cc6cb1d4d253e74086e906861b941a48675062a1fbc4a78d189f4f1ba437383a326253e6e37484db069e13442648fcb1f5e0e8c91a4f958d8240327c8c59d048d25c63728fde929f0d341a186e50c1a0a34150894f12e2256433d85c5143d3cfe02f90289e4f1b9402e4d198c323a7a2c5c3e1263d025e1a483430626017c26884d703c6091c2bd80971e7e16ec2cc859d097a40441a183490626162c68c8d17869a0d0c15086e51ede3f8417c8d169a330d341a182a11a323c9417d8f269a331b9417c8f911e72345e1468d171a2219e468c4f9185f23c9e2528db68b170d341a182a106920c4c7b38f271f223e8417f84a50b153cfe0f1834906860c4c02f82470af6025c37486e71e7e157a4cdc9a9133619e44d24f3f87460d241a183130fde3cfc2e28f991eea0e8c26884d7097a) (q (ReplayFast.packedGroup 6 0x48b44fe4437839210dc41284c18f02454c42d841d109110de2b384158a3e13d427e84f709f20e8c1d385ae840f159c29081c9104a0ec42d841c98392159c1038415098210dc41286090a59130626089fc8c13182428f46b589ce495a2c5c3a30b8a027c1fa44c1882a162c0e48567040e275c0ca86db0d6a117445a86090a3e208c412878122a63f24999848702721f4435c9101115e0e8c87585550a9e0094220844321f641dc30c861d09821c2c14e909d21fe42fc2c9877c8d6b120c20a8567040e068437584f31f6e3ed48b144158ace065436d83a5098613d435a851f104620943c091531f92216c9998849016e179421a86bb090e1f4420a89e30aaa153c1d1910121d6110487d870d0c311aee27a85670d6a147c412843713f91ad62b382070a5918261d183a709ee13e427d89ed007627d22c5c56721dd07262b382070a5a072442d85878f0216164128520839302dc0e48567040e14b43758547074a15642c3858b0c12278c90c86690b0a27aa304c567040e14b40e480b70b0e162c1b284f90a3e20948a98849281216d62f284310b6310dc4f2458b93d227c421884f90bca147c8d088488b0f287c2b382070a5a1484060882522a61bbc8a988490bca251455589848393159c103852d13ae1bac88085870b6202dc2c5845d0e72279c060894513de13e48b8851f12d6208c8a79215039223e22d8c567040e14b41d183a710b61e04412851f09ea13f427b84f90b5f23c4a6389ec8b17159c103852d06ca230445784f90a3e20943c091531f924ccca0481350c6a125c45845878ace1bac2aa85470bca2124300872f10ee10a437287d50a3e13d427e84f922c6066c47842078b0e14bc29582068b0f43d47d98fb10a4d161631d90f28acf159c4eb45638ac614722c1c36f0725159e22783a30acb0fc404d88bc8a5b15542a785470ab22852293c5270a5a458a2b1c4f909ee27b227fc3650f02454c20d885a895727bc22989e6886f1e048a98419977e3f2220bc09b07e10fb628894c687d3106420b8f0087631e048a98fc909124cca18ec3a709c20c7424983af8c6a04d475c431d874e54e2154c6e50a1a458a138c1d308d5084e05b8f00840f3f347e7852522c50456091811d100641a2088c5d90bba0a9204bc5410a961812041c3cf0aee166c03fc76b0b8d014e029807e8103020c08b85ad076a048c1f790ef0102425483b40818102020e1eb812321dd020611b90bf024643bc3d6811720ed01fe018808080f311d4800942480cb19949c840638d8e15f4379927c80bf115c22a8e2880bb00fc1d8405b8a5e405a02bd027202101561b29169109100e625a86b0805f0fb4017805f00ae01e46af8038805f01741f6805f00ae00e402d80630ac601947b58055005e21f414182131f85019601c805d00b6015c1f6805f00c635548d5883f109d018e7dd8f79006615b420b858b075d017604b900280af00e4227831d00ca0d340f180570af6017c7d78e8b102a025c7ee827d082e01747f08e2900c601fa02ec6e90dce16644f3855e80af019402e80571d1501fe21f8eea80af019402b805b00723ebc7ec80971fba01fc75e8417089e0c7408e8a7480ff159c159884b00fe3f8484c8eea80ff5504473405d80ba01fc04180970dd23c9c81240978072113c18e82a8810700e4227831d00ca016c0f180971f7e15fc0888d191f36097c7b58083051a4dca04bc5850072016c2b380970b5e20fc8d5924100ae136c26884c909ae159204bc6b904e20e8c37484db069e134426481e3200640342bf86bb040d01fe02e83a30072113c18e805b00ae1ba41a686e70686078c80d8fbb1d3225f42bf8ec71a32157c20c8f790b46407c150828d1a4e026c552405d9f6e00e420b844f063a015c640403987da017c7ff807f1fde00e40328fd50dd21b9404b805d1d3d00be02a802e80733fbc02d80390b0e04542c185b4822b3e643608702807300e42b1805b0b0616c204bc05709fd01fe7f780390bca015c1f6807f008a01a41f494d3023210dc04b950d041501fe7f785850072158c02d807f274e3a1203fcfef0072016c2b182b31d863a4c02b805b1fde4c5441f91ab006620e430683ed10864a6403f8411202e14bc234407f869a0d0c08a890900fe0a94028879b1dc10fb60328fd4807301942558faf1fba015c4be8ebd00720fb47ec86091fc2016c98a883f235620e420882a88c13015c3048e8b29ba097c4be8ebd00720fb47ec856700b61b8c37282a9082220e43f291ab0ed220fc2f78eeb213204647b78ee325be116c35c872f1fd5182602b897d1d7a00e41f68fd900b61ba43728583262a3f84154924d08223dbc41c858ba48624222c1c05b27490fb62bf805b0dd21b9c0f1899307da3a2c2c18f6f0b3e47f49e8855e8b071ba4372805512121d6430f881d20323f821f6c05b00ae0fb463c44ab80be3ffc37486e500ba12aa27fc3e90246534a255c4ab00ca016c02b834d0686078c7df8fc30afe34647cd8f6b0542020c146886f188201541f48e848957016c0f184ab120e15fc68c884e895720fc8d5856700b6015c63c83e9200615fc15489a5082200cc1d741118dd21b8c304406380c6011408892610382496a21dc48913d501962c184ab00ca016c02b86e90dce078c2bd843b09fe3f2c2cd87a688773ecc37486e7122a157c2cc8fc30876) (ReplayFast.packedGroup 6 0xfa221dc3cf00660e8c87580a1047a443420ac3dd220e0fa67ea8fd30767045423540a1879e151c2a783a3076602842e5910c81430e8c1d990eb0032008401983cf01420f74091910687670f3c2a785470b960eca1ebc3a3246642ba1d9c019004200cc1e780a1024608c21d8c3a307620f4c832826f21f10ec6858826b225508c61188271a1de0f4c88b423187ae0f4487b407f82460282019c3cf0a9e151c1d1807f24ea172c1d1807f24ea0f3c2a785470b8e1ae420a83e927321b2c0198701046208e413883b105a644441ea90fc876301fc1d19535215909c61d1807f24ea151c2a783cf0b8e0fa4019871d04e2288a18ed4af10ed09c618e83a300fe49d42a3854f079e171c35c841507d24e6436580330e0208c41d8844f0e4a1c7411c8271005626140a688de84e3125c0c882f102be14844118825229e1e048a983b304e226244bb802b2286234c0e088ea876728044d7802b228623640e088f284e3514495889bf11c2450c0e088fe846301fc1d1827122264444861862525960be42ca823084e30f5487f90fd217e164c31292cb05f208c69e587a880670e8c03f92750a8e153c1e785c707d24e641d8823100660f6435a83b30e6900ce1d1807f24ea151c2a783cf0b8e0fa43659399082a0c7435c91d504621fbc010801904e21cd4375803308760f5488991110c4a10f4856936121860be44d0443b874601fc93a91d50762113c3f78021003243ac87f90fd0c4a10f48549361087642fc16a82f910aa265c27b849f0a324c84246443d80624e4c2b982d30f3a217c3234033874601fc93a85470a9e0f3c2e383e90d964e6420a86b923aa1fbc179803321fa10f4a9f90a8887b43f42a3854f0b8e1ae4010801926c20c6421d82d503164222019c2f3074601fc93a85470a9e0f3c2e383e90d964e6420a86b923aa1fbc010801900660f54889911123ce42b49b08319218620ec0c5908a84e30f3c13883b0887743fc43290be882b01fc1d190db07aa435a18ec55904620c721f4c3a312350f7e28784de87b3195c1f4407f879e153c1d1807f29e20f6482a407f8746413403f83df076e105435a89ea882b0f3c1d8823108c50fa61d393f087bf0e8c48d9059208e122481e83cf0a8e153c1d194f120aa171c03f86cb20b60e8c82684a5031640fa03fca0707be153c1d183b1089e41648268e8d1d22411c1188555074e01fc25984f50a1e186482b8a1913fa12144f7844126aa146203fc3a329e241541e785470a9e01fa1efc5470a9e0f3c1d194f120aa171c1d384910986281c3b584b287b34e6448d4271846209c21d9c1d308d900ee287803a84630e8c3f78231076204561d283a702290ec61d183b1208e41341e8904e87630e8c20a83a321de0f548834231874649e20e4c51d23423d3201bc4fd06e6471a015c1c9005600da02dc3a5074e148c29484de80570e8c02d83b10ace00aa02dc3a300b608c21d8c3a3074a0e9c29392e5022b14ac29284de807b18849c9403787b2072401e83dd07a20fa41ef83b307464134886823d047648cc861811508aa22bc08e811720ce00dc83d411587b2072401e83df07460f4482683b3013222d201ec3d9076600f40e483a3220e0f541e9904f222e08f411d90af218a0ec408b811527ba41f21d8c3d9007a0ec445a443787c23ee21d8c521104a1e048a983b10982216c42480b70b690f6601e90ef074643ac1d9803d03920f5c1ec83cf0a9e151c1d192e5208e43dc11e823b21ae48cc85f85c7082f1ae4366876b21fa43fc16982f90f910ece01e81c9079e153c2a383a3004200641d980a1022e063c0c692e5082e43bc875909d20ee0f5c21e90f70b9a1dac87f84b91159105e1e7854f0a8e0e8c20b83d107ba422c83d910d26721734366910f2222125c21f843a882f0f3c2a785470746441c83e908d07a6445c99c85cd0d9a446c88e8497088e10ea1d9c03d03920ecc82783a3208e0f4482643b3807a07241d1892107662094290841587be0f6487543b38f02454c1d9885b109202dc2f2843112310ece27f84c121dd048615d9448807b00f429640c3a30221aa01ec03d2696072201ec1c9079e118c01e83b3104a454c42485e50186048409181c9074a10d427384c313d60f3c2a7854707460e9c87594f121ee0edc2e3876b096627e21d9c44f0a4100f609080c3089e00f42c285470dd6155412f86030f02454c2608fc9266604d431a85af13cd00f606181c9079e118c090844f007a209428f84f9082a27aa01ec4110f02454c7e4885b2666212409a803d0c6a15c42f2922d07661f940e181d30ed223cc4d785ef297110160ef81e10675030e4f7844f039214b429088250f023f248a99333090e04e441183cf032a1b6c27c87d107fa101420b846b089e14844129153109217943c0885b1f9200d40e181d304de02dc061876522e20e644748889126a1cec07a94b0882f25ac22781c90a5a1484411914f079e485423581c311f10c762a3854f0aaa28520e4c1c90a5a081e4eb82070746118420b4207840e10dc18e45678a5e404a21bc9d70b16224a103c20713f90c762ac86eb040e151c3348567063a18ec460431da27614bc88e4207863a081a20ac3a7237e0ebc35a4207839214b201dc3a3074e00ea0e4c567082a10dc10381c9104a1e048a983b11f92216c9998849026a02dc31a85e50b5f)))) (q (q (ReplayFast.packedGroup 6 0x282a271c4e313c6115c4e544e388a611544e344c18226001a22fc5550a8e117c30244ab933619ec33e8a10893f417c8814489826a02dc0d1448586c209bc0d3446789f613f44804461805e0d3413d445f89da180a22dc54f0a8e0e8c1f883ef0b92027445e403b80760f660e188bc807700ec50384f7004e275c1d188f907b2110628d844f0ac90f6621e89bb0032288c1ec89fd0876237c01d8a07104620948a7878114da450c95889a102be085c4c2443d83a622f221dc1cd1179105e1ed9044882b1c740ed43e98ff620a21ebd20d07250ece28783a3074e0eca1e8c4530a3d0ece0bd8ae887630e3c15343ab805e4d7a1ccc38712c10aa69588811091d06ce28a81b284bb053c6bb423d906224ea103c36f040d08c632c82ec842f0aec1c49036840f0d4c9b2937c83e30adc190867d253507761d285ff01ae46620e4c4e9092506ce371819909e2458a08cd1670349045615d837d062502060fb82f0804b03b40d9402186de14e200cc019137600ac0e788de803300644c28021004a00842c5802b1199008602d8027074e274c015808111ae504c01089cd104a454ca284025804a02041d3858b2826247c48e80a189ee020e3a69450804b016c01389d30b16248200cc0190056009c46b858b119900660e081cd111e0204012808306da53440b3801881070734459402580b6020a010c6df13a1006601580a105760084012858b11be0aec00c8199029a50ac17491e5038218d401781cd22ba29343f5889c804b00ac02d802713a6235c27d942b0c6a0722010c2bb0056009c2aa854f0a8e008400c80250232235c4ef8199029a1b9408a934505d24d7c0fb821b04b90466015858b0232047e0e688de823300ac44682bb0a9e151c010801903320534174802f26be231408ac3891eed028601580a0810300ac1d192ef0102028646a81cd1149020601d802b0142020447281cd11890286015805b11b6020e0e688b48103009c0408083063e25ec2c5890c810713ec1b4835907460e941d392ad121e1f5c3ee85e510f61f54a2a851f0cea113c25984c3085a12aa040c4fb00760d641c8802b0dd6016c0408f4d0c6a020c95687d710f6515433a80918e6a1b42041c3590056020437885e51e9a18d427d8369004e0e94041858b11ae52040e081f711de24dc3ae85ed1046271c28f844f29c5020e46681cd112502061d192ef0076009c43888790eaa0204041809113be162c497409186d221ec1d384fb0eba515433a928711920734447408390f6453c1d192ef007623544d484fb28aa070433a88ed0972057c8a14081a55a0e4c1b789a880c3197c4cf405b83aa009c041805b00c2020c04086e30229020e01389d707460fc404f88928103009c511820703a2237a030c0210032497c003405b88b6117c454403f86fe48da01ec8590ee203ea019c12308d5009e1f4802704620f3c2a785470b8e00cc05083e9004e08c411d803d217e016c11e83d7082e440201ec3e9004e0284019823100b608f41eb823b079e153c1d183d1007e4314030808122324b940419399223e00f488e408187d2009c01980a1046208ec1e890c500b608f41eb8edf0f2e187c416818d213d016e86b83d121b9009e04080a10066016c11e90bb07d2047c03080810066028402d823b082a0f3c8809135202e404c76f80910f2e420c30f8119103a009c89c411f810200cc050904100b5020602d85470a9e0f3c2e386cb27320284019823b047a10541f480810b2e01840f882170f4a478408f90a921ae43f42b7941e823f0284019805b0476151c2a783cf0b8e1b2c1f48415047a4e640408597023e018410b87a523c207c41cc856d1dbe3d4c7a79071214e42dc85c81190c4a0be401381dd2169085e2aa854f103a085c14182a924aa187487242a98aaa153c30e913683e343e4859913321c644c401f803d807a495208fc3e901421054019805b047a08ec2a783cf273202042cb88970f4a478408f8f4321f1047e1f480a1082a00cc02d823d0476153c1e793990102165c44b87a523c2047c2b7826b03e202441d590d6823f0fa405084150066016c11e823b0a9e0f3c9cc85470b8e1b2c0408597112e1ea440586b9214e42dc85c82f9031a425a048c26b27b9020685e90a52192433413582d3128a0ab44c2405b88760e8c048841507d200cc1e782a907a6016c08f808107620a044a2405b88d6016c88042a987660fa484082a9225a111c4f742a98746024401983cf0aaa153c30c812308ce11ac27182a888531b1c07543b3879e00cc08c843b074602441d9441580660f3c2f280010852047c2158414885300cc09183a5087a10a41d385e50002110426f83cf23e511062aa85470dc60d3401782790c0510f601981230bca00041e7841488770e8c10c8ffe882b151c4c9844087d3028401983a321d60fa4861823b221a0f748838123079e0e8c01980a107d2430c11d910d082a43aa1f4c3a321d60fa488383dd08750fa61d183e90877443486d843b215a0f3c21e91148883045423640278aba15542a78547004e008400c8559004a11ac2338109020e186427182991d5110f62a3854f0b8e1ae41d190eb007e4e64365911122260be48f343e9874610ec8568033079e0fa408c811f20f6419c9788621276d10ee1d190eb014200cc11e910d07ba441c091843a852f0e2414b43e98746) (q (ReplayFast.packedGroup 6 0x139438b80f90e310aa609f82a884eb09d41a846218b3618bc02e461f812a022c01446098df6130c265871722e6064a301d3e5284246b42fa805c81f316848d685d901f1173e34b87608b9b01bc1e345cb8bb2168c02e407b80a200b403d45b582560bd415c877902d1023e7e4808f10b516ce27e91c6881f1acc9a286ac815f176c057840e8033006498845b1803232aa2d7c01929c9165600c8f068ad30064a0c4563803239ca2afc01928fd156600c928a8aa300649ed417d803205f22a7c0191dcd14ce00c932889ff00644af44f5803230c2271c0192575136e00c8e8689a3006479b44c9803239b225dc0191a1512ae00c8e9488cf00647a4445b80321a82193c019064d064e00c819281d300640744447803240aa1ecc01912a90ece00c8806874f00648e2434380325262064c01901910b5e00c943885a7006425d429380324962135c0192495086600c921281f300643a0405d8032157a014c0190051015e27d84f48073011c9ce401f81f200e41498fb7239a00bc7a985690dce1b8c7ea80570aea4a0416482d3107e46ac8f0805d003e120c338857d04d5015e37384d10dca135c35c91f900ad03e61498039239a086201cc293007203e474983e11f6d03e614985ad005e00e41228c7880ff1d54021c31f255900e61a18349202e0a4c0c68313005e16b412086e9069a1b8c021803900fe086431180f904f24844233403989a21b9426b86c70a6600e203fc6e518fe0d0c1a4831318b6134426b84b71e6a31da021c34306920a4c0c68313005e16b412084c90dc6135c17584910086316c2d98fa31f060bdc79d4043805e0a4c2d682410432188c03482d7008601fa16bc02f06920bac16b8c5485a70b4c7cc42939ffe0e9c37186e7202e0f6422d802f0dd20d3422383b3052615dc13d802f1f323d4c1358c2705a70b4c80642938dce1ba41d982930aa2172a149c0190dce1ba41d98fa70abe167c149446784d230da149c34d06864ce415086e50fde0a4c80343b380320fcc1d944478dc625c480b43eb83ae1cba1ecc019005e1ba4373834905d653b436683d90abe167c11f85ce87b31544a8b43a79ffe405c26883430692135c0c6818f07b2010408e908706260e9c25b83eb088d116e3669290888f3c547ea8f311eea20cc80843d9805e0d2417486e9069a132437184d704f2111c13483d90926116c2bc82d7196632dc1d48fb685af00bc16b8f471ebe0b54782445b8dc61b9c017834905d2135c26484930ce213fc65c82d79e3a0b4c16b8f0a888f15dc30143d98992135c26d81af069a00bc13c834905d21b8c134843519ca32d45a48493273633821d9c5bb25f90e9e36583a684d709ac8014269805e09a41d98f5884d309ac1348eca876709bc7594293852634b21d3c6e70dca3e721d2c01904fa09ec05591d080d7094c219838506a21dbc000806b0bca001c13d43a380320e1412982bb22ba3b4c0cf834b24a600a4a6292ea860b0e0c90241b3868a0ba206ac0190196035208fc0190afe40aa003c01901d2001a02dc05f1c1100ee22b84531c2100661ec801911f1009e0a69448803322f402d8a190a9e006401d811f06ae52c40d9907901da057c013896b13424bcc493402780b6286401385631046453c90a89ee8077016c50c84fd2155006602d8a19003200ec50f40278032143c1d9805b143200ec1ec854f07460e9c01384b3096a19d40af81b311f623bc476845b06d20c8c2278521104620bc3e28755060a0cbe19783928367016c50c854f06da5342015c135228900661d2802b003228a433a81b3004e3a02220c353063e44120d9c1b3074605ec25c443d9e36453490a443b86a654a20d9c02b07b206cc01388ee836706cc1d2ca2900b62864010854e8367281c02d8a190a9e52c400c8a290cf212ac02d8a19005627640d9845501ee14844b681dda5a2208a0d9c019145227c433c89ec8057016c50c854f14520f6423381b3089e147c411914f10f615642a78a2906de0f6402d8a1908ce06cc227851f1046453c43d9505005606dc8a194ff087a006439b83a3222a111c456402b803228a41ec802a8367006422d402b91f619e447a401980560064411805b14320f6423383a3088100ae013802b0876235a015c01910461dfc013854f00b628641ec846706ae00ac0d3851f13ba02dc22788a909c607741d24019804e153c514836f00b628641ec84670746453c43d95050e1219d42ca81b72286057c25c80192a3a0a3c0d9401980b628642a780190342453c2ca914302be0f64233843d0a3a20943c09145026a064404d81d883674b444ac40198746153c02d8a19145221eca828675229e16548a1815f097200642d781b311bd16be02d843d07461cd450684a5222906ce1d1854f00b62864514887b2a0a19d48a785952286057c25c83d90365165e32c94808b2b0f6447c459385721f3a2c5c7550b0b0d5c83c45738cf251522b8c2bb1e1d15be33a88d08adb1cdc0ed45678dc248342aa4565a9620a3ca1b455d8a1a1c4a2acc3a328aa19d425c815f228623e22aac3570b05153e21e89ba8a8f1cac0ed452d86fa4e32295c3831fad14a61bf91888a4f04d40d245258e424822291c72b0771146e9d191a288bf18f4a9843a5874a10bc22f843087ab0f5488542b38ada0aca27fc02f1ea513d63a686f0895712ac4cd8a2b0d0e) (ReplayFast.packedGroup 6 0x5142462d405286523068a7887b247a22f6a2087b8917307ec49948b589da1bfa186c067008a16041d54307861a0c1c1a848b3824e016439d474380b2028c3a148b1858251aa3ccc0750c41014e3cc8052915f1a4416183168ed71b443b586d6915b0674064834a8e830dbc27d93ac82930e14a4f8253053e089c3a088a902920e14a4f8253053e089c3a088a9019206741a848a9870a1b9c37291c10dd2094c14f918304d51d061c282c1058603243a048a5870a094c14f82270dc62294064819d25b52296371838504a60d2c8f68740913b0c941eb4893827e04622c8c33d046115ce287889289ff0d4c27f4275805e09d202dc3730b2100ee01d805a886f13ec2b943dd87ba10da44bc33d23bd224e0bd93c89123170c741488f805e2412310c02f26c107a60f486208fcb13a43f2417f8a2205fa446c4ed2a4d222e2bc92bc869b0cfc1a645cf8f2e2d9a213c7230b9d02be21380ae911317dc617487d8dc63cca43ac5a91a191f6e0cc8ebe8aa315440ed44ff863e1f6a1a3c38509fd0a563728294857b0d1c15e48738aee41ba255c57729910d361a684aa90df143c8ff879d0eb921b6287875d0e2d2196287876187061c843b0852490bf195c76a48598e3a005a392d2d10fad188e1c18725054d0f5e1eb851c87e70b040b6927a851b1c7c311428b8bfe50720f3c28d210a0a2c86941e383ce078c13c88b9023a0fcc49248558dc60d42427c38d06a1212e0898278907b20f449d47cd8f9a2262421c2b724d1190637e86ff0d9a1cda29fc6410c7214fa401c635100521060c584b8907f04d4952483d8fae453c43d881090770c7c41cc359185a45b211ec359064a08f437748339e9a20b68d086de903b40cc1c9459182ce1642403c357100d204644c922528cd201e27e83931fea1f5c3ee80b7229e1f540db851f01da113c0924803826a54ca3f7c4fb0e111fae27881ae8aaf412c2aa41e587e61fac0f281e70fde22e408b829f05460e342ab47ef92ce250c15589b68fdb21ec3e782890e110a36147828d20e51fae3f687eb013222e23f6c1e503c608fc3f5c1d311211fa62e286d28fcf05ec24d47e58cae455a33ec50f27a5162639b91ac8a5f13f428485071c85137618f94008993116c8fb43ef8d4a1c3210ac31f04290b8604981f9047d0abe332936a84d3167498b423395d607d622a8afc825b086c8f440e9a6f62a5201cc1d305060e4412f81f5069600e41bf8ed304a60d1c9298327072e04b417682e903ee4f7c0748ff304d2078c1d1920f055e0f6c11987251926318c33e8a808467483c306819909a60d1c26c819b04660b845d48c69192e29b433e878d194a1e8c3958ca687b7134c26c84b285c3483c26984d903360b845ce868709662e8a157c0011d4640847f283db0b1221d442082ae85c3183426984d91e22057c25e8a7b0fd229ba119cb43163a2cdc7888f8f02be12f459e41f580720dfc769825322b60b840fa827b1fda0814024832709a208cc06b80df22de07145308a45162a37dc589423383a6094c01c915d05c20dfc8ad81f5075a09ec02481cf07dd07d61bf8397025a0b8413b82f104a6336c2be8039085607d411981c50a6907d6055827705e215f437982530bb207d4a5e856288570a94223829e87df49843ef919c87d717fc39742e186fe094c13c9165040600e48ad82e10b2a45748ce80fd14fd0b9652e845314b50b861bf825319b608cc39e812d297908ce936806d0a5104b6129803906fe04b4757814986960d42096c03906fe3b4c1298397008e0c9c096827b29e608140fb82e107460d440a480d7046621cc365818b1f2e3cbc80782fb14dd08ce1bf8253025a09ec01c82e106a203a4134814901ae3fcc1cb82330a5e506a134c06f00ea0a7a119c253025a09ec1bf803905c20d44265814909ba10b20a4c37f04a604b413d803905c20d440cf81ab03a653e2096c0390bca00048ae837f0356094c0a485410bfa04b414f82690466074c3ef4269829215dc0c7895283972c3c2298afc82930dfc01c85e50002456c172825319b6011c7698327072e17640d584c909a209ac2d08599007e044c93085ff0da60faa01cc37f072e0d2437186e7069a1ba4017801f05d60ba401c846104f215f40a486690d9a180421592d282930d2401782e906fe0d3401c82790356494c17584610afa04d431a8397003e1ba437386e30dca197c0a4832704d61cbc0e5852f04d20fbc75c88fd1eca28ba1f7c8c71eca238a134c05d0b9616641f7403983ae0d2401782e905d61ba41a686e70dc61b941bf839704d200e4152829f04d619743974269869200bc175863505d21ba437186e506fe0e5c3978fc12422197413487e7039e1f923f3c02f0dd21b9c1209389043e01723f2c1350dc630ec75c8b328fbf006c00880e28f93059c190867d06e61f7a3d6c7e703691ea611b8f6c8f4f1b6c3df47a58c5e1dfa3cec25b271d1e5e0e68ad08efb13c40a181ae8ee3454490a47698af246ba3b0c0f90e2d05fe23e817f096d1d76352869f00b91d662ff8aa2810713ec041473d84a61cf23a0c25323821cf614f9171023e09e201ec03d0c2504661ab81190aa91c4e3c0915325ed107e8a7914287d30fa420f470d8a1e1c4a381c4e50cae502a36cc78122a63f248af916c8d771c7c37d46b588a61a8607b94b88c5f453c90a46238a1a))) (q (ReplayFast.packedGroup 6 0x46b2004c39f144e0cc41b68337000a0024199839d229e1f5c9bc90790ae60e6a1cec91911ba0ccc19b850f06da001423a84e92286057c95086a9073a4de43ec8781034a04d4249439d88ea13a446e839b0b0a1f643c081a5026a12543328982873713a4157897286671c7450e4331866e0014274800d10ca26e2006c39f144d0026274839f11ba0d5c1ae80090e420abc4c5400989d20abc4ba4005923200240028333123d002648c8339123d001646e891909fa14744128781034a04d4417875529a2057c29e83370362068447a864503b21a2438e8a1d000a26b483c9379132a25fc1c4901c800b246427e8005066226e2002c9b9123213f446e851d104a20341d0839b09161b0431a848d0f02069409a882f0eaa20a43f98337093a00340048005073a41e40b4877b0ebe104c1f2853b1322510c4bc453b904a1e04411914f0a751a261cf892d0c8f02640c84645873e1c84461453d9232405448f453b8362246446e81a111ea0e448a1914503b214de0af88f287971964a214337866e24641cf891f0eb6191c24188dd1232247c19984fd0a3a20943c081a5026a0ce4a68815f1046204c19b86eb073e14f400283a10a7614dc1ce8795094e19d4344886110ce21743b186450d7a268c18c8929082622fc110822301323a2440b83ca8d7b195c805464791ba246448f833309fa14744128781034a20344118813066e1bac1cf853d074214ec1ce880f0f2a129c34488610eea217432392b114061af44ff46478a7a0e6c0068005074214dc0a086470915203e1cf875b941e282435ec71d20290cde48c84fd11ba0e6c1d086bd123e14741998825105e1e044068755034a04d44c4875b066e203c4d989f720f2122c4b68998866f237448c891f066613f428e88250f02069409a833929a2057c4178755101a208c40983a1073a1e542538675066e26b44ca937907124e344bf433792320e6c1d0833712d6122c4c7896d12e91d6e48c839f1386243c50746bd923213f44c486bd1366249419846bd9312120c48c84fd11ba0e841ce87950dbe247c4118825105e0ce419988130f021d5425381a50eb6263c1c993790d7a25cc48889010cca228c04c8ea08eb7262448c88dd123e0ce419986df105e1d544128781034a0e741d088231026129ca6881a72046120c032875b26f226e23adc0b70cea057c076833306720034002839d12ea05041c987750d7e1d6c18c890b0826227c04c82211d2e3a248f58124931324641cf891f1312230e0e988c293131c8480a439f92320e841cf88dd0dba065427d93569177070c45d49858c6a4e424c0c4e903ca1bda4bec13529f925ee8de83cd00de06224bbc2c31e89203e4fb8981091b2374958813f0f06203c24649718d321a3c02e47e5826a1f924b6c635288525ae46e83a10551259e27486fa92c30d5c0b385030f59127e23d8e7c87b31b9424f83d909be176c8d6495f856e0c848ca49598bf61bfa4aac1e52385253e0ba867c928b1174849477d8fd61df40a58028928705e406d893783161faa06dc0cf01b600a249ac70b01f124be2bc85772a0124ae22e9507085d249e31e88389213147c4848708891b0e6c1d0848c82b313c423a866502b21252492c323064a2664032898092470e3c3548f5a92431ce4211491f87420e7c0cb84fd26ad24761c7921a91bb23740e688ba923323d450b490f94060cde27b839b074214744878331104a1af45d3433187420e7c28e833710460ccc19887d0905b20b437749158bfe4db219bc3a1073e0f5c19b833926ad1d862748760921f0e841ce84a7234e1b7a486d467121310fc44c4803a2a61e047e488032665241e28592a0920b0d0c2494901801a002400281410eea4eca47fc5a725110a361a0828c91fb0e3414645b7830a1aa498542a98c7e0aa2109c5b70c6a2714a8385e50426486247dc6350de217944e248f986b224ea47ac1d5117523ce09a8817813606423cac3a1073a059c25488170f2a29b2478c389051923be3c6921491db1444a1246738cb219ca475d02f264923a627c83d6837f136c0df40e584e60392473caf708a62c02472c38504360a841a28f1291c7453c43d87cc91c30e14a3b45b789ce3ae4999813510ee3df42db48df89ce195ca8384911d6a11dc2f9805c91b716ec0fb827b09560c3c12b864d00b923661be876f28d2086c1a286750e0a0a8246bc611126123568b7873491a70cf48ba48d1871a4622467c7230ab923362cd86cb0b8d22962be85db00b9078e0f188a4915b078c456476183c61d82432c1e310c921b60f1886c90df078c43744c983c6132230fc1e30c3d172e0f185ca8ebb078c3ae40f983c603e2301c1e30c050a360f1828c8747078c1d143a583c60e9206ac1e301a900660f180188b5f078c2d7456983c615a243ec1e318a1157e0f1855e8ab3078c2ac455183c615420bec1e302f9153e0f1854e8a67078c299487583c621d21a3c1e3068d13d60f184f489c7078c27144db83c6136a233c1e308cd116e0f1845a87b3078c43e419383c6064a1d9c1e307b10e9e0f183b28687078c1d342d783c60d0a064c1e301910b4e0f182d68433078c16941e583c6086202ec1e300b900a601481e3924a078c0f248cb89f211548dd86ee91931a54619449f8682134c38c43e1a206127c89183e120a522f643d914f0a1222f40da48c7a376) (q (ReplayFast.packedGroup 6 0x1f543608af712af0f4458046c1a6d205347a683010c6a1794766898904f91166005802d0332295c22c84670d81116601684590cea3c5c347864902be295c56d8ac715ba114c01b48d795b62b744cc8aa108a6235a22cc4fb15b62b1c56e837508b20f42492c517247a1e34420d1531e9a15b631a8090895f2b7c5729451156d091627c8b02845b14e40108375158d002e45385170e6612740e09519048a14744118825105e453c43d91530eaa08b42b687b9247a19d40af8059001612bc42092470c1644ea420c199029a510c15d83190322009c17494bf0619002e43d946715c6002c58b468f829a4da44924649898a4dc22b6cae716362c641178b0a895f525c56390ed15a9104e5609451160d0c262f1805c85372b9c57c8b0308a652e2122d5190a3a208c412914f22a608b4a58889915cd08b652f8a5714c608bc53241438c3e064203ac34512ad00b628b80df1aee0a6c016916f00ea15b432486550eb204340a581431112264c1e1805c80eb45bc0ed8d770e6e1b1c420402d8a2e1cd412f81a10822037c0e085171dea09746bb818f031608b414d814b0286264c03a83c1005a0f0c277819906121a3c12285f722e10c26a46846b085d091625784ad0d1e265c02e832b0dae160412289a2805b145c399830920ba428c836802d0826028c48b80c4845b037c14d8d770a2e052c0a189930316063c77a84b900ee269411685a90d1e17dc06f90f0845b35dc0c584b90b521a3c2fb818f0296037c1168253043a26a413f45f78bfa17dc02e422da5de08b42e283f4934b35dc28b81c1031612e433a825d1dea5464399860b0a3a44ec411924710f62c643dc8a629327264c0144435953a4e84557429b853607043ac810a85373bd46bb80df09de066428b829b00de26940e0814b02861cd4014840b086a007c3dd86d5271610ba21ac06f2442037c277819904f200bc21a87bb2321269677a80ed038209741844435a85a10d214dc5171aee062c076829b0382063c25c86750e6a246c577889b14b10c2628b87330c1644ec9238ae32962298a14dcd7703163bd407681990382052c0c784b90216094c4d6802f13522ce42fb89a506120a6ca2949a583f619d4a8c824703d209d41b389a5256526b612980df04f126a696a83f4934b453c43d81b70e0e299a4d1ca8514d629c453b8a730c221154a7f49a18cb245ba4cdc02f1f09105e05a948d081a25c21eed05107ba105c874499986f234222dfc293016916e62dc85bf00b9264634786c7132106fe1c581be932f5284444499588ea15640c1499385264c0a4c5c5110202262c26d499190ce5402319c47b0c65263e011898b88fa4fe24c4c0cd0c3e260e47a819092ff453c43d923d0f72057c33a84b9235220424bcc14d0fd603349b480d90052145c485897912f71cdca41497990f6453c2fa82d704562042487c25322ca25cc7b0890e92eb05ec9ba497383ee0224a3e496b8d3a24b60bd946880870d4c021444197aa11045f248f582f223d2494c18b124b06bc0f6c0cd03d920ae0cc8253070a1fcc39b882b2906247e2fd866e923302d43be491185822152487c0cd0051002e43d87b9229e450c7a6830111f218942b5923b001523a61b488e892171cdc4154901a92e367a47dc31f0c8620e21f1c47509ce0f8a47bc4570a3123d60b7802891e7113ca81861f07820fc246ec4f907a11b06550837715ba03dc36048c384f20a042bb93f48d832a845738adb0d822b72382c6750e0a0a8a45fc1b328520bc2451c1f722ca0a043798e8e802b13c400a474784364efa38ac22909750bf6a10819285b3064c38a41ef870a518c45141ed81b200a20b0c35b10f6519c2c6914f0d0248ec17e816105b207b40f7874691471df418b80d9058200a2082c4f1029a19649a794f70fd50056459838d03321b8c796871d114620aca4186490caa025c27a84bb0cda041416380150fd5228e38e882b265a14cc32488a29177086ca6f48b38e3a508430193e5114713d43498714913f05a43bdc77b001d219e2fd85f500b92196825858480ff20bc1a9807e90c30d64951893a90bb0d740d348298da2434436b480f8fbe496a404c5e51e1920068c2942288430ea421047f582e6156c34b94688f2313f43fa47478e8e1e423fbc51f234220823fac4f91805094612887948fe71b9c8f64005800a22ca3a1c0050e8514fe002853e811f0014047400f800a003a3a4c0050e911cee002873a801700140054795800a1fd23c8c00510111e3e00287f68e8f00143a3473f800a1cfa3bac60d1e31103e66d840e8ec73bcc62993d5058d1d7e47d916c8eb73bfc412474d85761e8a14bc21b052e03b475b46c18c22114c40042858f1a1e3c19d87c705091af627d845307fa485407b86110f211a263a694088c8b114c30894fe87b320943c0915307b114f6076948a8a772084246d1a107a1122e1bd86dd032e453c43d82fd0f9d106e15d8f1287cb1dfc43883d9890a21221d0c37b1fea48fca7a439f867e3c3a1cec0050c7a01648b58eb910ee049c09d875302d2216c9a0877887371e3443f87b9247a19d40af852c866f169c4bd400591760012006c77f104621c442d841b0a3d001647b8919000a247a004c0990249001636d8a21066e001423a84e9001200342878331294e1bec32783330e1a0fbc1ec433381f2172c259433189d2) (ReplayFast.packedGroup 6 0x13c0f7801b0b5507be28b800b021e3bd49b4804f09e21a3c0a687eb019a23cc2348435003643bc17f88f683972b241d48aca809f145c005810f1dea11a406c87390786072c027868f0782022c1f8404f83de1a949b481c10a1e066426284c7096a0f040f6870d04a651c4268820504fe013ca40470d83da042c3618719067e02d47b080288d8724f4963868083df3c5c324868e83974da40a681c102f21a3c0f684c7031a07bc36184b10e220fdc0e58f9e8d87143c38b833f071a1c3a1e1c3c3021f0364005850f0dca145c361810f052216ac34f86a50eba219c49795010b021c3423480df05011c36278819911ae0fe44c7808b03da0a022d5c43509e207042878f17096e523423d847d03da1c342d58918821f03640e0810e8d87036400581c10a1e1b940cc8517046611ac087852109e20a44413882f0e9e1d543cd88d7131e23ec33a869f0d4a503c433884f2a02217c31a86c306462b8247dc0d90382043c28b846b0466148441787550f3610d417f484f8dca094c42748d781be17fc21842ffa13e12e488f82ff239a43123cdcac7156a2954569877d86da5492087c10f09fa1474412882f22a61d54257836d08262c5ca928ac28827104c9238f4c829700a40f6814a8e1b07b4149814b829606ba1e1cef501b21c320d6c3231071043e52b88fb14c9036600580d925de05ec3f3810f044e08843cd40d980161a5428b81ad01b211ac2348f171aee062c08741ad8d2a070428781991f8a05349b48edd078605e40c6868f03da131426384b3035a0efc02e82570e1e13448ff470f821602d4a7d88f4835b06b41e1c14d0d2a12e4760810e835b4da40bc818d0d1e07b4a6b81ac81b3002c34a80d91e2e043c0c6919714fd036600580d9035a0f0c0bc816f12510f0e119800b0d2a07042878199097212dc08791cd078611ec23e82c7223e448484f90c50e1e0bfc73a88d6835b1a540e0850f098a131c0d68649096605e40b788f5264e0a4c73a810b0169036634a850f002600440a580d90efa06bc26284b323b2476c2a685410ce21b4a47bcacb159e0ea456448d7959a2b1c54f884114a9217e5718aff14c62abc420c0f7296120ae779875c8e1f1b94387879e8e3715042a28543058e488a386c5170e7211b4a8191208d8313f4a5b410f83821a5428786e50332192425b948d0d1e11ec23e81ed035e052c0148293016a043c085871b06a20a743f393d68b6716cc25c468184ae09f22d9cc33279a06222d5c10f02161c6c30b886722e110d60bc816f03da24da00dc4f10d1e05e400d9369029a143c34f86a5126a219c2d782570bc613540c884b50c3e4ff2148c5f527625402116c4d1064d01d634f86a510ce16bc03a8ef283df143c3868719067a3aea0e5cff9004e027c94b857907e9056627c8688805b00b46b58e010c86379a016d2831ada18ec6b1400b962a002c016885f001600b40ac8ae10dc220bc3aa8b1127422afa016c02d09f6145c57981cb005a2b84005822d15e6070421a810503420fa4129829102f64bbc3f3838503de16ac45780cd0883219c13e443589e21a644c886028397072c28f42918b9e29841488abe87d32bf43228aac845b2b8400585170dc220bc3aa81c1045a0fa40d5882b086a1b844178755104621ec78d8abb27422bfa1f4c0210dc20bcc33d844115820a461a9829a845b070457080210dc2208c00584f10a2e0534485822d05220aec1748fe312f50a460058a55159a25e421e8a9e845b19ec58841ab95a64e8455a407d87fa0fa2005c02d00fa08b40058af915de115c4538ac516362c2c0e09519118d002e116807d001600b40d581c1114e13ec1488af714ca2b0c576835311ee208c14d88e315aa4b445584291852212369778459a39a1f9a148c29111f50a6e1b788231dd220ba148c35906de13ec37083d705222b3c0418ab4835713ec116807d005a145c5728ad9156e2b6c1af84570a3e20948a984af22da11d431a9305045a13ec0168adb00fa2b6422b851f104a454c2578475001613ac5728ab706be45b431a84950de21794a5181ab22e2235a116c07d005a08b45738b1b15f22bbc1ac84570a4220948a986f11e9a179431a82ad15090a4691d8822845b00b4005807d2142145c232829116122bdc57683a904590a4600582910a2e1b8401088250cea2102148c1c100fa00b452b8ad915b60dec22b85b30a72057c33a814d097219240c880690d1d08b622b90ee80fb229c016807d16362be458581c12a3208b4562945110ee1f541e88b02845b01f401681c114ce4da414d8b0301ee2acc4878a8480fb002c016825f03821164360836f132e01f457b8a6515860d4c1168393063e2b54541817b28d22ac421e8b00845b13ec3ee87d512ad01f6360899706de13ec28b822d0522024431a8f4d10e221dc3f1914f10f61f5496888990e1201f428f429194b629742468988845b1b044cb822d11f60d641b784fb124a266477682fb0d021a147a6830107263c642b587d70ba6453c245889903be0a44052825093332b2c5678ab5159a1234a2848fb94be295447d8a52932f19d434e822c9313297ca288a528d8313ec56d84af10ee1f541e88adc88b313ec005802d08b21b0478b868f098a130c324815f124a2bdc5328b01100a208c1e84925924a2982360c14d1dba13ec33a89712a0a095c43f888522a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc39b83e903b619d43a581d90b4e0f042d585fd235e0fb22d5d3690ad206f4986926b0526081466d805c8ad3486c06c80dd26b90bfe17f89710cba0cac36b43ed804244ec5858b190c762c6a11ac517001607640ba817f26d2145c94384b908f608d439b810d11120fa41df8f170bee0174102926b12323c321f4c51705b708cca9b4235a50e11ec0ba84b913421cd436886d50cba167402e81cb821a22220a1c517001605fc03a81d903960e3c48e817526d21d2c11a869f0d4a17dc16d83e90ad2095c13e827b01a2266c0a143e98e721c2c44481aa85b71a7c35285f70a2e24740bf823308d623ec89084c50e721c2c44485ae846b0e3c37281750b66108c11a873883970fb40ec40758a2e002c0ec817502fe4da428881cb08ea055495084b50b4e01d41c581bf2436004c0a1928880eb072c03a8517001607640ba8511254219d400d917b162901d6005851702fe076448e81750a224a8423a84b50b4e018416d930d00ea498436180ea85b74a2448e424395f2114c58141cb85b6145c23481cb003644840bf800b0a2e07640ba93690a2206fc0a8838b24361d2c1298cdb0e721cdc12182e3812a0642121c17511f616cc26284d50e161a9443385e30b5d072e16d800b0a2e05fc0e580750036448203ac1d902ea4da4288874b24e61ce439b9109123a08d434f86a510ce4c3493082430dea198c03a85b105c62572121d30d0dfe131425a83c1052609f211ac1751866192425c8f170b464b1c3cf82430dfd072e16d8517001607640ba817f2a06448484f85210e6e20bc80282350eaa16ac02781cb21dd0b6e28b800b02fe07640ba93690a220b6c129838b037e486c0a88f7329990b6e28b800b02fe0b6c57983e9162916de827911b21de2cd486242db9f8a07643a586e507621a5448e84f318660b6c27a86151316054476e41858e1606122d6c475096601cc950458788ea05548df4569923a108c07593d5261a15a225fd4ab013e4ff222cc36f06d22fa221dc4bf0a390fee2ce84b887db247416dd30d27aa1a54619817503de12e478b85a302120a4c96380ab04f9090e171926a835713b42d7418591121d720bfcae10016145c0ec8afd02fe145c12181ab09d2061421d82db104a1e048a2813529350b6e27c83d115e506ae1218abf15fa05fc23a82db08b2208c412882f23621e043aa9145008606ac09a80ed243a0fb41da844907f62bda224c4f907fa114c224445989f20f4458983fb86a609c457a83250c7a20ec40e8acb06de16dc57c42db84862afc57e817f08ea528c16d8825105e1d54021892885b72c4c27c83d104e22bca121c00b14890616371817f08ea066c28884e909be0fec57e891d01da0fb494383b50aa2006c3fe417f8016061457e84f9157e11640bf8243104a1e049588b04848713e428e417f86a6291c521863f064a14741eb8825104e0cd41b7836d06d20dac3e0874f149628c451d8a3705b61b14289891d1e961aa4080829d03d616b40bf861f048628ca22cc00b0a2e076422c83b100162bf455f8a45160a4ac43bf878110f61f640218b1515a23c6c3f38aad043629fa22cc00b078510ee8e1932b03b5104e27a886e863b4e6c7234271a3860ebc90e41858016145c0c28ad9156e28f456e845509f2147c412831d04e2076218ec78125622b7ca7e813522a60d742488ae5173645b213fc73b0ec90616119800b0a2e4c74005845904fe0d5c55f8185021e298c28f83250876209441783d714ce1e043aa836925621e6c2b98a5e830b2afc005845904fe145c288831d02ea061423a84e911da4a8447d85a7123a40bc99a87370df506160058521104a20bc3c08755256216ac583818527422c2a18ec31d09f2147c412882f08261d5423a804311f606ae48e902f03562b5a18ecaff16020c748b5427f947228c45238a4106a60c9427c83d708760da45258a3b030b061413f44598016235c55f89250922161c27c851f104a20bc3c087552562010c22c8a5e8b0f161c57d492591ae145c49284f90a3e2094417875503b2010c3c092b108b211d4a51892995aa253c951855515ad116622c8ace924b2974580939b15f611d4a518acd00861f743ea894f0a3e13ec58148d7947228c452084f90a3e20bc3aa80431476116634e902f08b2235a48fd1512a49124623a84e90cae124248cc0dd01b1243e25b84b302f24c9a34cc6991329242e6f58d6f25622de2240c4d5090112b66c98e5525622e6213fc6a90b6509c6235817522421cdc39c891d0b6623ec34f86a50d5212b42628867220e1bfc9cc827104fd23fe262847b0df6247c8d648fb82ea144494388ff096923de7d488f38b8e15ec11f43b18e3a0ec246bc1bb0971235656a8585162d217e02492608b0f161c95847118a3e1c3e412882f0eaa2182386c78d229e1f5c4304435886a2c2a257c0dd0861104e3c09153095e104c5248b0925622b0a31fca390c7e291a347ca3d25622ada2d5cadf14862c1c2c28ace886b292c562939b16350f0e55f8b05148a4e6c58942ff8d2a1b1c46a42918caa256213fc7ab21b907be34a85b281b3264c06880288017229c005401b95fa114c579400b8016006c8028389242e1aa42878f4b01b2066428b8739052207bc30e82530fe6017443388b9250a54020f7c17b0b4612e2087c4fd09f22972027d0c505ee437200dc10f0016) (ReplayFast.packedGroup 6 0x12c62a686a300ba219c3404441848e16f411f81f903f60df41e08007088209cc13b88d9008e073c69b88268883153425886a3124a11022a6d3bf26621102196c6a900e1038e466807182f60c62034c74f021601c4034807580ce06342c0406980e2027c038851708da540c034818d00ea0434027407589721c2c027c9a3213e013c54f4069aa06145c236806927fa4c9c0c6854c80e3038c2db91b70036145c234874f021e002c1fb859f0472472403881cf0fbe12e40c8851f1186228c33a813510462094390914f0f0201d40d294fd065a158456245b781c6145c23485b707e116fe28784b3096a1d740bc895b0b7d17663ed89588b7f04bc41545b78016038c00d851708d216dc0e7823f0782001c12383950b7a07ec28787210b7e25642ec830503221a7c3ae92e11de516fe11f81fb048e16f40fb879f03f200bc980866b10bd15364d190dd223e427c17d8a9e81c7006c28b84690a9a2bac8db800b0a2e16fc4d2887303f6038c14049a5a88e0f722dfd1b707aa0f74575454d8016091c11f81fb119a07e428b89a50a9a038c25c816f02f223d491c85be934b002c00d851708d2188c2dbc10d0b6d268e865907c9337167c4334991932209d24cbd43b101e00e43154995831a063c044946b01b11abe35784b89307449c83593af2245246612b8eb091b30df43f9471b84a6499c16384b709b20d4224dc1850609089e28f8823104a21ec3c087c111b2068c5988b5f09361b0200ed26d007e169401c8253003a1cbc8c183eb230a45bc9ac917104f619bc21993e7043a03443d483431305007601f926d06fe007411388ab05860b0448c873c803b0dfc936803f0e361694129801d0bee11ec8ce91a902f2264a38dc25327ce265200ed26d007e1694373803906fe094c8b8827b01ba034447a8995233a46a4106801d1326136438d499584a6461c10e84f5058a03624c9c50f0e1612f24c8d3f3058d1aae11486aa8ffb094c3fe498f853a0c624c5c5e51225262675d852c87bf1b941ef41c988ea07224bdc57725852566963895892f3143c7a546ab8d560c62357c47b0d5d22fe23588be92bb06cc8b245d9877e12c418285d912b31a0430e495783ca0efc2de83f4927b037406888f503220d0c49e83c10a9924f6a1284b900ee143c2d4933511ad209e27488670dfe178c0f2466b88ea1cbc372850f104e091c11f85c303ee09cc1a8866b126e4a84a328496926f062c24b45b382f6024c2d949338a1e3d2c35489331163022c458493383f24e1498492c6925f00440fc88f2925305e40b788f303f20362492c34504ae0c5c351805c91e7092411f85bd239122c618c88b1062d22fe397916f09da17fc216914109aa133c30d84bd0d461aac02e939903f60922458c2c1044203622cdc1f7117d0f8628783950492091c4a981fb10c6061411283db07c115368db88b082bb0c6418b82392819038e0e787df003e0e540ae854d0c3623cc2cd85990b3e0f6c18282e1047e511439780e304e6215401182c691e7073c1ca93970492254c92f80e304e6008ca11461ba39a22c22d9c0890c350c3e9c280d111ea06442d994a503ee254ca22830f236e1da425c45b381ba03642c0823f005e09cc2d948d7a2de1cba0aed1c902b922c67c8815c8c37063c45880d88c03073c9c145d990e6176430087210c3505764798246808f073c0bd8191008e4b64932802303ee057223ec23f0af6489a149c47d05260fa242fc4f301c6497c98c48278a1e218c8db94848ffb45c442f827a87c30f8425e47a18afa16c2373c6e70bee11823cfc4d907c11ba60fc82408c57094ca17917080db1b0c1bf82530b8a461c04f8249048e00bc14e821f00da22248c6805d12e20d4431586d28d870dfc01c82530c4649b401f85a5075646148c1861908561cf4374827b01ba034410688f5043a027c310c1910b6603621d5c03f24da16941bf803904a61cac311863f0fbe46148c1861908561ba4489827b009218841d584330d851e6e60e884916551d3e0e2800a8e9713ec27e8c1e8deb133ca12444b8b8a027c123939707ea0f048db94e708960b0406c8469232d1b2e26c83e88d8b00e4311848d058e4eec8c286d323fa14a2088c253086600fc1bf8039003e1cac31f86c30b8247f408889328d874e5c92f80e306a2008c9dd93aa8c7f0dfc129917109ae044608886008c670a0413c85f7068a18ca2d9c19d0f4116c69fb82808b5707dc74791648b0346dc93784b88ad3464473f85c51ed216044b844d784fa15fc13c449b865a0b7a1f6d2af0c3617dc3404187844e061c24d410784a6041c92d801304f209f4a16857f0c021764a3b43e989ae4f041a843e188f64f04779805c860f25c4a078ef283030604149830687ab46dc365859f18c212e217fc35f06ba2dda0d4c3fd01ee06a2005c00b15c10abe1f0905321ea171c2ce83d4846b03dc36041bd8a2205d40df417f89d20aba0a1c50f0bea17ec268875d23fd022e0c3818101b101d65208a37242a28c2005c00b0a2e0764045817f04a605d49b48511037e080c9e38074811701d40a182350a2e002c0bf858703b205d4288874b021a222417f873703b60fa42d884b508f60fb435585f70d5604344449369011606f4a6285aa87db19d42e883ec811705d481785692012022c03b45b18a2e002c0bf80750b0e050c11a810d1112)) (q (ReplayFast.packedGroup 6 0x371a0fdc45708a637220fcc86b1999072e16b86fa830f375c2298dde830b21ac66c418189f23012088c777001d043e27c84fd17d9041e1bb823481c70f241c940d98b1620ba068d51f16ed021611791a111b901c6064916480d72bc42f68a9080d32b6c2298adc80973f1432e805c808f083c02580490fd500fe5a982ff1975007693b81a68017002c023837f072e002c023837f04a6145c0e28039007e05ec0e786ab00d21b9c0878071003a03b48f780750e5e0fac9ac916f22e209ec10d93b5230e01ac1d28635016e07ac0718619056a3fcc33785df03223ad409a844f044d01d62878f4b0d52263a038c17b0d56073c0e2837f030e22bc24685f70d8614d48b84069808e002c01f817b0d56073c01c81c506fe094c28b806902ba1fcc038872f10ce45c43fe827b240210cc02492dc80e3073c01c81c506fe1cac0c3869d020e0eaa036c32d14bd01a60058047007e073c0bd8039038a0dfc28787210ae63d2c35488ab021e006ca3482c30a3e265c39e8825016e1e04034885b00e100fe023800b0a2e01d406c803f007207141bf82530e5e0fac00e86e326b245c48f783a5240203440bc918509a61c6a01fc1cf00720714395803f28760f0c23a806d033e134c8c688f500de12d2036c1c5007e47bca1d81cf00720dfc12980d10bfa0c1c042920104f218ac13a806d0d8902168c28085058e49c425940d186fe094c8b884611002480201fc1cf00720dfc129926d007e1b0c8c191850b4a11ac00f85f70e7a12bc13d80d1041a1ea447a821d0c41036603a800b008e00e40e2837f04a6145c0e784690036036439781110ffa50ec8f7880f16221bcc1a5827910aa0b1c8c28529106e2112088c37f24da00fc8c19185088e1cf4489818081b300e40e2837f04a61cac06c87fd23de203c1a584d7132209e206cc72b06fe094c31f86c30fbe04448ce407580161c843118047038a0dfc129851700ea0074a1d80d9033e13641a5918d11ea4804037899281b3002c0e291ef039e143c023803906fe094c1f4884f281e12dc9dd818b260e0f0a03ac04700ea057442740758016011c01c8721039e071408786230036147c412915301b201d4287818501da47bc3ab940f1dad0616005804700721c840e781c5021e188c00d851f104a454c06c80750a1e49b431f870b27524a849dd893680eb006c005804706fe094c28b84f300ea0dcc36080ed24da18fc9038185131600020c2c3e907bd06061bf825322e211849d4942282bb00044c5834a81bb3bdc41240d994c6294c3778a648117298ca4b8a5480eb266456a404f955e03dc57f404794fe002c7d2800b008e4c6c03a808b038a027c1cb833f070604340278aad03b64f9c0f391b701ba07dc2c392b526d2174478b80d881bb076c00581cf078648748e1818b07ea222c25c408b80ea002c023931b0c4615a41cb83810396013a03ac00b008e145c1cb8383046611ac0868aad20fe0a3c893404f94c22ab458a8afd0d7a2bca023c00b1f4a011c03a85b3008e013c03a902f021e002c1be85171266022c1f59385116219d4556851d28f2208c581862f14cd022e1be85c50d3a09240fc88b080eb013c04f8047009e002c28b807501160434444844b07d61cbc8b7895701ba07dc0d5822511e503768b79493236e472499a8f5481170e548db850f18e2218c1f082250b8608e40c0849a80eb011c027800b0a2e0e544979301047e091c01781fb03ee16f43cf8075021a0fac397888922de017499a808b125212e2045c3c107ce03642188273058901d61ca850f0e4206141828959258e176449e830e809f011c0058517009e01d42d9837d0446022c06e869d062222fa06ec8b101ba07e412493990c65022e1be893280eb013c03a804f008e145c045815d07aa167c9cc88d682bb022c02780470a2e09244a981fb03f2057411d823308d62bf45688aad162a2c4455f86110642437a11dc72f22de16947ed83ed127a4ec20aed1b7021a22244b88f5501b2008c47a85808117002c1ca804f236e011c28b86230a1e1c84638886307c208942e384ab12f624f406f83c280e321745614069947229244638a42809f011c02785b3047e091c0fd81f9119a022c18c404f8a2e002c023806900e204342358233031a013a038c3950a1e01c42a08fa90d4a0904374830503ee168c1ed8089052616fa038c62300e209042e385fd270a09ec1a2899480e3143c1ca81fb03ee06143cf890f060901a6005839500d208cc556810d0a2e11ac4d140698a1e091c31188f6808f1d3c0858047013e011c00580690a2e11b4a818071044608dc11d818112f205743978b1104ee1bcc422427784f60a0412a860082bb123403440718e9e540c03480710cea1aa4290882310f629843dc8b1481c71a8c9df4047801601a41be851701c6088c0ae80470492170c2e2818112f21cbc0bd892504f6179443380010fe5060648c861c808f0884111837d005e07ec0fc80070302249446c835100ba0b04014840d016a09dc2f180470ae604320aec06901c6088c005851708da540c57591cd07ba11040ae848d0b8d0576005806906fa15dc0bd815d155a19d4a3c8b1488830df431186a90b8e15dc0bd815c865b294c9588a3081c7002c034837d0a2e08fc12381fb01c64c042de832d021a1cbc22084b104e609dc0bd891311b2017402386f50bc5) (q (ReplayFast.packedGroup 6 0x351c3f185c71e9a0c0442d8fc90c6a107409a80811b0e0b5486c40239bea32640e681c3004a02641cf83ef0586305c5c78db90a120d5c10880231b0e0c7c08c83210481084628482111cc1008e32c897300e2008c04044c1a6d201c2011c02302850fbe1b781c3039a33e460b8b8f01821424a90877f229e48f40db815f01da4bcc1d08db8842308441918774873f070c0128397982e351c21e8e3e86670d141cf43278e3a0fba102c25304f645c41c686e51da6081419386170c2a134426585ae85bb0d7416e42c58e3a0b12170c09906650b0e10d92ed05c20b0a199c8db12a5080634b9463013231b410d92ed047e0c3447080fd040200a2170c0ff01fa0b84014407184a601c2188c4b90c92172c8d6426b9de61a9c16b4143828a054401440259bea050c0e181cd171e08247328c171c7e141c1998d47004a36e41c686e51cc609ac1888d871da632644b9839686230d5c18f939b04820c44725815f0cfa395a135c4c1060500960e18c171cc60e341b686e50746361c2df8e610d2e09ac9518c990f1a0092199ce3f1cc648548a787d70f1a454c18088610bca2aac6c3432182be3e02064c697071a094c457831709ea0b04064426b871a0db41ab83931fea09043eb80b702be453c45781b701da1cf4a26420999f2030c7314143828637d20dcc15f01da12dc385944c8287195473281c30c02305c71f81430e3a005c17e8e4b1b0e4ac43bf914f242a351c089947b1b724b0472b41438386305c71f85070dc639840dc838d022613046dc825306da0d5c37183931fea090431187d9016e057c72b878122e2135c28781430bea361c3ae92b12542392a0dcce61182e38fc6a3921501ee1e348a787810fae53d48a280b7026a1a0464c86331b0e0c9495882091c9636e427482b7037246b437d8e570bea17ec32781e50a1e0c841994209a562392c2748c99235a1bec04c85f50bf6193c264826b0412091a340c3570c420c9464c84891b0d0bf638e83b90cb217d417e86d087df0e3445984c328e21c5c30a82fc86670ccc1f744c184a6359c64d8ed300e325cc038411384a60e340f1811301fe13048b884d70fe6219c27a822911a118060e1860119f2305c71f886b0efe453c90a8d470d023984a3d82c527d11a06435877f229e48546a3838d0a0e0db40da815f036e03b43c287fb01821a046dc8a6d1cae505464c861510da1104725895f065e361c4488e1c888311d42204681a5e63262336c4f528e118060e1871d19f2305c71f8e61018221ac300836d0a0e3fd43bf838d0646453c64c82971b7119560e68b8e858b458434b866d099a130c30b8615058a017432a86cf0ded19ae19294b48c7f180467c463383ee2572315cd131a922f04311c3230621188649d839306d62f02304c47105510446088814083c3077c0f087ce8c03351c1558df488a318f41af88c4889b12842264203840600a2210c7b1001d0cbe1fe845108410c0e9e188f8842314241b6867b0646226ca2a80ed1102221c15187c70eaa084419783028bdb0d9436c43af83ee45942d583af0365171e471877e8a7f3e2c2f643c58b8e0f1227fc35905060c7c021883d0fae08448a7848b09fe226405286850e8a14fa2cdcd992741122645184890b3517f618f83108bdb48f444c87b9024e03cc33d889e8b9b19ec43245c78b9a171a2ecc253070a24422e3c5a3239a0a8a2e1c3f90b3a0fc2047c127011d16fe31e832504e516de391947a8b671a54467458b82be241a2c0c369041912be36e837928f21f4c33f8683095d15a612c802883f307e45b7454d8c1a238229ac2ab176d13ce27486f309310126024832689a70aec77984d287070e0c14b928e8403080427a44d988a62e1213ac6e50e3a19641dc94210bea09d2083c453020d134e15d8389284e0b5c353822323d1095612c83e882fb0aec1c3819b10aa0954779817c896718d47a644b1868a0bb2257c7b10f1d0ab68a983591e9a1bc431a85e5055a2aac59b44ab951a21ac51e449b84361c14636446d83ee16ac24482f082fb19647779245076605f49c644618ece2c8a22cc4f709f238f2225c3e506b23bb4245826510910d3e233834f0745089e1139078888f1caca2d439da2d621c48a7923d073a2262220c4e9294e0cc2206c35506a62a221f6c4f909f6378a1f5c13b026e1d0a012c21b28d20c540af8025112d0fa61c2924e87cf03f407f802887c3086c04e9300845b0e3428794710c2a21b438b869f0c2e1b8c129814310ce22e49664143871a094c7698143099600041a585e501a609ec37f8327040a194427a4143871a094c0a1917104f6034c102822c830b06145bc400d86ca0032064c0c909ad0f7e22b84531c250f6e1b1868887ab184422a893087932c4c4108a94878713e48d283d0875713e427d8c0a872f07dc0648f3d0f4216aa1cac5cf10d6330a1c0c4571c450cfe52580c115350cb690a8e48864311d447f431186e62582187c4e712550bf638e82fc861b0e143a3416f82de250a029c37d249d00c60188052846f08dc186430786da116217fc00b16190b1634889768587094c21942938d921da2140c8350f3104b61c2812c84ef0d9438942758e3a1822139c357103909061b687ac84770dac1b7836d178908d61b5836d1785089e8a48424844b03dc811420f86b20f5a106c35707ad07ee0fd8dd308aa) (ReplayFast.packedGroup 6 0x25341748ca8822300d408842e986c2548405c8223834a00d429940e582fa088c5e18aad039a347c6a28b5b06da1b7ca68882502be1e04625914501323e02056c2bb033205343f5934505d2494c05680e4844705f45e18d4d091213f4111851d104620948a787810caa07344b28d1f1a5e353c5ad836d2962450c8a294f5017e02eca1b886b000a1ed47de42238a2e122439b84fd09da1bf437d85f305ae347c6a58d4f06da1474a4b88231a2a22f41118c4a8913401427e851d105e1d5432a81cd1a3e352c68a858516b50ae604c848908da51144a982b90ca2266a34fc0d702491a4627c820c8ae30df42b8452786c2149a318c4ed088d0b1e31882c684af1b940cd8c3f04ae1d8a2bad101225e42ec2ba91148d030edc8834677866e4d0c6194671904a1b7a1ecc3d90a3919560058efa8c9307fc6ec464190b6212405b880882fb070c0be463f8c22377a315c7671b3505f60e2817d15c1188627c861d88aa1462307d1530f020d9442d8fc90de202dc09a85e5245912be8a9875e82530de436e824b06c2065436f943728f2015c4118825105e183c34385eb0f9e1e0420284af025206920bec1c302f91866a9685848b5f13ec27c8b868b131174109457b855633f2269c4ed0bfe162213ac2ab169d05f65568abf04ea05f4269857a848b13ec12244d380162c3427b81c103361474411882f10f61d54588843714fe291458a8585071e134c56844bf8cf214e213ac1c102fa2c4c1ac836b0ffe0bfc27b8274855b11d40ba88ed097e4a1a13acb110d121b7c412820f22a60c8c7a68ef7055a18d49c88a4282fb2ab42d7857b157e05f413a836b05fe2b4458a86870a71172e0cd838705760e647778ef3076516be55f857b05fe0704589858f1489166e32f93eb27221b5c36882bf254d163e06e86de8af70e4477d4275871e09d227fce7509c6470a268c3772861099e36d83e500aa099c7fa441d89ce2412209c16d26c50e5e97a8ead0ce10ae67e881f7235a1be41d6858f0986132c3288ef30e321c5c2d0805c82c31b8c0f1915d01fe22b2011c2b902c2008c06b85ff22e2070c1cb42b980460ae4209816103b61c846fa441383a637e2011c1d300450ae60e184ff02c2104c0e682b91342035c2ff916f03b6482c8b886350e3a393460c8b9109a2362a209c4ff0572305c32a835702c2035c2ff9171082636ec7208d49083a362479e8c9a88270d5c0b081db07221cdc06b85ff22e2104466f825f082634e44b18d130c56141c19185850b5e09043eb87d902be453c3c081b701e215ec69e94f5034a04f4002937e8af7143c2a8441386ae058406b85ff22e2104c79e8c9b083a38fa209c16101ae17fc8b884128aa3154495044ff838613fc0b082b903b61c7473244ff89fe3982199c979200a15cc19944ff8caa0ae460b816103b61ae41c887370226351c0b081db0d720e4439b81130bfe035c2098f3d1931104e1ab8e3f083a0c946c34333a9264ec430e42c188ba245215cc391004508868a78333117a226411080ed01aa4c0c014412b82560dec28494330e0e05a433b82b90ef1093e43f878d0f9909361608147286905860b081d31be908fe23a857b0826193c8e1416588ba271204ec09d08ba04920b0c62109fe36e411f8e650b9638c42768cf9072207345c781611b0e16247c785f30bf2395c0b283231cc2326432c89711f8a1b4c2dd805c82cb33e411f84ff1b7207345c78e6506de0d549568ff50fae098c24541618b36398418f88431cae14241aa8a13255a09043eb87d902ca21ec24587810f821ee4127824d256205843f28e4a89ff070c27f823f1cca305c30c841b1931186660b85cb1c6213fc11f8e6519f2361c31f8325193239848f88099295a13b41c888e50c3217cc320463f839a2e3c1aa863f1cc214241c2836f10d23c6412087d70fb218340af88bd0f021e744578229256201744468e4a8c7f142410393a11e32090472b87d70fb218340af914f10f61e0444c87b9256203b433a86491c9508fe27f8cf906aa172c718823f1b7218842768691039a2e3c43482d91cc21f5c3ec914f0f0229b472b81ab0c7e361c4af8e4a847f18842e58e3109fe38fc16c8e6119f20d542838c9908b608fc6c3815f064a0902264c68112ce17cc2fc864f09ea1322348c31f0646361c49c8e608c43070c60b44ff89fe351a2c4d34f0b11116e27682bb08b61bfc92486210259116e1c6866308b51a1622e94908d032a9c4b389810cc2185c26446498f3a45dc1148954893f14249a441ab835617cc2fc84130eba194424f41ab89da1bfc55381ab0cc6185c437463f8a4e48722bdc661030514ce09c889e88b7194422d84f523d21e7411482d68933223427686150c2e13d40f28477093108fe04c821b28d2091c11f857b08b713b449a879d08b50b6638e932d0a66152c30b82d88c4317cc2fc845a8c0317e40d545cb8722104401145af8362350c20e8e38808f13c4a2f804689ff0aac67c44d1842a4ac468987a51b5d10763b8862087df0cf41cfc345057e10aa108c2590a9d08263928392804b1b740cb887b0f9e1ee433b85b4804738c46fa81c3182e073401280230422082412f82531426398c5c78c9906b24ef46dc83a11dda02dc378933322ca179c27f8d8685ab01c40a2944e841308245c74211804a1c0401187350c7e32640e68b8f1cc6)))) (q (q (ReplayFast.packedGroup 6 0x94c7bd46e980e619da373d3331e9a2de20adc47502b51b3e0e98b0c8d8b2d14a4b8b508d87041c57e46bd97062e04a4b8b628d4f29243538a428cab00340e986548d6b2e5c21e8b848cab088c1fd86548d4f28d41ed8a4687f70ddc1fd90228cab00340be862f83a629822e3cc050c22307a2c9c45517f515ee0058a3d15ca030c546453586ca13f4811865529a10ebe54683db15bd0bd615594b101ee0ddc2b28cea857303dc6f041f386ee13f4811851d29a203dc4128b6f1bc226ac3c09277011d003615c822302fa07cc5868ded18220dac0cb84fd075e38bc29a8e5d0db60d641558cf1039a2e34006914f11c63bdc0db91431cbe1f64143815f042e21a43e782f51b6d14d632c81cd171a0d5c1558cf105fa397c2e381a7192602dc2d543af8a6a39740e68b8d055633c406b83af192514d64d082ab19e113660e68b0c83e70ae4111817d0d4e14d436181f30dce15ec17f84d90c5e00ec04d85930d43321c2298c808c5f13f4a5c851f01ee209477b8e4689b32dfc26c86a1170915ee0be8223057214d40f986a70dce15ec36145b58b6a1f3a2bdc4fd04ea0aac2bd8ce319d218bc006446d89b22dfa0f9c6a70d8619640f986c50d9e1af435a843d0b8e11b464346b59c6a1ad472446bd96fe2e5c35e8b848d9f1b0c32c81f3055633a421e8cfe8d8b073408287fe8d872ff436186e716560aac5db8c1d180a037446e46c397fa0aac5db82fd183e1914602453582fa088c15c86a70a6a1b147e286e90d861bdc3678ca1167e321c77b88ee8d9f026417086cf12a6167c2fb46f789fa0aac67486f3a9124852374c5170de60762362c17d0d8a088a373c1cd0d850fee07b8afc82df196445a85f90be625c47e2805d02de0fec36945358d4e1b1459586e7183a14d41558bb701ae0ebc5d24535801614d2373c9a105011b160e686a70d87002c3ff46a78d8a2fca269d2151bbd12264388877229e1d4c0da83211f9107ce38e81f28573122411181cd09a613f41bb86c31bda2e3472d8a0506ae0ae43538e5c85730ddc27e851d0aca0aac4128e5f19260ae467846c38446134c24481cd0dd21b9c1bb84fd0dee52c415580f71c8e1b0c67446f7972a2e4c10790ed06462e5c80285ce8dd3134c1118489039a1bcc37446f582d21de439f899d200a2892379c6f306ee13f4a58851d0aca0aac07b88251c92321c67482b98f020ae2379c84117091ba626986e784461b161bb8691a04603dc6ef44d382fa30440be82230912073428b84d30e722fcc1b58c1b165630748768c1f242e2f8c191858504e652ec3ec87dd0c6a30343c087d508ea3f2409a93070ce72ff446e8c0489a705f41118489039a19cc1b5828118362cac1ab84d317fa30141b584f90c8a0f5c60f8323200a2f8a269c51701ae17fc8b784d31e7a0ccc6028b9f0d2119ce0be8bf2887f2fec1d6c45518090a0629a8bf28447009c683422186ae0db427e851d018252c41eb94d1104a03d407883230f02088c0d3402ba92e48f444c805905d1009e362802b02fa0884140843f004e0eb40e686c316b5164e2e28952875b0bfc2c986df05761b0c41291531e9a18d4a158a36804f0a040be802b044210fc5e284fb004e07342998b20804f13ec1ac853300ae293459085e5075a009a21fcbbd290e349455081cd16b25254a338ef70f1a209444c851f087e3472140c0e5005605f41108bc31a3e0a040e686e70ce63452373c21702be450c3c6874d16b519ce1b6867329aa3512339c6950ce51b3e04c94448ce70bcc1b684fd29a2083c0af82fb05ee12e48db90ce8b270bfc1b694d102ce2a7a140c2ff06da19ca110c6cf01ca00ac0be828104410ca61b6835909fa065c36d86df041e5344411882502ce058c8a983291e9a0c043e5863704ca164a110cd1f06da3bec1108d450dce1b7c15d88250f02454c7a683010c6a50ac657848516b5088627e9369039a2d6c8558869195e0db406183e51a9e34bc8a7923b1896450c68a809902be088436cc15103211b3e0be8bc285032f0c77d8d1f06da0a046a286738dce0e86a7082168503347c0e6900506da0d6427e81970db632bc5ad8d1507ca42ac434914f22860bd43e7826504c63c02015c0e502fa1b3c01582811a9903061b684fd104620948a78781018109fe13f85ee85030bf40e68bc309fa347c1408b5b1a9e0e841e581350ae245121d0cd151f1e3512140c4fd05fa07344d0828116b60d5c6a78d2f1a2a0a6c1e88d3a8183450c0db80c1228900ae0be80e50db22f0c0158d4c818353d409e81390e8500ae68f8673005635145ad86e9050232bc6978d151a9e03041d042818cb20aec977869d0fce491417582810da51ba632c88b50bf217cc374402b96b60db436f86e7104a0f2c3c0802a8dd33f144b886d300ba16ec625467386da196438e867303e63514373d4d102ce345236cc1cd0d9f05f48fa8efb01ca041455840e581ca1b160e98aac81cb03946a546c389fa14ce06e851c81cb05f40728bc309fa14cc4b28d1f16b60db41ac86a7a5661a248a79143036e195604785718f0248c2047c059011e0692299c1cd1559122617f8efa81cb05f40728bc31a9a074c295848909fa1474411914f156615c452844898a56352c0e7817f03a613f428e88250f02208c8a7849d00162acc1bd94970a72226491e867500b2057c2968b571a1e) (q (ReplayFast.packedGroup 6 0xe2c0cd854f10ea096420741e98a260e2c7d481e90e8907f60c4838b0ad2198c32884f50e7907d628b81c5006224840a880e1195a056c0c4818b03ea07f439c80eb09ea194c3168f2b09624c1ca85854f01ce02d20fec15b0312062c0b88517124205440708cad0716066c8d78f2b05e212c439c80eb268607f4447829e83fb145c1fa82da83eb00c40ad818903160714070851712420544656838b239646e4258862909ea0a8a0d6cc5b18fa31ec0d68c6a82b7040408181432999054615d81731fe20624a668101028505160b9927b053a1ce407540519e521aca019c2bb052900c60e0805104da071428b8031031e00cc0fa826d0592014415d81c5006200cc0b9927b1eba4c3c35c82290732066c36382370d9215d2019c2bb1e3e063c0b9927b04520e6428b873300660bc4022933b037a4b9a019c18f057605cc93d82290732066c28b82370c524bec47581bd05c64a2414e804100f20a4c019823325ca260a018c051057605cc7f8826d00623d745868191028a05440a181bf09b6096426780b5016e0ed436f403180a20aec0b9927b04523c7c1cc826d038a145c39980e103224c3c35692fb02a2151410590e720ba428c89d90bb123600c2070c1750db206f2028c05104da03840e2826d08b103863038517003611a4074912480a3056c13681c500a2038421741f585e2205439a86d681c3145c22c8e7f05b501460e282c902b610bc1888b0d0d7209b428b8051031a022404f818f01260f1c00f80e10e6a428c88a8575094a11ea070c65f0716066c8e9835123ba096407080290266478c7864051838a056c217865f04da145c02881f504921b342e282da83eb0e2c0cd802f23a60b9c1a882110321014628b815103fa533439a81f521ce417485d908f210601441de9100862305d40de81510621129e6da87671ca911ee830913c88b3145c39a442f8a2e10bc22c851d0b5e2c32217c38b02ea486c0de815105c6064447d8903098a1354156c033085d056e0ad826d038a0ab479584a7037b4da40de43cd9db2153c014808929550ed63b18824855b09b40ad82ad08b21ac40e28b0d0c6a145c399851d1046209443d9153079a44f433c86e716350ab61c5851102ea486c9b482ad037a1744a5f8151012607f41719289097a11ec33492290491056e0ad826d038a0ed4253c99f08b21ac458685170e66168428e913b227a208c43d83cd0c7619e458d43cd96321d9c56943b582b60e2c0ba921b26d206f417cc15103220b8c77182f082b70be422783b51db205540ad8717237e424c26695132922063404a81be876b0be4227863504da0714a5f83b508b2147441286ed0f02179421886a7016e1c6a1dac38b0a2205d490d9369037a05441da415b9db2056c0de43b585c64a24357426d8dc609b415d81731fe22a1c93d82590452050c3a2426d84da006c1da43b7813e465a136c26d0cb229fc2a088b50be60ed42de8232876b071413686590ba62c3427b851f14fe018428b83b508d60f145759107076e2bf21dac8250f02208c409809f0b8a1b4c1fa8675076a0f34253819108e204d4521914515bd16f679585d30716066c04f85c50f0a16f4369814502d64d6a2e9c51102ea4da40df815125720bc20c2c1851bb917263b3843715a516be411887b0e8d16865838acf292e2c2a255c4ab15b50dd66158c291666161461c42f98a42208c43d8a81150a1094537426d838a145c39b826d161a29fc17c8517003611a489042f989da1bec32885410dfa17cc02e821f0a2e168417c837504650be63589129218e438417c85c88b4319442a085f300ba11ac1bac09f0b7901de0c78077028509b6288817526d206fc0a8826d0623024c0c8426d838a14449b48175037e05441c5921b0a2e1cdc371819b0622006c23480e71ff63fdc83585d319b60d4415a85a10b5e1af428f833f1476208c362837504c609b43e745a1a1c2451c2d0900919ba167c89486bf224516867648a6e862314449b48175037e054428b873709da150437e86fb0be6194416b85d30716475c0ba8311201212e2188c2a10b420c422e9c345245606422e4cad30cf22b5a1cfc6e5071a3b4c06b839f0696213a1cfc25301ae032c37b827d09ae0e7c0144407832e1474411914f104a0deca1b8539113248f420285d30b1a19fc251879526ae111405384068adf057c2b7457989f22ec22bbcb612a1232f2115c5c307f217242bc8577138901de11580768197096407e840b019602d23c8c45d24310e7e07f839e8f1f13dc3c8460199fe330ca4b8cfa8a87307c5f1949718350c1630b86a5060915062a085430c011e1612385bd043a0174014825919b51dde95288248cbb385c22a8e3a88b313ec22c45638cba158a389c7a902490ee638e83b88ac71c4c27a80ea85330e2c0cd810102060a642b14347a3ba0d1a3bac34529da39ea389c65d0c9a1b1c389477183fe13d22b4d19d0ad20d1492245698ad24672376c825105e454c3aa86ed15ca23545244649868a19241a641f58a2e0f3c0fa95368ed30e2c0cd80eb08460a6430b840e8ec71e0438d8a448e9f0d1415f84f505411d1e537876715091d161c5819b23ba0b5c17645bd843e16f4123473da9b230ca392c22925f51c5e28b87168e37216ca908a988e2f29f4539471389ea30ca382c29d1e46337237cc21f22a91abe35784b48def) (ReplayFast.packedGroup 6 0x8a480984ba808b0aec7f88385062a0fcc33a90610052008402291551751096e3718151057645649a98385046605ec99d8190835704e4018802b009606ac5f1900508b6072c10fc6df1821072e412878110d62ff20d5c03118360da4191820d0fe21e3c0d58bfc827300c4015804b0272096c13684fb0a3a208c41288130f0221ac0e58a5f03a62fba0e5c031043e13ec1c282bb0a2e0a4c0e9873717d61bf427685f3039608a418994ef02be51cc5f84293870a29fc0fe8233161909b60188c1e84b7012c01580310272150a10fcbf503a6298a09cc031027a2fca08fc2bb070a510c9ba8725062500ae02581390056047c136820f06aa13f45cb812b8b9e0a6c28e411f805604e4025811f0255083e37181510795047e32c84fd0a3a52c4411882501da1e04a84886b026a08c417884b1067a0afc152829f2746047c45a8e34825700ac09c836d06aa13f40cb82c90a3a52c41eb94d110462094076815f00b221ec3c0952104c6050c36e829b25a21f3c0958dbe828739a4651832325e6370a015c02b16e6074c52240e190f6453c9d1881104b2096c10f821d05ae050c258402b805637940e98b04805704e4025802b0cb213f428e8823104a1e04a84886b026a08c4258833d01c2074c9d18dfe81c32b843188af2805704e4018802b1622074c6fd402b8056074c6ff837b292e12fc107402b89fa14744128781104621ec8a78b15116e0384015420f89fa1474412878106c2065c81194d100b20ba410789c083670e14119413980960a5409c81b304db0db41aa84fd0a3a52c4a68882f01da057c3aa8b93167e4bcc83c85ce8367012c09e813916e204e4025829509fa147441287810366074c5b9413980960a54136813906da13f428e94b129a220bc076815f0eaa393c645858525e636ca09cc26d00960db41b0829509fa1474a5894d11046209441780ed00b2057c8a788130f021d54a90950910d602f405c813502720a4c14c907914da396c0d58e328533057c3808299053a38bc6d581fd19010a7622d864718c50a6624e86f4852729fc58892f30b0a2b42136c04b04da0a4a14ac38d0e3a196449c82d90772130c38c92f90dad0a4e14981d31bc90a4e09e8ade84db0e3427e804b04da074c149871d0cb224e416c83b91cee130c0c387190a3e13d4412857f0f02149c178429389fa147441287811046453c025826d03a60a4c14a8b751bde116c5368d9c852b20943c0886b03a6375c6f6845b00b6366a149c8250f0221ac13681d30356375a136c4fd0ae20e34a84886b026a06cc38e865912720b641dc8e7705e2130c56d857f074d06ce09e84ab15c606ac22d8b0d00b62b1a09ec721251d012e02581b3009604f45a741818b8225a209ec18100960a0c164826d01830db41b286db09fa065c28e94b129a220943c09153080a06940d3808f22da1bc4060813d014615ac24380050f4e211c20183fd0be109b60258a9503a6334a0c0ccfd009700c40258b2b0062012c136818107b109b602580311839099627e851d104a208c0cb94d1204610143e7805908410956516820f8dba1012025c20f172a083c5898e5103a6012c6fe84fd0a3a20bc3aa8823229e52c48a180ed02be399c650858525e63702025c4fd0a3a20943c0952106c2208c02582631cd64b442458dc0809713f428e88250f02542409a8823229e012c12a914302be397410b8a6d1b8109560e984fd0a3a208c409914f032e37846f8847114da367c10b815f09525344a6d833908864d5a025cfc50d2a39d430b861509ea012c91486d2841f13f428e882522a6208c8a7819705921b6c1b195230de209b452282551712074c35c863716e60db4a58820f22860ca413280590b6909b627e83d884ab2e4c3448b888123026c048848928ad09262b58406847300c428b872f046f4a3c0ec4233843653ba108c4fd0a3a20940cb86db06ca1a24202853484172ecc58f8bbb17720d942bc868883fb0aec096856f0edd07d65468a3515262a5c44a822083d320bc3aa8374837b113c109801a8327454c3078635032506ce0188bb6835b2fbc5d683db17e9064e9999523163d05ae1b994d482b7059c120415185763fc40498142800f13d41c686e5000e1c5415140e194c250cc58a4093833e095203cc33d054100ce57183af15c900c60e1838b006200cc3fa805100f20404081814305e212c404988150da61b5c349870b0f520a82049c0330062056c03cc0510fea0e2c0c4817103160bc4258919d07760a9414f86150472064c36940518c9a158a019c1c10062038462186e5038a145c784810100a2050c0198079013e024c119846b037a49fc1e68595053219dc3b4915905da30cc3f088cd028b446487791172236441c83483d3056501e60808c4307161c1491585950e9e011433182f080a3145c0e28031124203846218101028601440ba8923037a0b8c049804127fa23ec17c80790c6a46bc2be8f0d08ca1ce497281ac80a300c40708c430202050c28b81c5124201448da8093195a153c26d83cd08fe46bc35984b11e5101460e2803101c2310c08081430a2e24840a28cad26760bc40d9862900a105160e280310a2e0aec0a240e1838200c40fa815101c2056c0c4816b02e2062c0fe81e91866185c30a82d70e8a0bc415f877083d306240c58cad243e07a41058f2b0df20b5a105c17102d6))) (q (ReplayFast.packedGroup 6 0x27c59f8007059202240e6809f019e05040ab8065023a2d4c24181b303ba045c0d741dd8dbe39720d9cb53104a1e040d78ca0823b2d3c5a9836d09fa0b240aa84830366125c31a81dd22da045c08e887083bb1b7c67a41b396a6208c412914f0f02450c0d98c3a82af0504067809f0592001c04481cd090604ac5a981dd02ae1f5c3ec914f0f02077c2e78a6d1719077e0d78dc11cce188c72e41dd82820b240038089039a04ac5a980cf013e074c27e848319fa52240f49143022e06cc36f8b4c83670db427e808f2565055e59f8c9f0b0a318a0a0c4fd0a3a001c04481d3039a05040328cd3104a454c6fe95230c6a20845b9860f1bad0506067808903a6055a093c1b7036a016409381410ee61cec4c681671361033e04f82c9000e02240e6848302fe01740678b53186e328408b8b3f035f0db427e83e5023b023c20f411782aa1e2443c8b9b1e9901769b4815505760e147f8817b12ea1aac24b81910d46199c08e808d022e0d3402e8029054a177c05a40cf8592001c04481cd03a605fc23a84fd02aa120c6698dfd06c6033c4388877229e1d4c6cd8b7306e605be0da808fa29e1b6c0cb81b703c2023a067d523104218d49838dd6813f001c04481d309fa055404c809f02d2055c0c8815f019d05a615d821b25da3fc4a08802901fa0964219415789fa1474096c823229e366c5368dec813f022404c800709fa05540d9819102be027c067d4892285027e04481d3000e05fc04f85170e7211d427e81550a3e334c6fe8363019e4c1c0c340cf8c6a199c329916d10e2453c0da923d06e63684287866c813f13f4411914f228606d41b98d9a8113001c03080070112027c0678156813f001c0aa8a7f0112027c411914f019e2c345368796819f13ac0aa949a813f033c01793528113022453f812b000e00c428b812d0e5e1ce404f81578dbe2c32096c0310a2e08da04fc12d0b0e181a044c0310a2e1524411914f14fe04ac27e80310a2e022420d809f0706076204fc5170e5e4a3c6ff40899046453c53f84fd000e05540ab8ad106e629b40da8b0d02be11d42878191096e12d404f80890d4a47620abc12b047104b60aa8305025a055c7a082ed2a1607fc15f84f50611055e1c686670ca613d402e82a12806178c10e919e825b192432984b082573c84003402b80361482003c007039a00aa06dcbe718461d9c609402b806200ac53040cf85764bb40498ff102ae00a2057c16b1b4102b61b694d48057001c0e68007005602bc0568169161a06841b694d102ce173a057c14d03320aec1c28347288502b628b8031000e00ac05681cd01b64da40a68ec509de02bc06740db89fa006c28f882522a60f2457940cfa3ca06bc19e8345019e036c47a8ff3032102be9b4814d1d8a13bc0d780cf01b623d409540ad829a13c479687eb039a19642cb8231269e12c419e82bf0afe02bc056816f236610aa056c515057900ae00381cd03ba07f40158007029a29fc09681f4805707741b681df005613f400380ad0a3a53444129153039a057c53f8b0d02ce22ec6638cc1045e3312056c1dd03be00ac00381cd015a2c341b694d102ce2a2a0eec007039a07f40ee412d85763aec09641fd83be00ac00381a1039a2c3405684fd03fa1472056c1cd015907f6411914f14da173a056c45b0159077e0158007200a05a40ef81cd03eb0d5427e851d105e1d543cb90791621077e00381cd1529077627e8007039e00ca0b4c007039a050e0e78ae0825702240c8411f89fa14740ee812a80f32404700402b8056001c0d081cd14fe01e408f841b02570d5427e812a823f0db41aa84fd296253441eb80ed01c3057c0a14079839e07346ff841b158e525c6fd402b800e073453f8cff08361802003c0310056001c5db404b81323dc2022c01b0a3d00961bd84be800f00ac5a784fd009614744118825229e1e040038659041e0094a589143228a03b40af813504620bc4258833d054a0a7c2d287a9032100960258007041e13f428e882300560094661914f14da1b3c66840258096001c14a84fd0a3a208c0158cd303a6111c395863101ce1314261906d100a0cfc673400789fa147441287810056012c02294b1228a03b409a802500f20aec7f8944326a64564328800680f320bc3aa8823229e00ac03c8cc30b0a29b4679407980560a0c1c8849d03ea20bc3aa88250f02451409a8823229e450c0af864706e900961ab84fd0a3a20bc3aa893b104a1e048a294f5006a52c40518823229e450c093813502be01641b682c900f2009424e811f0c0100960b487790e7e077c4a58025128d01e61ab882f0eaa161414d8d00808b13f428e8823102600ac025804500f2038415d83851e1e33bc66c8cf703a607f453f40e181c2543c66c40e183a60dfc53f8b0d01c205ac6644079809600ac27e851d1046011403c82332a36012c015804509fa147441181d306fe29fc0708a9a84670aec1c282331e1e30f203cccd51a02074c1bf80e114fd0116015804b027a334a015c03100562cac015804b008a00c4107829504b62ff403c8c150a3a208c43d8c11183e1d9c5f1425b90d61e0460f81ab904a1b8203ccfc50cb2150445a85f300ba25c436985990b76167c3ba8079212104e63178bf2808b04e41c880310056012c371851703561cdc2a182bb070a0544a21809326a64564328825b008a) (q (ReplayFast.packedGroup 6 0x23240f7928701620e5c36587e90ab504561c787f51cea1a5405886cb250d04460e18b0d0dbe20943c08007148a4ac455f40a9815203460e18b048153070c05481c515c1033e0e28007156d02a604b819503860d5c067817d256204fc3bf87830f0221ec3e187d9104a010c36f8b0d02ea034436e84fb06de54149d0851f0fde19d42c6928708de1f442eb8439159a0e1c18b82b50f9e02a4144861310a2214c3d7880b04c21a2c31282de81a30e44a7440cf812e070c0688173019e014c958877f10f6541433a80f3a8d229fa067c007019e1e0441282450a390346068805325621e040d540d1800e033c3c087d901a203be0218ad681a3001c56240cfa5622b1205eca35055628da04bc1c3148902263b391490085017618f832516d1014e0038abe806309d45ad401d8ece37b2003c2c9000e014c00e817d0061014e0e982c9000e0074019c17d14c100c61408026803b033c01882c9003a05340198007004e0ddc32a84f729a214740b3882522a60aac0e68ae5158e25b4a914031839e0076029801d00ba0b24003802706ee00c432a902329a203dc0af8167042e0aac6cb405380a6007602e80330592001c01386550112025c17984f70a3a20948a982ab003a2ddc5bc80d10db60d8c047c0570bd6101a00ec4f70a3a0aac41291530f02208c1bb94d102c6408c07980ef049649dc00e808f017a044470286db266618dc132411186ee53440b1902301de1b7408b9478812f0b240038655004e00cc02e808906ee53440b382ab1b422d840948d9e811300cc003808906fa0aec164865509ee147441188251e1e074c525874d1635022602e80330592001c01383770caa53440b381d315aa28ec0948ad680bb0b24003802706ee00c404483a10112017401982c9000e009c32a84f70a3a0bd44128cd70e9a2d1a02ec0330592001c32a86df06fa0aec41188251e1e340c3a68b5480a74f14018403380620b240038655004e00cc0a681cf039a0f2c095403380a600cc01882c9000e195402e802680cb18ac5bc405d86ee13dc81194d10a3a03dc0b388250f020aac5b99509026a0f2c6cb40538592001c0138377204603dc5a582c9000e195427b851d104a1e04013837729a2059c019803119860f2c09a914519a500ce1648031000e195424e84470996130c318872b0a46196437186d10dae0cac97c8525012e18142a985dd00a61ada018c0330592001c0be8031004e0aac5f981d30592001c0be803114c100ce02e803180ca00c41648007004e0ddc019865509ee1474a68882502ce454c08881cd022a0aac5728ac7130a548a08aca8b151a2a64259939082230b24003865509ee14744128781004e0ddca6881631046408c07980ef01ee019401880330906045408e408fa4ee023ca849521137a044208ec37705922d2c93b808f034a069c4a48110822b0aac0f9406583a60b24003865509ee14744129153004e0ddc81180f70066073c018848300ca4e4431a81152a462c0208aca99146a225429a406586ee53440b38ad5023a228429a4031859200cc01881cd022a0194003802706ee120c32a84f7093a408c28e94d101de208c4128167229e1e0409c82ab16c215dca9080bd024d04e60198065011104ae1bb94d102ce2b1c1558a8a822b074c018c2c900660194003802700621952019c2c9000e195427b817d006604e4095814102ae04540e68a4e82af0b24003817d0caa13dc01981390256073c0a0cb27165a2c7c1ed8b2e827300cc164800702fa009c09581390282073459282ab163d050609c812b0592001c0be94ca82730b24003865502fa04ac0198027039e2cb436f882310f63e2c2958b3082570b24003803302720734095802706ee408c07b814105562dba0a0c2c9000e00cc09c81cd004e0ddc81180f7169504e61648007004e04ac1bb902301ee2a441558adc8257074c1648007004e00cc0e78377204603dc520411d86ee53440b38a3a822b06b45fb40338592001c0be8115004e0a040e98032822f19fc13241158592033c0038033004e0ddc0e982ab0d21033e1648007004e0ddc81180f719d1022616480070caa009c1bb94d102ce408c07b8cbe8067068416480070caa13dc0be80890066033c1b08a6314be1a2453240cf8592001c0be820a8067022416480070caa13dc0138377019e0aec08a86df29a220940af87812a120aac09a89890065045636f882515262a5ca378a98819f0ddc36f94d1104a059c8a98ad5159e501c56940898592001c0be8a6103420b24003817d0a2e076406780890592001c01383770caa127436f94d1104a057c3c081150a5a14aca8485a9026a4beca2140cf8592001c01383770caa2a5c25f8a9b0a563bea044c2c9000e19540be80270062298202ec2c9000e05f45db403186ee535481180f71599001e0038061011200c406781cd1656001c067811700ba047409581cd011200c460e80c317fa064c412821e822f02240188c1b023a04ac0678117011200c40e68be30b0a1f643c09153090a1e6a08ec12b022e001c06781cd011205540188bbb1762047402e8bb50dbe20943c0819329ea4fbc5d7411d89f20d5ca598bab023a4ab441c84750fba18d498387d507a22eba08ecbb529662eac27b8580822f02240188138819f02240188a608113001c0308088813f21c443b914f0ea605ba044c089039a) (ReplayFast.packedGroup 6 0xd4c04d85890b860fc460e809718360c942b38c1f047e46f43c7807307ae0da45f192f3174904e629088250f0204bc0088b2b17f64514a7a8135016e2512097c011075a14844178755104a0f3c3c08011000e2f4c5db8b2b008606548a294f517c62e9402980990436307ca5682a3040211f2095c37701ee1154360404d809a3794026800700222fcc27e851d104a1e0409592b11ad104ae0268b72822b1c3490a40b386ae0db427e8197000e0834a68851d02be208c4128781034a069c09a82cb05a2098c0c887cf0132317c7a840b1863e056a031c2ab0445013603180b3009a02c408a8ce319da4ac43c0882511ba33a208ac06301660134058836d022a38b415587f1191634fc192831f0256393c6d982011ca5045602680b109fa4ac43bf8781229e1f6441282ab2286010c28f815f022a1a8469d92f31b61045646e86a11a5e4bcc6d540b1800e049c6bd88dd1b01013605884fd009a11b428f40b380c602cc08a412b825e27ec1ab836d09fa0a0c09587d70fb2453c3c09143036e06941f581a6825f0db427e82ab1a7e04ac3eb87dd229e21ec3ea89088257010c6458db31e260d1421941298252327c9798dbe82530b6465082011b81049e1ab8007104620948a78781228606940af81350c8e3152059c35706da13f4003820d29a214740af8823104a1e040d281350322026462f812318aa02cc192831f25620b446468c5d19220c6c96892c4822b040403141098d6a2d6a026c823105e453c3aa91430086057c026410180d602c2031c0630022001c5e98075015619ca074c8dd17f9018e00880e70022018c03a80e9181a4e6c08b8c1b05b23072074cc0d25621dfc3c0887b0fb2010c1d58ba5183e126c5f140e785022f0a05ec0bd199e4ac465840bd90d654246ea813f1ac102a60548cb881670db427e841100d60834a58851d29a20c9418f882500b21e04951914529ea4ac409d8137014602cc4a0827e81670aac6d98e511c9e0b1469f40ab904a1e049588c0c80eb0044595406b86da13f41a994d107ae057c18f804c80c7001c5e9404d80622cfc97985ce8083518c1c284130051004e9fd804c8023071408481c10386145c008801308d2006c30380e9223100660fc8dd28027070c0088517002611a403a84e90032010408081030686072424981292921010648e80bd0311006603a81c30026004428b84690036039c00c810102060d0c0e484970cee198432784f5002630cc07588cd000e01d424b80630289006603a81c30026004428b84690036216448e8f09031205cc0c586e9092e198432784f5186632b40598aea8023071403a81c3002607040038011129e02ac48e40118212001c00c8013038601d428b806b066e0e3c28986e50082062408081030686125c0938ed1022a004493f412789c610a2035c5131866248427180cf092e051c0c581be8033070c77d801300d60cdc1c7851300ea00640c4810102060d0c24b86610c9e13d43ce81e51f52049c8df83f5025311e430f4127802601d400c8189020604041a184970cc2193c27a800700d603ac03181c30a2e11ac24091be803301ac00986e50a26066c03a84e7003205cc656921f02e200fc26a887d0b5211dc27a81bb0545045678691be8213070c77d404189ce066c0b8812f007e47741a884d504b20d0c2a78497111648449f1842d0082506a05ec171031a5242059c2af119a0f72035c1c300d63bec0098c33031201d4081810106861262035c013186601d40e1818b09323bea01fc4e709be102c20e4013838a042403a801303862c340e080b3000e00fc2888175254219d408a80bd11ce01a41b7950510fe21ec8a986f100d6114c5478ab9147e0654951938104cd02f608480750026070c58681c1016614440ba92a10cea04548bd857b15b502ce03a84e90026070c58684750a2205d425a92a10b4e19d40e08109022a13ec0038127016640e4817812b06ce0e2c99a80690e0e125420680bd107e21fa059c51102ea4a840cd8475096a13a437187bb00de02cc1a181c8824f11d4a51801b23362b42084c1c5027102ae094812708ea14440ba84b500de04248e1840b01563b449f1413980ea070c0098b0d02523bea095c17520720d9c2b0412988ea14440ba84b50716486c03781010839049e23a851102ea12d495085a703361b8c2f0840903ca060a08ac1c3162903ce572808915a9014e1ad86dd06de4a742c140138382071400981c3003613dc522851f00a62094568878102e612aca7a811522f619d40798efa822b0cfc57c4111949628e451e8207148d03465708207162102569798c368027070c0e28efb0a2e01d40e180d115a205cc126801109b64bcc53f401189ce004c0088153083a064426a8041012a0ab2068c1c3038a014e0298b1501122b82067c153092d02c60038b5c815321ac6bd40978cae026c0b2845d0b8617e446f40758382034405481c3000e04440e2891d012e01d40678117022a02c45714115838a2474003811515c501d604b81c3022202a448e800700ea05f405892b10f021f6408b811d823a2aba08bd2b10f02209408b411d86d60aaca928a9680eb025c08881c301522474003811500e9045e21d82a880eb0d5c0ba805325621e0c3c087c30fb2010c03a8393066a0b745698117150101d6192807515a5045e3549468816305d41c783b10d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x64c04786de832703540c98b151f1e0aac0cf83c9155a2b449688870833f00fc5794193801e053c08fc657092d01d60298b0d0022305403a803f001e047c58a803d1609047e0d0811e80eb00440038a6714a60dbc0448a55286e00845278075149900f636e836d032e1b7c23888230fa21594a589437004253441fe83ff080201642c6803c823f0aac71a811f1a5d05b65ff84531811058e2eb86130f66215a01fc03f0273014c570403f807e014c54a403f807e03f6073805301fa0db427e8007104620bc8a78755228606dc0af80ed023a549455f411d800e2b045408043000e2b0456992f30239023e047882281fb13f428e408f905e0aac3aa887b06da023ca1985c925a22aba047cb192a4a2b1201fc00f0332023c37281390a1e1a5407e84750b5a00fa07ec08f02721a5402980fd1626014c0078007157e2c14321883b1df629fc49687968273039c003800f00a603f40478b13157e2c3435c810f160a053c27780111df629fc09c869718da518ca2c413989fa0d543cb89c9063e0902096c36d09fa0d541eb94d129620aac18f815f01da2a0c55892f315a9043e0508328811f014c0478b0d001e001c55f8b151df6229c07e80e700a6003c5898b050c86514441d887125a21e5a047c0fd01ce13f41aa805308222c540478b1281fb03f402982d91df503f6007805301ce068477d811f1629039e02980d58022298205ec455118d014e0e6800e809b35940b58d52808338146f5939b1add00c66b7801986f6408a009c37b06ee3492007c053032a00c400780ed0022001c087812d0026061c360851f0eae0ce41bd8373104620940b191b10f02006405e804d199632f41fe84490ae61efc2508cd0802700c4570804100a600c40038d691bfa4e6c6f2816d0062014c0038d69008237f49cd8de5027204b4008810f001e03b4360851f06e60ddc4128d9b1a3e454c05580fd01fe45ac06a8343002637ea020c0e7027204b40188011021e014c00780ed000e35a46ef8041089e11546e5809b033e064c6f2419f822e4ac46fd877f05b2453c90a8d1e80831b0428f8377104a347c3c092b1008237920c9c3f107f204a41344139806204e4570416d889e084a09cc12d006200440878053001e03b40038cd31ad2377c6ff837b02ee1b04a9095092562115405b81351bca25146e5412d806204e2073c01123e9014e5b980318022145c0ec800f006203b4a5840318062014c0088c05176e072c07440ab82da0932029c031001e00440738011176e0044003805317a6064c05587d90fba1e048a987d5228a53d49588135016e067c6038c0122d61b7c604823f180502ae0088c0509f21474003801101fa014c5e98043032603fc41280ab0f020d0ca7a80b7128a2f8c5d28bfb0ae6026430d8c11023604b20c9c00700222f4c0c987d90fba1e043ea914529ea4ac409a80b7180a067e27c819f0a3d064e003801117a600440218be304022e92029c011000e2f4c1d58053183e0dbc8558192833f1154606894517f5064ea928c1a80a700441d5800717a642ac02183ab180a307c5f18ba500a60f842c940758cea1532018c01123ea00c403a418596d651445b2403189fa003c076836d036e1e4c442914f0fae001c5ae80432a4a00c459f81850313173c1008b92830b00c42e78b9728ce1834472418381361a12007c0110a2e003c0ec41778efe1e040ab951480a7065428f8825105e1e043aa914500a653d20bacddb020e348a0b7c16f1a36373490a878b0ddd05be27e812b08aa117c69041659bc2348c0958dce82c706146ee83c31bc5056e1bc83d482af453c43d890c811f1b740474147a9720a3ca7f4141a42a2434699413b88ae35ca099cbc911ba2f2a096c4550d01033e5e58c03008612345ee4029a28a53d409a80b700120494043808d031a00a4126847902660cf41a2919c80d7375c0838dde801f003c0a084fd00d602e628e8823229e134c68f400f828e050427e806b0a3a20943c0800f19a601364358dd6801f003c0a3814109fa147441291530f0201ac02680071ad22174a7e80b7026a01046fe86ef1bf613fc009812c808313f428e88230f8a453c42c823f1bf637b43e48d9b09920514637401381961a5c1008041011a004c067400f828e0504141806b009a120c27e851d104a1e04411914f000e35a44da8cd31bfe2174a7e813b026e0deca1b8539247a226405c80590e86003c222949d0946189c3de415382ee06420a3c06b16e505161c68296828300440358bf2827300445f9412f9c46384421e8d2c8253026c22e83f10dca11d428780730782049e0cf803e82030b146d58db107860e52059c8dd170902a627e8e5d0cba1c4204bc70f0c39025622a8d8080e7026c22e921d07e20f041a1406b80d601cc093836d09fa040428e94d1104a057c3c091450252025a039c06b009a01cc1b684fd0a3a5344412882f02be1e043aa8101012e010c05980951985025e00380a880e700440038bd300ea2edc5fe825b10d61e043ec882500861b7c5f18573182101ae039836d09fa1474a688825012e057c3c0806b228a04a609a81910166026461b407380e6049e00880e680e701cc1b684fd0a3a53444118825105e057c43d8755012e01ac021952510c204a40598cff1986126c61b4097800e049c5ae4073809a04e4227812f0022001c5e98b2b17f6) (ReplayFast.packedGroup 6 0x3b4070820c80f3074c03c417f89f6146a029c4fb00a501e6063807900ba01d40e184fb1bf6306c1ab817f033e147a0bfc82305363c0c6df4079818e13ec03a81c300ba525c28e8823104a20bc8a9875501e201e40ad837b1e0608446e0415b97e643b460e40f180ba13ec03a81c30a3a20bc3aa88250f02208c43d914f292e0a0c0ad837b1e0648f4a198899133a366c0788db7044235640bf8db282b72fcc2a193a102af05845e940c783a6056c734815b018e017403a81c31bfe08ec0c48157042239aa0c4c23b064a02f410684fd1839056e063805d033a070c6fd8c1b0312088c0ad8e44831306240cfc4551c89067627d805d0a3a208c0cf81c30446238c0ce419f89f614744178755104a454c9d08139a2d637f2063c0c71cd201d428b873703b6031c09c8521104a20bc3c08755038637fc071c05d00ea038ca7a9145016e04d465186331b21031e03a85170e6e076c06381c3026e306c6fd81471a9504de22b8e32818f13ec02e81c30a3a208c412887b0f02067400994d1204650cc07e80f1018e35a2078c87b0f72519c8a784fb0dba06541ae811710ba53f40f080a3006a04dc29f80f10e85067627d851d105e1d54411887b17e6038c21b81938caa2f4a05fc5cd097e0d5c27d86dd032a0c949d08ff502320904a5a87d7017602fc09b805925c607843bd415797b2055c27b80fc831313ec0a3851f0e1e3542063c0c7044505ee77f8c2081eb3bfc61140f1888a03d407887d10e92128c313847280f3070c02e916b00f238143be8c2280f301d40e193a100f23c0c5fb41799bba0cbc6f54157984614cc5ec40e38476549203cd3a100f102f6a9288310ddd02ce1bc86dd0fd901f622b8519075201f202ec1d3039a2dcc0bc81c3165601745ca823d01c602cc5bf80bd033e2d6a084c6db06da13f40cb83532972147c1438825105e0cec8a987551e9a0b3449d40bd970a2374417875500860422059c353017a2d6c5c2921502561e345be915308ba02ca05ec23d172613f41a980bd1712049c5c680b10213062459f40bd80ea2e140508643017a2e3441d8b7d1cea1a542e78f1702f60322071c1c3165605e402e8b95172e042427e835300ea038c28f846d170a113c0ab887101671d7ca288b8880bb070c595817900ea02cc02e8b5b0326067c5bf419386da076c38e8b851726247c90a40b3972e04241a9825305162dfc05980e390460a6c78185ce80bb0db427e835304a60c9c089828b00ba11b4071417982f206745bf81a502f20db40c98b9516ba01d40d58b9321da06b45cb41ab80ea2d740d581ad8dca0e347698071167d06ae03a8b5d069e173c0ce8b7f02f20db40c98b9506b22e5c14d80b2833b05e41b68193172a2d7403a80d7033a03f441986350b562cfa0cec0d706b2094c1cf9171069609e45cb85e5005e0c041f48eed0b9d064e5ae807503262dfc0ce81a58446067e0838b84833b01d40008161172e173c7c78b8d0982173c7c78b8d12fe208c059419381ae17fc4d0917101ca08945c2417983862caa000c6e5071a034c769820507ce17942fd83ef0002456a037c06f07e1049e372850f08ea19f40bc8127083902f627c80bc82ef0e14a3a4139870238d2009c36d0025034e06986f681cb0b24072413189fa127a087c19d0bb104061118d04801f097c00740fd85921952073c131058d009e1648026818f0dac2b240c586e20a12001c0c70006031203ac075001e2a52008d2ab0739003e00780750022040427e801b0a3e20943c0886b15e5003e00780750202043c073800716222c4c55f8271105a2c32007c0750022040408780e7001e2c4407e8b1506f612fc27e8afd161a05dc293921c81fb0d843b084cd01fa46fa096c09b00e60fc413483f8823b1174115410f8022040407384fd00ea043c06181bd0a3e2094579878122a6139c32085ec821f039c007952b00ea2c4a080c00f039e01d452240fd826a018a008c01100ea2982073c00f03a62a5407380751609039e03a800f039e00440038a61157e0d6c522813f00c503565609433158902be8c98083165d02b68c98461165101d60e9800e80c713f43bb851c80a74e8c959400f801e04e201fc0af1be5003e0298a9501fa014c0568007001e00fc55f80630fba1f5446e8afc80c70aac0218aad14fe25ac3cb404f86da13f444e404789ee227201fc03f001e001c0e680e7009e2afa01fc063015a01d4023885900a613f401f8b130fee29fc22783b72a0502b601f805315e5018e00784d9002201d402384f700c6216401f805314ca0b943fb4063807e00440298a5a809f0db427e83552962534428e83d701da057c41783250eaa0472023c00f09b2039c0078047015a018c0e6836d09fa0d54a5883d7064a013a056c0e7001e06840e680ad0b9e0db4a5894d101da4bfc53f404781ce01d400780d509b2003c02380070202043c0e68b04821f1ae408781cd0259040627e81011b0614ec6be41018d72043c6c74047807e003c00380470e3a04040c9819f039a0aac554419f89e21bec31a836d09fa0d5423886df07ae2094406848f05a242ea0c9c1cd002904061b694d10556059c080822281ab039c03a800f09b21ae401f80d51c5a0db408794b129a203b4155815f02ce320c69892f31b59035601f800f039a0054a61408f94be02845324075800e014c586807501aa)) (q (ReplayFast.packedGroup 6 0x70c60f8c0d040e04646088135039101ae7198e6704264e6c727400d83a600346fd80bf001a3914072884100d502fe0068d8d001a02fc6fd800d1c8a0174035800d00ea03dc0b781072972399c719844f122902fe0068d4a817b0d744128c25105d01ae05f800d83a60032009c377204603dc6c0400d801a004c111806b017a03f41bb84fd003e026c03a80c71af6035c22e80e18a7a0492063c1071b0102f61bb805d0dbe0844811882501ee1e046c080bd0356378205ec377204603dc6c086df104a1e040b581a480d7074c035407997962f5c0ac8bcc80d7004c0e18bf30386064c0e186df104a1e0405e8bd280c7018c19094d08027074c00980e1003e003402e81170136017c6f2806b00f2031c22e8129042637c2063c4fd018e061c22f406b80ea0b0402e809b00be01aa070c1d3003e004c02e809b00be347a063c1751bc101e61bb882d0572408a02fc36d00bd004e0e9801f03862f0c5f9805d022e303402e836b2a4a1f643c094fd026a1f743ea83251fea02dc4a2867280230dac023400d83a600340088223002603f46c8843d1b01004e00981b1097e1b7c412882f0f021d5407180788023003400980e11bfe003400980c701c2017428b873700ea004c00881db030e24c431f8d1e81c3017400f809b00bd031e006801300ba04dc03c400d818e070c111819f001a038411d837917f1067e0e18bd281c3070c25f8c1e818f031c07081c317e50386070805d0b7e06260e18c1c826f0d7402340e181c2031e0c480c706f204da0c4c1c30475038628b873700ea076c07083ed030e147c411887b018e1c2431f813783862ef2070d5250fba1f540e18672818f070c5fc4011818e10f44d580111bc1031e4a880111a4501e600984bf2046349407b8de280bf0c94403404b97ae43b45ec401f803e387c00f805f00f206240e980c70096372c141805d001e0304710404b818e372c02e811706ba01d41c6825306da0c9409b80e1100e03b4025418980f2007c02f80c709fa01d4129805d02260004145803b0a3e20bc3aa81d30f5621a46e5413789fa0db4335405f803e387c02f805d003e067c0e9813704460ddc1088e20826f062409b8dce83130b240c4419f83a6017c00f8079035e372c111819f01fa35d20cfc05d0c461b7c4128781033e35d20d7c01f1a5a372c02f837700ba045c1ae807509fa007c03c877d064a011c3ee8241296a1f540af80f70a3e383c2878e0d0aa200ea0b7c35706ee13f490a80f70f1a4a8ca5a413782de3722070c23d008e38542b98e1a812f383469581071c0d017e063801f83a6017407081c3003e1e1c02f8dfb012e01d40e1878700ba36342998e66812f399c04b8e4480bf007c07081af02f6017403a805f038601e43c3838d04a6145c000828b026e118c28e86c1104a03b43c0944d053e185c0e580b729ea21746b541cb84a61c4c13c41af80ba038403a805f038601e400f87870506003c08981af1bf6030473341af9bf6399c387851c82f70dcc1b68d9c81c3074c03c807500be070c00f8c0708aa1e1c02e851f104a03845ea800102f5038602f801f00ea070c3c38c0708aa147c417875517ea010c5f282c31749007e0e980e100f2017c1c6801f035e072c0f2805d09fa1474417875500ea003c0dd81dd1da601c20f2c1cb00be03840d7805d00ea003c16181dd89fa1474412828303ba077e77f8dfc83bb030465041cb81c206bc02e84fd0a3a20bc3aa882522a645ac3be8dfc835f01e402f80e100ba13f428e882f0eaa01d40898001035e06ee6b485851ab106be03a82530002044c02e84fd0a3a20bc3aa88250f821e041c6835d022e2174a7e80b7026a0d2c8b8827910aa07ac073877d035b366c6f2946109d213cca3640e183a601d40e1805d035a03840d741b397ee18645f341af97a6301460e84f90a6506b603c81c300ba03840d681af119618f45f6883b17b906be1ae8bf718122f9c19288e8835b145c39c819d8386485c0b2cc1d105a3042070c07900ea017c0e1811301c1017e0e9816500be352c0958e4482cb017c05fc1c31835017e02e805f0592003407286df104a1e040ce80bf06ee08440b281ab80ba0b241bb821100ea53d48a280b7026a18cc650419d8dbe20943c08079033a05ac09581a59bbe067e02e837729a2057c03a94f5228a02dc09a834b0c66318c1c482bb288609ac9c6419d8dbe20943c080bf83862fcc05ec07503860174a7a9145016e04d43198ba480bf01740e1805f017a06246b480bf00b9062627e851d105e1d541ab893b06da0c941088d8e817b2fcc60e8235017a2f4a02fc05d00be06740c484fd0a3a20bc3aa8357127616141928d58833b017c0e180e180ba0674417875501c22fca0cec621180903862c28be280bf017c07081899a3e04ac6ef40e180ba13f428e882f0eaa0d5c49d8325044604ac6c0405f83862fcc5e9832500ba0d5c03c807500be45bc199878f046a0f5a02fc05f0a4220bc3aa82352a4902fe27e851d104a454c8b5816480f3074c03c8e2300f2387c28b873700f2038403a81c300ba372c5fd8357044e43b41b78da51c42058405f40e183a601e471180791c3e01e48c585170e6e017403a80e1097e03f405fc4bf13aa372c6ba8011017e38840ed8e0881c301e4063c1c317f501e60e98079018e070c02e8dff183e52c427e836d29a2) (q (ReplayFast.packedGroup 6 0x25404d818300de049204ac031010a033c018809d0002145c0548735025e166c04a40a980ba04bc05484550dbe1c3c72340cf80ea035c02e84fd0a3e208c412914f0f02450c8a2815f026a06440919092810b00c400080cf0052113c01d86a10136021205ac0b51af211546b840b588a604ea014c07504a613f402e94b90a3e03b44118825229e1e048a194f5228a057c05b81350322048c07180b50051038e26a84c70925033e018809d0002145c39a859b019e031e11180c71af5033e04e80bf06da01741ab80cf01b3026c03140cf89fa14741b68823017a453c43d83df028238aa05fc4fd00ba147c4118825229e1e048a1914502be04d40c888170132041c63e8c890256313204ec00100ea482c2ff804b09fa147c01d809b089e000435080858b8a091c98783f68097000432b804b00b901fe22a8dca80f3026c22e8071861e1e4421885c30c962292035c8250f02451409a811e8063070c5f980750062070c129805d00d60a2c0c4807100f230049cd8bcb05aa2e8203cc07504a60a2c0c484f90a3a01d43ad805c80e301d4129828b031201740e180010b1210fc77f87d9104a147c27b84f90e960e7c067406b80ba01d401881c300d630143ad80e880d701ac0e18c0500ea01740e180e9181a20943c092b1174a0b545e9406b838630740e18c050002195c02e81c301d2012e4128781228a010609a8496806300c40e18bf30002017403a8041082a012c27b84f90f1e03f4604812717964e6c600404b80ea0004020841500ba2f0c025843f00d6017403a8c1d0a662f4a035cc1d27361624606404b8a3e012c60e80dd17a5012e1b5851f017a3072020c05d000201d45e1836b180a03a44128781174a53d48a280b7026a18cc5e980bd2562307442c8c0c8063070c5f981c304762f0c2e39437183d00b6412882f017a1e043aa92b1008636d200fc82f017a1d540218c66801b0b2c059400183a600b40008075001a007c02e80310096104422e839f0081012e000913f000237ec02e804b09fa147c41287811046453c00f805fa28614dc8a24031805a000402e804b00ea003400f809b0062104406b845d024a03b402080d902f6408a020c06b1b1900c6000804b00ea00341298031227e0e140bf8e68805b074c0168075001a094c14580318002012c0bd84fd227e147c6fd804b1046453c02e84fd036a057c4128781003e026c7c09144805b01d40068253051600040258113070a078c89f80ed02fe52e4701400183a6012c27e805d00ea00340008031008200b41cf8187009b147c0ef8824805b00040168041009613f402e801f1bfa0d94344804d08ba084c6f2404d89fa061c28f8825105e454c3aa916b037500b6020800d00ea0004025805d003e145c06c8739009a117404e860b005a44ea026cd6909fa061c28f882522a604e2020c04b00ba01d4006801f01360db440383230082013402e801f013601c40254041809601d4006836d09fa14f40a44031800200c40208dff009600c400080411b360dcc03a801f013619ec44d856101da113c34f8186808301740258075001a007c04d836d00be201c1918041009b0b5463140419ab643b46ae4031800201740258075001a094c00f809b070a0b0c06c8031008204740c384fd0a3e05fc4128d6f22f23812020c053008100c602f8c5921da315a000c04b00ea0034129828b00620e34000811300f2061c03f8d53009a0dcc01b850f045a1b2c0dc86c080ff017402584fd001a01d40188253051601e40c3851f104a1f043c0811300020d7408b885d29fa02dc09a834b04f245c442781eb01ce06b203cc075001a00c4089801f0002012c02e809b00e30db402f880706463562018c075001a094c1458031009613f403881870a3e208c43d8d9b084a37fa038c075001a01c4018807905aa012c00f809b00ba0db4403807f064631a203fc0f1001901e602e8079009500c6038804b00ea00340b081e301da52c401840799b2235a42e68d5880e30174025801f0136045c02f8de500ba007c04d8075001a012c02f82530516145c2748737235a1bec2fa86350abe01c41ae84fd030e147c41287810f82069c05b827903d651846cd407184a6026c1c281e323ae046c1f8404b83a6070c60d81c317e601fc03a800d038601741ab8071017e012c03c839f01b202142c287d91dfe05b40d9408597be2f9c5ee808517b5012e05f805d00fe01d400681c30096039406cc253074600bc42588a8817f017403f8075001a070c129828b017e044c000813301b22f1a05fc05d00fe01d400681c3017e0c1c3a58be30646083205fc1c302ad01c603f8075001a070c129801f0136017405f80f50dca0e34071812901a6055476983e700e246e40c8412997ae2f1c2c48585241a04ca071c0f500ba01d40e1857301c62f3c5eb86df104a041e3c09153177e451207ac05d00ea070c02580e301cb03942c28be921da2f9a072c7d70fb221ec77f80f5084a2f9a071c0d301560f9c45483a2817f01fc03a800d038602fc0008bd2817f145c39b881f17a501fe0e18bf30386017428b8325022e02fc0718739033a01fc607892717bd027604d80d701960474096809c80ff02fc07185170e7206740e1801f02ca04a403f40e3817e070c0ad8c1e817f01d400681c304a60a2c05f811300ff30145f1807f01d102fe02e8117064a) (ReplayFast.packedGroup 6 0x94c002805d0062000406b828b003a026c22e812501da00641cf8dfd1bca4e6c6b44019803237fa00ec075001e094c000828b000a00c402e801f09fa0132000c075001e001401884fd00ba061c28f882503be0004013809b006213f402e8005030e147c4128781002601d4007825303420c9c00e890b01a60d3c6cd803f006e3f149b4815f07ce064409a81a3016e135c8b8841710ce0efc03b401d806213f402e8005030e147c4128781104621ec0098075001e3c0c6f28d9b256200744bf82d51ad1009e01884fd00ba00140c3851f104a004c03a800f0002009c1938eff0a3e20943fc8de91bb637846e783a900522062013c03109fa00140c3851f104a1fe40098075001e009c6f18dd11bd605e46ee8029a2fe01f2013c03109fa00140c3851f104621ec8a78075001e0dec2b08811247a3c0c33a91cd02be366c25c801c8027000403a8013004e035c03c402780ea003c002803109fa017401381870eb6147a013c0051bfa00c427e805d000a061c28f88250f02003c0008075064e195c0138061092e25f46b74027800201d4905800f006213f428f882310f6453c0098253000a0dec2b0817f1e0648f433a833d1b36057c92e801d09720efc433401380ea003c002803109fa01740098eff104a147c00fc07f1bbd004e03a800f04a6004c14580051bf9004e002803109fa01740fd851f104a1e048a98419006213f402e800503f6147c4128781000237f4030811f026a53f46b4400f800a00c427e80b880131dac31a865b0ab24ccc1d988710daa167c4604005806213f40008075003e002420880d7082a004c1cf8005089e52241c6825306da13f48a181b702be03b4013944c800b0a0c27e805d00ea003ca5c851f01da208c412882f0052453c3c08755228653d48a28869006a028c2f78765000a261c18f8149134d004e007805d0062007c004841100ea000420a803b06da0d5c02c80d90096004c02f849d00c603f471b939b1b01012e1118d4d00964e6c69a40598062003c02e801f0012104403a8001082a00ec22780d7024e0164038801380be018c1b68e3b0dbe02f406e801280c704ac0b792151aea3bdc3c6405f9c8e04ac7104059889e084c6a6404b88aa34b201dc36d06ae13f40ca94b90a3e208c412914f0f02450ca7a9145006a028c2f78765000a101436d896f242a27ca004c001010a01d40008009071a094c27e805d0a2e52e428f80ed10462094a26914f0f02450ca7a914502be02dc09a881708c6009e0928099010e03247b84009804e017403a80090076012c0318059016a163c07e405980b24e6c0b7809708ae389a02cc2232736025c22a8d348077002422780010076026c35085c526020fdc9878573236d002601384fd00ba003c28b94b90a3e02fc0768823104a453c3c0914329ea45140af80b7026a205c02c9215190e118c0044059904a1e048a28223005204fc6a04027800201d417e871d004e012e27e805d00be01bc28f402789fa017428b8463007652e428f80ed104a1e0487094f5228a02dc0928099011a50f49f680c6803f00c41b6805d09fa01d4007801f0506094c013841101ae0a2c025844f00b2026c0704059801e017414184fd00b200a428e405980ea003c02e82830822094c145804b09fa14741b684fd104620948a78781228606dca7a914500b2028c01a85ef0eca1db400280fb08aa276a025c36d06ae13f40ca94b90a3e208c4128029229e1e048a194f5228a028c01a85ef0eca09540024027806213f402e8001004e026c02f804b0a3d017e4118825229e1e0402f4027803e00c428b802708c600ec39a912080c70f7c70584551c5500a61b680bd0181009e03a825309fa0174000851708c600eca5c851f01da20940f1878129ea451405b813522e209e40928099010e02348ce85912859007e01880630062007c0148073089e01d406b805d0a2e043404a8735013a009ca5880ed000204940f38099010e4d4449f86d4813b04bc22a8e37063a360204ac91500e901ce208836d00ba0d5c27e8195001e52e428f8823104a453c3c0914329ea451405180350bde1d9400284050dba2892014c02900df0214000404b889e465c350402980ba13f428f8823104a453c3c09143228a057c09a881700ba13f428f88250f0253d405b882f0eaa21a48a28823229e52e4076851708c6049404c80290446051c196402986ae065409f82cb192202cc623401f8062000403a851700de012c129802901ae0f8c065828b0e6a01cc246801f089e025404c808d10524ddc13c4095819611d409280ff0839007e03a8253051610441b684fd00ba003ca5c851f104620948a787811dfe450ca7a914502be028c09a8035032217bc04c8765003e261c0024029809600040188029010b113c350803b0132465a025c06f0062000403a8517010a139c08688890d32012c04a8735089e1b54368864b0ab216e42ce812f09720634aa1404b80ba13f428f8825009609dc6a681471cd50216018808500c7026c1b6805d06ae018a042c03b010902562488000810b13f428f804b017d01c604d807080df00c404e851700ea021406b806f01961cd4067844f012a026c0968124812b01d4067844f01960f1404a80990586550c7118e171f1e369204ac075019e113c04a80d7010e0d0c8494095aa8631e2037c075010a035c01880cf089e)))) (q (q (ReplayFast.packedGroup 6 0x524c94288b925f60c34337402b80060034026802b161a13dc28e8823104a21ec3c09153005e1d9c03a803106de50dc306803f276a00b40c2403f8076004405e8c8e8077000c59d80a1168100c6006802b0006013458684f70a3a20943c0802f00ea094c411887b0ece454c000803b06fe00c40c293a31dfe00f60e280da8077000c01f40318f0200bc0018030805f000c0008063095900ae01584fb0a3a208c43d802f06de0084a1b86750c1a00a43b38ad1001a00de0bb8229070a01d4209825302ba1fcc433827d009209ea017c003005613ec28e88250f0200bc01f800d06fe4e1c006807504a613ec28e882306fe4e8c0e2808a805f00ac0178003005613ec28e88250f02208c018c00d038a4b44036402f800613ec28e88250f0200fa015c00300ba00a200dc00300c100662ff9170800700140018199001a01d401481c1039e006c017803706de00645298ef508ce295434382e50ac1006601780291f1e00ac00c8796805700a40178f8f001a066403a81c1039e006c01b802b09ee00c477a8467159600f456740318062454c36e84f715862af41ac86f122da00f41244037956e295c2338f8f158d00be0068075039e006c01481c1033200045628a671dea119c56b8167048600da015c075039e006c0828abe80370704014802b0036011c01d801901121e5a00cc075003203340a784eb001a094c017403b8052023c014808900ea003401d80a1159e4ef453c403b805201d400680f3277a2a0a015c047003601d40e08029007600ac52b4047803600a427b800d00ea070412980011636299c1af80a1161613ac0e7814f00322b9c06680b115ae00be1c280ab02963fcc0a9401b828607045308075001a1d640148015011213dc00d851f10464b445684003800a013c02381cf03820664017851700021ccc01484f700ea14744119017000500be00680750382094c014819900022b1458d8ae700a205344198349005e0bba027c005009e073c3718199001a01d401482530382014400188230dc1000e0068001229e21ec001915d01aa294a028c00d00022b1453383e902d62b5a027c005008f073c01480d100022c6457381c106a6013c53340038b92000a014c075000a0bfa006c005155a0164028805f005205f4034802902fa0d4c02f837900ea001417f800d00de02840388047017a1b7a023c3791482184478d8931008e21fa038ca4315f618443a0406f805205f402f800d000a01d417f820700e50116524939f0221003600284fb00de0034022406f9482191451f406986f201d4002806f05fe2b7451e84bf0c2224c42278069042601c203bc173063101ce17f8b13148a2c44008939f160901c6002807515ca2b8c9cf806e801b06541a983791046209441787810eaa53f4006839280df001403a82ff147a004456f406780020014573406380020014375843480c300045cb405f800a005202ec0011616292c008c011256101660e2802880a30704014c0050051011e22784ae806313f4918402b9f1e00640a78ac7015607b40a980670dbe2304411402994c20fec5564027887a2bf200ac0011629000ea608a568003009c3728517002a0e3400180071da6094c000800b0052011c0158030808f1b9400a8003000e0e347698029004e000417f82fd0062070436f882f0eaa2b445708033948a161458840318006001c3728015071a3b4c014802700020bfc56886df1046453c5368a608057066c2898cdb0056014476684db037e05c40c580810ad100ae39c892101d632b410c40298126054415d93531fe2080a001c0050005005600280148007000c55f4015800600cc00183fb0445000e013800100ea00ac00182c9008e00a400a80590fea2c4c03a82ff014213dc5828ad106d200c202cc0150592000c03a8027000200a4589807505fe028427b8b05155a0dac018c1bd017a147a00ac027000200545224029871e1c747b1832708461a34014402b800a016400ac005038201d400a80470016097458684f70056298400d851f105e1d541a9882522a61bc48b686db04be065c1b68109297224ec166833b014a17543d787b7056100ae00a800310b22c4a00ac04d161a00c40018b0d002a00ac5894015802a2c4c018c0a11609005600180150061011e002805c80772b940508ade8057105403a4003800a000a008c7810ce1000e588800500ea00ec015804d161a01741a980030dbe0044023882506d21e0455684e91fd2066c164884f00be173c07394fd10ba04d405b84f322e1017e1298f29071e066c99e810f0fe6040c43386ff074a4a12015c0050056291408b8b0480570704001c0050076016402e8325005601d420881a104be1d6406f8d77031e042c831904320ea000c48b807a80570174530877d0fba1f54015405d804e2b8202cc02723e90136005807480970d748a581a6807f1a3c56f403b80ea009c000803a804f001403a802700722afc013813d278a01d401dc2ff162620b45884027838a0014013403585fe01d2013c02700632ab457986c314c1009e013872103b601d2014c51304ad009e0e28075004e00a49e2800500162c34111882d1a9500a603a800500162c3427b800515fa1bcc5304027800a2c4a00fc59f063100761d986d4803313aca254013960a257c568400f94da059c0cb8353063e0adc062400583a600060098075001e) (q (ReplayFast.packedGroup 6 0x2b4415d93ea805f1c045898365000e1cc45888059160a00d458688c508a23e3c31a802f27222b4202cc36527365024015887122a621ec1cd93ff15a1015e9cd802b000e1c8c3938b1115c23e4c1b694bb026a0c8c53f812115a1014e07c88d280a3014401582d500310146021803905860062027c00d242a00f2026c1cd0061012e01180108093070c020404788ea1394371850b051a0cc422084df0bb61d742af855d0b464cba017c1d7005d00060008f888047000401140458002395a020c001182d00fe0008cf8807b000471f403b8002392a01cc0011b7100de0008e60806b0dec284880310fe1e343dc81b50cea162a015c02b157d00b627287290a6100a6a9e92bf1e9900962e281d514fd00861c693ce802b00046fa8009800207540118e63000200240ea802503862e3c72b8c170002361c2fe8db9000200540008e3f1b0e04546a3401584023262004c00103aa008c7318001001207545c78d872736392a004c00103aa008c731800103aa070ca478015004a008c60b8b8f1cae361c71887351cca04c47c78589272a36e470e8709001218344448cf9055600d200ac001004a0754011802d1cc600040e1948f002a00841858c9d0db60d5c0ca8505018600e49ca8ff502320e4c78c805504e6515405d82cf0fae163401b85e90bce18e43e781e104a1008601080011939008600081c3291e0d5c2828029272a1c2401b803b0002070ca4780c3182e0d5c0108208807700046244037800218446424029800214142418d8517a235fc04f80292666040431a92d10efe01047e4401580020d5c0118099006e00ec6c58e59183200546de403b8002523c2828039272a515433a856d00024ccc41d848917c100e60008d8517a23e3c6ab403780023994000948f0a0a00bc9ca870928aa183433a88e11f11008600092a30f1a30d40a480ed004100d628086dd032a0f94061914f10f648f444c87b928ce1a0c25187d1014e11140b140298db6140c0cb83fd1e3621fc44188850f7e1d443c98028806300045c7402f8002361a012c001004a075473040258002009401781d51cc500be015802d03aa070c000832522d621e43aa8869182d00b600081d5171d00ae00081d51b0d00a628084d10c2203dc22640258002075401140218a5e2dea00dd2f31df500660008c98802b140c05840118002398a006c0011a8d002e0e8800780022c3a002c0011cc9000e6fa80018032000c02f8001000e003412980050052002c3b3887f0f0253d405b916514fd002e0008007001a094c002800b00220e2c00a8ad08007001400140198002001c006800500722b8200ac5cb150e05cc1cc884d1f5900460008005000e003401c8030800300140008abe8007000c5224001800a004400a800d000201d4014800b04a6008436f882310f60064012837f00364e8c01e40258052008436f882310f600643b38825004a4a8c2b38ac6804b00a436f882310f600643b38dc08033008401486df104621ec8a780750016000400c801b1b8a29b401e401980521b7c417875500310086010802909ee1474411887b0ece173a010c02909ee000c0008b6d0a3a208c417914f0eaa29b402191928037003417f875b0dbd005600a800d070a004403a802904a6071400d86df104a3bfc010805314c900860008b1a803700340e2802909ee000c00d80350a39005600a8011004a00a436f8825001a00bc572836f004250dc33a860d11c22a0a012c0150006003451e836f004250dc33a860d11c228ca00ac011003600a436f88250002145c58d92a30059004600a8025002200341bf80750052094c36f8053104621ec3b381c514a900460088015004a00a427d80030a3a208c43d876714762b1c03585c8804b00341c28015002201d40148253004a1b7c411882510f61e0442e80b7005654ac8b881c500a60d2c46c8867045214a4306881b14c500ae03a800d00521b7c412878129fa04d44118253070a13a4015865724160a442fa8495076611dc36988670b3e16ec03b933f149900ae0688028804b00440148015005654ac0e28024806b208c9688b2a804b000c5238025146100ae0148075002a1bac0088003001a000451e804506de0084a1b86750c1a00da00cc00101de019a008c00d00020064015801109f61474411882510f61e0401a835d0052217495880b7094e01d48be8056806b000c00c801109f614744129153104621ec01581850ece00a2015c019002213ec28e88250f0200ac958800d00ea00ec01a836f286e02f430693b5191d00ee006807504a613ec28e8825070a014c77f81c5181d00d600c801109f61474412878100564ac46f4802fa546000428b802d8e6a439a015c0110032003403a802900560dbca1b860d276a00ea015c00309f61474411800d00562dc496881c5164d00ae001800d0002020c5bb92d1038a02ba008c019000200ac01480111ca500ae001800117162e640508028803300ac017802d005200640448035002236ca01ac0890b9d006600680350dbe20943c0885d016e006403a403589f61474411800d00ea094c24e8003000221ec032837f27460714056402d80520034015849d005a01d48b781db001a094c00085170e6e1b1c018817328d24d62018c00323e900be01a84f70a3a20943c0802b001a01d412985ff0096006a016c00100ea094c2a3916f0bfe) (ReplayFast.packedGroup 5 0x16c3048f93007200ac09a801902d2048400bc00d055600fa009c1d50091003e0d081d50099001e0078a61038e001a007c00703ae00940038ae106a6003c58a8509001629140098b11064a081c120855711262c340af8675120e2c12009c00700262c4c39480131626002c522800f162a2b840128007002e2b4418f8843161a1c0c58282150c6a50fa00bc0131626006c00b8b048037001c0098b1309ca002c522800f162a0094958877f229e48f444c815f01da006c54a8a7f003a2ab4a34821b00a61dba00ec2ab15c1006e30182910a961a6c00f801c8027002c522801b15c1003e01280070a1a003c586801316221c8c2db85b30d2a07441538a4506823bec0108b1327362c142708475265e52844e74021800e1c8c2db8aad0a1a139401691ad0522113c0214013801e2c34570836d004a001c0058a450b7e2c4c38f9217008e004a007c00715c20db4012800b148a003c58885bf064a07c43048b1315a22c1438f82d3152a3bec26487f115e5003e0058a45000e0094213872315a213749608675160a00845568017001e1b6c5894025805e00cc58a80251622002c52285cd15a200ac53f841b004d00ce00381d703a22b845228035000e00ac0eb8ae1006614340128b1109ca1c7c47e91ad0cca198c4788aad160a2b4402d8b0d0a62113c3ff8043800e1c7c28681db0bea2bcc3ae81a915f900d600d8b128067001c01981d715c100ce003803500662c4a01ac4e50d7500ce0198006804b00ac00390c116260094570803383a2006c5224027804e2ab2017cae1004b075c003401b80360db41c8802f000e4e6c2df8b05162200d458a850d22c22b4402185fd0fb2200c586401b86ca00ac02e802b06da0e4401781a1000e1e343ec805710d22c1402f81b5036e057c0768033162a00944e4842716223e4c53f81350242006a019c78d06da06843ec805f036a057c43f839100b2093c3838033155a19d49ba8ad0804b057c003921715a200cc17b82fb0d2a1b5486a84b9004a473202bc05700bf141c57e405786da120c0158365013e05545cd9332805f0d94003802f162a1c8c3938b1115c208f4015805f0f1a1f6483c8ad1057629fc4558b0d0a06051477d805702420554582405f800e00bc58a872316221c9c570823d00560d9402ec78122a6216c378826f1dee2a52017c6eb000e00bc3968059806a2c149cd802b15c2016454a8a7f1df6112c20d8ad080b3016447c83030fae238c556405986f6142477b887f0f1a093c383923d155a0bec1a78ad0806b2b840038035161a3e3c5688059005601743bf87d710e253f494f886880bb238c9688aac80b3001c01a8b0d1f1e))) (q (ReplayFast.packedGroup 4 0x3400c82ab013200fc0c082e103ee254c02780130b761e342fb87811d3a16c2007c01d039a010401880050056012c0018001001600e41918037003202640c08009001a0aac01f8ef700350026025800b00720b5401f83e5229e29b40228e751f8a13d2002c01d009a000c164804b0002068400481c3008208f49cd8037007619f40af800b00720c7c0258359003d00060028001001a001c011801d0e6a073402580030386010400580390062173401b844b002200fc91d87d700a1000600380010386010407b803c80030a0c00080070092480c002400b803a0084005804d0096008c0108041003a000c1b6800f005606849cd85bf002a00ec01b92ef0fce1a742b991cd0a5e0242007c007009a007400182bb004201041b68017004a003c0028509247a22643dc870902be19d49ba828f00190096003804b0f4621fa00bc007002e012a007c007003a000c02582bb038640140e68041008a00c41b6800f042e057c4f080178f461e32007c0070096073401881c3008240140228503003a000c1b6835905760b2401b800f0906027c99980190c6a05a4a1380168043070c003401f8482141c01e401d83a6001a00dc78d009d002e00581d880270afc32682ea80230dbc2aa82730fb218d48a980290dad003e0ea8013001e00c4011803b0022) (q (ReplayFast.packedGroup 1 0x3c000803720f201547fa87d904de3bdc01f40018032000400681cd008200c4002802b01320604004400d803a07340208031000a00ac02580230006) (ReplayFast.packedGroup 0 0x381d5000e070c02581cd00620014015801d00060d64005803906d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38154 : (runProg 6 (evenMask 217) (s38154,get4 s38154 0) p38154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h76 h80 h92 h94 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R (R Z6634 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z925,Z4668,Z925,Z925⟩,⟨(R u45 Z1880 45),(R Z5285 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2781 u120 120),Z5750,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3883,(R (R Z7152 u44 44) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4796 u8 8) u20 20),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2133,(R (R (R Z5386 u20 20) u56 56) u120 120),Z2133,Z2133⟩,⟨Z3012,Z5980,Z3012,Z3012⟩⟩,⟨⟨Z340,Z4252,(R (R (R (R Z7753 u44 44) u64 64) u98 98) u108 108),Z340⟩,⟨Z1381,(R (R Z4881 u8 8) u103 103),Z1381,Z1381⟩,⟨(R u45 Z2394 45),Z5507,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z6170,Z3211,Z3211⟩⟩,⟨⟨Z554,Z4447,Z554,Z554⟩,⟨(R u93 Z1582 93),Z5162,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z6438,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z6666,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4715 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1946 u46 46),Z5310,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5784 u56 56) u120 120),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z190,(R Z4001 u8 8),(R Z7376 u64 64),Z190⟩,⟨(R Z1196 u88 88),(R Z4815 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,(R (R (R Z5413 u20 20) u56 56) u120 120),Z2204,Z2204⟩,⟨Z3038,Z6019,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z394 80),(R Z4296 u20 20),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u80 Z394 80)⟩,⟨Z1417,Z5059,Z1417,Z1417⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5539,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3294,Z6238,Z3294,Z3294⟩⟩,⟨⟨Z671,(R (R Z4500 u56 56) u120 120),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5200 u20 20) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z5662,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z6520 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R Z6817 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4760 u8 8) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1989,(R Z5330 u20 20),Z1989,Z1989⟩,⟨Z2964,(R Z5829 u103 103),Z2964,Z2964⟩⟩,⟨⟨Z267,(R Z4040 u8 8),(R (R Z7596 u64 64) u98 98),Z267⟩,⟨(R u93 Z1292 93),(R Z4835 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5447,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3067,(R (R Z6074 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R Z483 u12 12),Z4341,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5086 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z5570,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z6290 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4549,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1800,Z5230,Z1800,Z1800⟩,⟨Z2669,(R (R Z5703 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3564,(R Z6554 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3852,(R (R Z6952 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2074,(R Z5358 u20 20),Z2074,Z2074⟩,⟨Z2989,(R (R Z5863 u56 56) u120 120),Z2989,Z2989⟩⟩,⟨⟨Z294,Z4184,(R (R Z7711 u64 64) u92 92),Z294⟩,⟨Z1341,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2356 109),Z5474,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6120,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z524,(R Z4392 u103 103),Z524,Z524⟩,⟨(R u29 Z1508 29),Z5127,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,Z5599,Z2522,Z2522⟩,⟨Z3357,Z6394,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4590 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z5730 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3620,Z6588,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3703,(R (R Z6642 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z931,Z4683,Z931,Z931⟩,⟨(R u109 Z1905 109),(R Z5290 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R Z5757 u56 56) u120 120),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z175 76),Z3914,(R (R (R Z7250 u44 44) u98 98) u108 108),(R u76 Z175 76)⟩,⟨(R u24 Z1152 24),(R Z4800 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2156,(R (R Z5395 u20 20) u103 103),Z2156,Z2156⟩,⟨Z3021,Z5995,Z3021,Z3021⟩⟩,⟨⟨(R Z349 u103 103),(R Z4260 u20 20),Z7770,(R Z349 u103 103)⟩,⟨Z1401,(R Z4887 u8 8),Z1401,Z1401⟩,⟨(R u45 Z2398 45),Z5521,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),(R Z6190 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z564,Z4464,Z564,Z564⟩,⟨(R u93 Z1592 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2578 49),Z5644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,(R Z6446 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z6682,(R u65 Z34 65)⟩,⟨Z980,(R (R Z4720 u56 56) u120 120),Z980,Z980⟩,⟨Z1964,(R Z5315 u20 20),Z1964,Z1964⟩,⟨(R u113 Z2921 113),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4012 u8 8),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u1 Z213 1)⟩,⟨Z1200,(R Z4819 u8 8),Z1200,Z1200⟩,⟨(R Z2211 u44 44),Z5419,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3044,Z6030,Z3044,Z3044⟩⟩,⟨⟨(R u1 Z414 1),(R Z4303 u20 20),(R Z7817 u64 64),(R u1 Z414 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5067,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2475,(R Z5543 u103 103),Z2475,Z2475⟩,⟨Z3302,(R Z6254 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R Z696 u46 46),Z4512,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1723,(R Z5207 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z5671,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R (R Z6530 u64 64) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R (R Z6847 u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4766 u8 8),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1999,(R Z5335 u20 20),Z1999,Z1999⟩,⟨Z2973,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2973,Z2973⟩⟩,⟨⟨Z276,Z4124,(R (R Z7613 u44 44) u108 108),Z276⟩,⟨Z1307,(R Z4839 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z5453,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,Z6082,Z3080,Z3080⟩⟩,⟨⟨Z495,Z4361,Z495,Z495⟩,⟨(R u93 Z1495 93),Z5093,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z5578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,(R Z6362 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z811 80),(R Z4557 u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1814 u103 103),Z5238,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2676 u120 120),(R Z5709 u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3581,(R Z6562 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7009 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),(R (R Z4784 u8 8) u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5362 u20 20),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2993,(R (R Z5870 u56 56) u120 120),Z2993,Z2993⟩⟩,⟨⟨Z298,Z4196,(R Z7733 u98 98),Z298⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z4860 u8 8) u103 103),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2361 109),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6134,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4407 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),Z5135,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R Z5604 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,(R Z6410 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4612,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z5257,Z1851,Z1851⟩,⟨Z2751,Z5736,Z2751,Z2751⟩,⟨Z3641,(R Z6598 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R (R Z6648 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z936,Z4692,Z936,Z936⟩,⟨Z1924,(R (R Z5299 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2807,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2807,Z2807⟩⟩,⟨⟨Z180,(R (R Z3986 u8 8) u20 20),Z7307,Z180⟩,⟨Z1164,(R (R Z4805 u8 8) u103 103),Z1164,Z1164⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5402 u20 20),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3029,(R (R Z6003 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z380,(R Z4267 u20 20),(R (R Z7779 u44 44) u108 108),Z380⟩,⟨Z1406,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z5526,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3255,Z6202,Z3255,Z3255⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4475,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R Z6500 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z6696,(R u1 Z38 1)⟩,⟨Z985,(R Z4751 u8 8),Z985,Z985⟩,⟨(R Z1973 u98 98),(R (R Z5319 u20 20) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2939 113),(R (R Z5807 u56 56) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4024 u8 8),(R (R Z7546 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4824 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2235,Z5432,Z2235,Z2235⟩,⟨Z3048,Z6046,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z452 65),Z4314,(R (R Z7824 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u29 Z1471 29),Z5072,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2482 u108 108),Z5557,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3312 u120 120),(R (R Z6268 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z724,Z4529,Z724,Z724⟩,⟨Z1736,(R Z5214 u103 103),Z1736,Z1736⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z5683 u56 56) u103 103) u120 120),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3521,(R Z6538 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,Z6857,(R u1 Z89 1)⟩,⟨Z1065,(R Z4770 u8 8),Z1065,Z1065⟩,⟨Z2031,(R Z5343 u20 20),Z2031,Z2031⟩,⟨Z2979,(R (R Z5848 u56 56) u120 120),Z2979,Z2979⟩⟩,⟨⟨Z283,Z4136,(R (R (R Z7617 u44 44) u64 64) u108 108),Z283⟩,⟨Z1321,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z5458,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6090,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z499 76),Z4377,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5099,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2514 113),Z5584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R Z6375 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4568,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R Z2680 u120 120),Z5716,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3591,Z6570,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R (R Z7088 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4788 u8 8) u20 20),Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R Z5373 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2997,Z5934,Z2997,Z2997⟩⟩,⟨⟨Z315,(R Z4224 u103 103),(R Z7742 u98 98),Z315⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z4868 u8 8) u103 103),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2365 109),(R (R Z5495 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6144 u44 44) u108 108),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4420,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1564 29),Z5141,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z5608,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z6418,Z3390,Z3390⟩⟩,⟨⟨(R Z905 u20 20),(R Z4640 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5262,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2757 u56 56),Z5741,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3651,Z6606,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z6654,(R u65 Z23 65)⟩,⟨(R Z960 u20 20),(R (R Z4696 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1937,Z5306,Z1937,Z1937⟩,⟨(R (R Z2834 u103 103) u120 120),Z5776,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z184 76),(R Z3992 u8 8),Z7314,(R u76 Z184 76)⟩,⟨Z1190,(R Z4811 u8 8),Z1190,Z1190⟩,⟨(R Z2187 u98 98),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3033,Z6008,Z3033,Z3033⟩⟩,⟨⟨Z386,(R Z4280 u20 20),(R (R Z7798 u44 44) u108 108),Z386⟩,⟨(R Z1410 u92 92),(R Z4902 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5531,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3261,Z6218,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4491,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨(R u113 Z2602 113),Z5658,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R (R (R Z6508 u44 44) u92 92) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z6710 u64 64),(R u1 Z42 1)⟩,⟨Z1019,(R Z4755 u8 8),Z1019,Z1019⟩,⟨Z1980,(R Z5324 u20 20),Z1980,Z1980⟩,⟨Z2953,(R Z5823 u103 103),Z2953,Z2953⟩⟩,⟨⟨Z255,(R (R (R Z4034 u8 8) u56 56) u120 120),(R (R Z7550 u44 44) u108 108),Z255⟩,⟨Z1278,(R Z4829 u8 8),Z1278,Z1278⟩,⟨(R Z2239 u108 108),(R (R Z5439 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3052,(R Z6062 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z466,Z4334,(R (R (R Z7829 u44 44) u64 64) u108 108),Z466⟩,⟨(R u29 Z1476 29),(R Z5079 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2494 49),(R Z5561 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3316 u120 120),Z6280,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z750,(R (R Z4539 u56 56) u120 120),Z750,Z750⟩,⟨Z1787,Z5219,Z1787,Z1787⟩,⟨Z2662,(R (R Z5698 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3547,(R Z6546 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R (R Z6866 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R Z4774 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5351 u20 20),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2985,Z5856,Z2985,Z2985⟩⟩,⟨⟨Z290,Z4164,(R (R (R Z7696 u64 64) u92 92) u98 98),Z290⟩,⟨Z1328,(R Z4849 u8 8),Z1328,Z1328⟩,⟨(R u109 Z2324 109),Z5463,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z6106,Z3105,Z3105⟩⟩,⟨⟨Z504,Z4384,Z504,Z504⟩,⟨(R u29 Z1504 29),Z5104,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R (R Z5594 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,Z6384,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z827 80),Z4580,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1825,Z5246,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z5722,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,Z6580,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R Z7136 u64 64) u98 98),Z141⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4792 u8 8) u20 20),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z2116 109),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3005,Z5956,Z3005,Z3005⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4240 u56 56) u120 120),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z321 u8 8)⟩,⟨Z1369,(R Z4875 u8 8),Z1369,Z1369⟩,⟨(R u45 Z2384 45),(R (R Z5499 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3206 u94 94),Z6156,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u76 Z547 76),Z4431,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1568 29),Z5147,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R Z5617 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,Z6428,Z3424,Z3424⟩⟩,⟨⟨Z921,Z4652,Z921,Z921⟩,⟨(R (R Z1870 u98 98) u108 108),Z5267,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2777,Z5746,Z2777,Z2777⟩,⟨Z3672,(R Z6626 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z6636 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z926,Z4671,Z926,Z926⟩,⟨(R u45 Z1885 45),(R Z5286 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2782 u120 120),Z5751,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3884,(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1148,(R (R Z4797 u8 8) u20 20),Z1148,Z1148⟩,⟨Z2136,(R Z5388 u20 20),Z2136,Z2136⟩,⟨Z3016,(R Z5990 u98 98),Z3016,Z3016⟩⟩,⟨⟨Z343,(R Z4254 u20 20),(R (R Z7758 u64 64) u98 98),Z343⟩,⟨Z1382,(R (R Z4882 u8 8) u103 103),Z1382,Z1382⟩,⟨(R u45 Z2395 45),Z5508,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3228,Z6178,Z3228,Z3228⟩⟩,⟨⟨Z555,(R (R Z4455 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1583 93),Z5164,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z5636,Z2575,Z2575⟩,⟨Z3454,Z6440,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z6674,(R u65 Z28 65)⟩,⟨Z971,(R (R Z4716 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1948 u46 46),Z5312,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2839 u103 103),(R (R Z5785 u56 56) u120 120),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4003 u8 8),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z4816 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,(R (R (R Z5414 u20 20) u56 56) u120 120),Z2205,Z2205⟩,⟨Z3041,Z6022,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z397 80),(R (R (R Z4297 u20 20) u56 56) u120 120),(R Z7807 u64 64),(R u80 Z397 80)⟩,⟨Z1420,Z5061,Z1420,Z1420⟩,⟨Z2469,Z5540,Z2469,Z2469⟩,⟨Z3296,Z6242,Z3296,Z3296⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4503,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z5666,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R Z6524 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R (R (R Z6832 u44 44) u92 92) u108 108),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R Z4761 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,(R Z5331 u20 20),Z1990,Z1990⟩,⟨Z2965,(R Z5831 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u8 8),(R Z4047 u8 8),(R (R Z7598 u44 44) u108 108),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R Z4836 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),(R (R Z5450 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6076 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4354 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1492 93),(R Z5087 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z5572,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,Z6350,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4551,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1811,(R (R Z5231 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2670,(R (R Z5704 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3566,(R Z6556 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R (R Z6985 u44 44) u92 92) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R Z4781 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5359 u20 20) u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2990,(R (R Z5864 u56 56) u120 120),Z2990,Z2990⟩⟩,⟨⟨Z295,Z4186,(R (R (R Z7713 u44 44) u92 92) u108 108),Z295⟩,⟨Z1342,(R Z4856 u8 8),Z1342,Z1342⟩,⟨(R u109 Z2357 109),(R (R Z5477 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6126 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,Z4401,Z525,Z525⟩,⟨(R u29 Z1509 29),Z5129,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z5601,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R Z6398 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z5254 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2731,(R Z5731 u103 103),Z2731,Z2731⟩,⟨Z3633,Z6590,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R (R Z6643 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z932,Z4684,Z932,Z932⟩,⟨(R u109 Z1906 109),(R Z5291 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),Z5759,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z3958 u56 56) u120 120),(R (R Z7258 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),(R Z4801 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z5399 u20 20) u56 56) u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3023,Z5996,Z3023,Z3023⟩⟩,⟨⟨(R Z350 u103 103),(R Z4263 u20 20),(R Z7775 u64 64),(R Z350 u103 103)⟩,⟨Z1402,(R Z4888 u8 8),Z1402,Z1402⟩,⟨(R u109 Z2409 109),Z5522,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,(R Z6192 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4467,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1593 93),Z5177,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z5646,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R (R Z6494 u92 92) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z6686 u64 64),Z35⟩,⟨Z981,Z4728,Z981,Z981⟩,⟨Z1966,(R Z5316 u20 20),Z1966,Z1966⟩,⟨(R u113 Z2928 113),(R Z5794 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4013 u8 8),(R (R Z7530 u64 64) u98 98),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),(R Z4820 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2212 u44 44),Z5422,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3045,Z6032,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z420 1),(R Z4304 u20 20),(R (R Z7818 u44 44) u108 108),(R u1 Z420 1)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5069 u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u80 Z2476 80),Z5544,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3303,Z6258,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z708 80),(R Z4521 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1727,Z5210,Z1727,Z1727⟩,⟨(R u113 Z2617 113),(R (R Z5676 u56 56) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,(R (R Z6532 u64 64) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,Z6848,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z4767 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R (R (R Z5336 u20 20) u56 56) u120 120),Z2001,Z2001⟩,⟨Z2975,(R (R Z5843 u56 56) u120 120),Z2975,Z2975⟩⟩,⟨⟨Z277,(R Z4126 u20 20),(R (R Z7614 u44 44) u108 108),Z277⟩,⟨Z1310,(R Z4840 u8 8),Z1310,Z1310⟩,⟨(R u109 Z2317 109),Z5455,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3083,Z6084,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z496 76),Z4365,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1496 93),(R Z5094 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R (R Z5581 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z6366,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z813 80),(R Z4560 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1815,(R Z5239 u103 103),Z1815,Z1815⟩,⟨(R Z2677 u120 120),(R (R Z5713 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3582,(R Z6564 u98 98),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z7015 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),(R (R Z4785 u8 8) u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5363 u20 20),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2994,(R (R Z5871 u56 56) u120 120),Z2994,Z2994⟩⟩,⟨⟨Z299,Z4204,(R (R (R Z7734 u44 44) u98 98) u108 108),Z299⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z4864 u8 8) u56 56) u120 120),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2362 109),(R Z5487 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3158,Z6136,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4408 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1555 29),Z5136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z5605,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3378,(R Z6412 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z883,(R Z4624 u103 103),Z883,Z883⟩,⟨Z1854,Z5259,Z1854,Z1854⟩,⟨Z2752,Z5737,Z2752,Z2752⟩,⟨Z3642,(R Z6600 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R (R Z6650 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R (R Z4693 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1931,Z5301,Z1931,Z1931⟩,⟨(R Z2810 u56 56),(R Z5766 u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z3988 u8 8) u20 20),(R Z7309 u92 92),(R u76 Z181 76)⟩,⟨Z1167,(R Z4806 u8 8),Z1167,Z1167⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R (R Z5404 u20 20) u56 56) u120 120),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3030,(R (R Z6004 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z381 80),(R Z4274 u20 20),(R (R Z7780 u44 44) u108 108),(R u80 Z381 80)⟩,⟨(R Z1407 u92 92),(R (R (R Z4899 u8 8) u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2424 109),Z5527,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,(R (R Z6206 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5187 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),Z5652,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,(R Z6502 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z6698 u64 64),(R u1 Z39 1)⟩,⟨Z986,(R (R Z4752 u8 8) u20 20),Z986,Z986⟩,⟨Z1974,(R Z5320 u20 20),Z1974,Z1974⟩,⟨Z2942,(R (R Z5811 u56 56) u120 120),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u8 8),(R (R Z7547 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4825 u8 8),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R Z2236 u108 108),Z5433,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3049,Z6048,Z3049,Z3049⟩⟩,⟨⟨Z455,Z4316,(R (R Z7825 u44 44) u108 108),Z455⟩,⟨(R u29 Z1472 29),(R Z5073 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),Z5558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3313,Z6270,Z3313,Z3313⟩⟩,⟨⟨(R Z746 u16 16),Z4531,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1737,Z5215,Z1737,Z1737⟩,⟨(R Z2652 u20 20),(R (R Z5689 u56 56) u120 120),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3525,(R Z6540 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3822,(R Z6862 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4771 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2032,(R Z5347 u20 20),Z2032,Z2032⟩,⟨Z2982,(R (R Z5849 u56 56) u120 120),Z2982,Z2982⟩⟩,⟨⟨Z285,Z4140,(R Z7629 u64 64),Z285⟩,⟨Z1322,(R Z4846 u8 8),Z1322,Z1322⟩,⟨(R u109 Z2321 109),(R (R Z5460 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6094,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4381,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1501 29),Z5100,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z5587,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R (R Z6376 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4572,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1821,(R (R Z5243 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z5717 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3596,(R (R Z6574 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R Z7106 u64 64),(R u65 Z129 65)⟩,⟨Z1127,(R (R Z4789 u8 8) u20 20),Z1127,Z1127⟩,⟨Z2107,(R (R Z5374 u20 20) u103 103),Z2107,Z2107⟩,⟨Z2998,Z5935,Z2998,Z2998⟩⟩,⟨⟨Z317,Z4228,(R Z7745 u98 98),Z317⟩,⟨Z1360,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1360,Z1360⟩,⟨Z2381,Z5496,Z2381,Z2381⟩,⟨Z3195,Z6146,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z544 76),Z4423,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1565 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R Z5609 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,(R (R Z6422 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z906 u20 20),(R Z4641 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1867 u98 98),(R (R Z5264 u56 56) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2768,Z5742,Z2768,Z2768⟩,⟨Z3656,Z6610,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z6656,(R u65 Z24 65)⟩,⟨Z967,(R (R Z4709 u56 56) u120 120),Z967,Z967⟩,⟨Z1940,(R (R Z5307 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2835 u120 120),Z5777,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z185 76),(R Z3994 u8 8),Z7318,(R u76 Z185 76)⟩,⟨Z1191,(R Z4812 u8 8),Z1191,Z1191⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5409 u20 20),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3034,Z6010,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4284 u20 20) u103 103),(R (R Z7799 u44 44) u108 108),(R u80 Z388 80)⟩,⟨(R Z1411 u92 92),(R Z4903 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5532,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3263,Z6222,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4492,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z5659 u56 56) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R Z6512 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R Z6712 u64 64),(R u1 Z43 1)⟩,⟨Z1025,(R Z4756 u8 8),Z1025,Z1025⟩,⟨Z1983,(R Z5325 u20 20),Z1983,Z1983⟩,⟨Z2958,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2958,Z2958⟩⟩,⟨⟨Z256,(R (R (R Z4035 u8 8) u56 56) u120 120),(R (R (R Z7551 u44 44) u64 64) u108 108),Z256⟩,⟨(R u93 Z1281 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u108 108),Z5441,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3054,Z6066,Z3054,Z3054⟩⟩,⟨⟨Z476,Z4336,(R (R (R Z7831 u44 44) u64 64) u108 108),Z476⟩,⟨(R u29 Z1483 29),(R Z5081 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,Z6284,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4540 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1788,Z5220,Z1788,Z1788⟩,⟨Z2663,Z5699,Z2663,Z2663⟩,⟨Z3550,(R Z6548 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z6867 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z4775 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2067,(R Z5353 u20 20),Z2067,Z2067⟩,⟨Z2986,(R (R Z5857 u56 56) u120 120),Z2986,Z2986⟩⟩,⟨⟨Z291,Z4172,(R (R (R Z7698 u44 44) u92 92) u108 108),Z291⟩,⟨Z1329,(R Z4850 u8 8),Z1329,Z1329⟩,⟨(R u109 Z2325 109),Z5464,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6108,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z505,Z4386,Z505,Z505⟩,⟨(R u29 Z1505 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z5596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,Z6386,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4581,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z5249,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z5723,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,Z6582,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3880,(R (R Z7138 u44 44) u108 108),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4793 u8 8) u20 20),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z2121 109),(R Z5379 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3006,Z5958,Z3006,Z3006⟩⟩,⟨⟨(R Z323 u8 8),Z4244,(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z323 u8 8)⟩,⟨Z1370,(R (R Z4876 u8 8) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R (R Z5503 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3207 u94 94),Z6158,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u76 Z548 76),Z4432,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1569 29),Z5148,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),(R (R Z5621 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,Z6430,Z3427,Z3427⟩⟩,⟨⟨Z922,(R (R Z4657 u56 56) u120 120),Z922,Z922⟩,⟨Z1871,(R (R Z5273 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2778,(R (R Z5747 u56 56) u120 120),Z2778,Z2778⟩,⟨Z3675,(R Z6627 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R Z6638 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z927,(R (R Z4677 u56 56) u120 120),Z927,Z927⟩,⟨(R u45 Z1886 45),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2783 u120 120),Z5752,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3885,(R Z7169 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1149 24),(R (R Z4798 u8 8) u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2144,(R (R Z5392 u20 20) u103 103),Z2144,Z2144⟩,⟨Z3017,(R Z5992 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z347,(R Z4256 u20 20),(R (R Z7767 u64 64) u98 98),Z347⟩,⟨Z1383,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2396 45),Z5516,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3232 u64 64),Z6180,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z557,(R (R Z4456 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1590 93),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z5638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,Z6442,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z6676,(R u65 Z30 65)⟩,⟨Z972,(R (R Z4717 u56 56) u120 120),Z972,Z972⟩,⟨(R Z1950 u46 46),(R Z5313 u20 20),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u49 Z2895 49),Z5787,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4004 u8 8),(R (R Z7494 u44 44) u108 108),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),(R Z4817 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,(R Z5416 u20 20),Z2209,Z2209⟩,⟨Z3042,Z6024,Z3042,Z3042⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z7811 u64 64),(R Z402 u88 88)⟩,⟨Z1426,Z5062,Z1426,Z1426⟩,⟨(R u80 Z2470 80),Z5541,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3297,Z6244,Z3297,Z3297⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4504,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z5668 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z6526 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z6840 u98 98),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),(R (R (R Z4764 u8 8) u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1993,(R (R Z5332 u20 20) u103 103),Z1993,Z1993⟩,⟨Z2967,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2967,Z2967⟩⟩,⟨⟨(R Z271 u8 8),(R Z4048 u8 8),(R (R Z7605 u44 44) u108 108),(R Z271 u8 8)⟩,⟨(R u93 Z1299 93),(R Z4837 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),Z5451,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6078,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4356 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),Z5090,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R (R Z5573 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z6358 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4553,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1812 u103 103),Z5234,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2674,Z5707,Z2674,Z2674⟩,⟨Z3572,(R Z6558 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R (R (R Z6994 u44 44) u98 98) u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),(R Z4782 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2078 u103 103),(R Z5360 u20 20),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2991,(R (R Z5865 u56 56) u120 120),Z2991,Z2991⟩⟩,⟨⟨Z296,Z4188,(R (R (R Z7714 u44 44) u92 92) u108 108),Z296⟩,⟨Z1343,(R Z4857 u8 8),Z1343,Z1343⟩,⟨(R u109 Z2358 109),Z5479,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6128 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z529,(R (R Z4405 u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1510 29),Z5131,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z5602,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z6406 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1842 u44 44),Z5255,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2734,(R (R Z5734 u56 56) u120 120),Z2734,Z2734⟩,⟨Z3635,Z6594,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R (R Z6644 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z933,Z4688,Z933,Z933⟩,⟨(R u109 Z1917 109),(R (R Z5294 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z5761 u103 103),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z178 76),(R Z3980 u8 8),(R (R Z7265 u44 44) u108 108),(R u76 Z178 76)⟩,⟨(R u24 Z1155 24),(R Z4802 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5400 u20 20),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3026,(R (R Z6001 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R Z351 u103 103),(R Z4264 u20 20),(R (R Z7776 u44 44) u108 108),(R Z351 u103 103)⟩,⟨Z1403,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1403,Z1403⟩,⟨(R u109 Z2411 109),(R Z5524 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,(R Z6194 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4469,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),(R (R Z5647 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,(R (R Z6496 u92 92) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z6690,(R u1 Z36 1)⟩,⟨Z983,Z4729,Z983,Z983⟩,⟨(R Z1971 u98 98),(R Z5317 u20 20),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2933 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4016 u8 8),(R (R Z7532 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2229,(R Z5423 u103 103),Z2229,Z2229⟩,⟨Z3046,Z6034,Z3046,Z3046⟩⟩,⟨⟨(R u65 Z440 65),(R Z4311 u20 20),(R (R Z7819 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),Z5070,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2477 80),(R (R Z5547 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3309,Z6262,Z3309,Z3309⟩⟩,⟨⟨(R u80 Z712 80),Z4527,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1734,Z5211,Z1734,Z1734⟩,⟨Z2628,Z5678,Z2628,Z2628⟩,⟨Z3506,(R Z6534 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3816,(R (R Z6849 u44 44) u108 108),(R Z87 u98 98)⟩,⟨(R u29 Z1050 29),(R (R Z4768 u8 8) u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2003,(R Z5338 u20 20),Z2003,Z2003⟩,⟨Z2976,Z5846,Z2976,Z2976⟩⟩,⟨⟨Z281,(R Z4128 u20 20),(R (R Z7615 u44 44) u108 108),Z281⟩,⟨Z1311,(R (R Z4841 u8 8) u103 103),Z1311,Z1311⟩,⟨(R u109 Z2318 109),(R Z5456 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,Z6086,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z497 76),Z4373,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R Z5582 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,Z6368,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4564,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1817 u103 103),Z5240,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2678,Z5714,Z2678,Z2678⟩,⟨Z3585,(R (R Z6566 u64 64) u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R (R (R Z7021 u44 44) u64 64) u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1109 24),(R (R Z4786 u8 8) u20 20),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z2082 u120 120),(R Z5368 u20 20),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2995,Z5899,Z2995,Z2995⟩⟩,⟨⟨Z300,Z4208,(R (R Z7740 u64 64) u98 98),Z300⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4866 u8 8),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2363 109),(R (R Z5490 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6138,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4412,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1556 29),Z5137,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z5606,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,Z6414,Z3382,Z3382⟩⟩,⟨⟨Z900,(R Z4628 u103 103),Z900,Z900⟩,⟨Z1863,(R Z5260 u103 103),Z1863,Z1863⟩,⟨Z2754,(R (R Z5739 u56 56) u120 120),Z2754,Z2754⟩,⟨Z3645,(R (R Z6602 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R (R Z6651 u44 44) u64 64) u108 108),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R (R Z4694 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1934,Z5302,Z1934,Z1934⟩,⟨Z2828,Z5772,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z182 76),(R Z3989 u8 8),(R Z7310 u98 98),(R u76 Z182 76)⟩,⟨Z1186,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z2185 u108 108),(R Z5405 u20 20),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3031,Z6006,Z3031,Z3031⟩⟩,⟨⟨Z383,(R Z4276 u20 20),(R (R (R Z7781 u44 44) u64 64) u108 108),Z383⟩,⟨(R Z1408 u92 92),(R (R (R Z4900 u8 8) u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2433 u103 103),(R (R Z5528 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3259,(R (R Z6208 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4487,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1642 80),(R (R Z5188 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2590 49),Z5653,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,(R Z6504 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,Z6702,(R u1 Z40 1)⟩,⟨Z988,(R Z4753 u8 8),Z988,Z988⟩,⟨(R Z1975 u98 98),(R Z5322 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2946,(R (R Z5813 u56 56) u120 120),Z2946,Z2946⟩⟩,⟨⟨Z244,(R Z4032 u8 8),(R (R Z7548 u44 44) u108 108),Z244⟩,⟨Z1254,(R Z4826 u8 8),Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z5434,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3050,Z6050,Z3050,Z3050⟩⟩,⟨⟨Z459,Z4328,(R (R (R Z7826 u44 44) u64 64) u108 108),Z459⟩,⟨(R u29 Z1473 29),(R Z5074 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),(R Z5559 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3314 u120 120),Z6272,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4537 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R (R Z2653 u20 20) u56 56),Z5691,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3545,(R (R (R Z6542 u44 44) u98 98) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z6863 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z4772 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2035,(R (R (R Z5348 u20 20) u56 56) u120 120),Z2035,Z2035⟩,⟨Z2983,Z5852,Z2983,Z2983⟩⟩,⟨⟨Z286,Z4144,(R Z7632 u64 64),Z286⟩,⟨Z1323,(R Z4847 u8 8),Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z5461,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6098 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z501 76),Z4382,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1502 29),Z5101,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z5588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6378,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4573 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1822,Z5244,Z1822,Z1822⟩,⟨(R u49 Z2688 49),Z5718,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,(R (R Z6576 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R (R (R Z7121 u44 44) u92 92) u108 108),(R u65 Z130 65)⟩,⟨Z1128,(R (R Z4790 u8 8) u20 20),Z1128,Z1128⟩,⟨(R u109 Z2110 109),(R Z5375 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z5939,Z2999,Z2999⟩⟩,⟨⟨Z318,Z4232,(R (R Z7747 u64 64) u98 98),Z318⟩,⟨Z1363,(R Z4873 u8 8),Z1363,Z1363⟩,⟨Z2382,Z5497,Z2382,Z2382⟩,⟨Z3196,Z6150,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z545 76),Z4427,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1566 29),Z5145,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R Z5613 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,(R (R Z6424 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z907 u20 20),(R Z4648 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5265,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2769,(R (R Z5743 u56 56) u120 120),Z2769,Z2769⟩,⟨Z3665,Z6614,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z6658,(R u65 Z25 65)⟩,⟨Z968,(R (R Z4711 u56 56) u120 120),Z968,Z968⟩,⟨Z1943,(R (R Z5308 u56 56) u120 120),Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z186,(R Z3996 u8 8),(R (R (R Z7355 u44 44) u98 98) u108 108),Z186⟩,⟨Z1193,(R Z4813 u8 8),Z1193,Z1193⟩,⟨Z2189,(R Z5411 u20 20),Z2189,Z2189⟩,⟨Z3035,Z6014,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z390 80),(R Z4288 u20 20),(R (R Z7800 u44 44) u108 108),(R u80 Z390 80)⟩,⟨Z1412,(R Z5057 u20 20),Z1412,Z1412⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5534 u103 103),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3291,Z6224,Z3291,Z3291⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4497 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5196 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z5660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,(R Z6514 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z6757 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1031,(R Z4757 u8 8),Z1031,Z1031⟩,⟨Z1984,(R Z5326 u20 20),Z1984,Z1984⟩,⟨Z2959,(R Z5827 u103 103),Z2959,Z2959⟩⟩,⟨⟨Z264,(R (R (R Z4036 u8 8) u56 56) u120 120),(R (R (R Z7581 u44 44) u92 92) u108 108),Z264⟩,⟨(R u93 Z1286 93),(R Z4831 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z5443,Z2241,Z2241⟩,⟨Z3056,Z6068,Z3056,Z3056⟩⟩,⟨⟨Z477,(R Z4338 u103 103),(R (R (R Z7832 u44 44) u64 64) u108 108),Z477⟩,⟨(R u93 Z1489 93),(R Z5082 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2502 49),Z5567,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,Z6286,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z758 80),Z4545,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1789,Z5224,Z1789,Z1789⟩,⟨Z2664,Z5701,Z2664,Z2664⟩,⟨Z3555,(R Z6550 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R (R (R Z6868 u44 44) u64 64) u108 108),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4776 u8 8) u103 103),Z1091,Z1091⟩,⟨Z2069,(R Z5356 u20 20),Z2069,Z2069⟩,⟨Z2987,(R (R Z5858 u56 56) u120 120),Z2987,Z2987⟩⟩,⟨⟨Z292,(R (R Z4175 u56 56) u120 120),(R (R (R Z7705 u44 44) u92 92) u108 108),Z292⟩,⟨Z1330,(R (R Z4851 u8 8) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2326 109),(R (R Z5469 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6114,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z510,Z4388,Z510,Z510⟩,⟨(R u29 Z1506 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2520 113),Z5597,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3353,Z6390,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R Z5250 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z5724,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,Z6584,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3881,(R (R Z7145 u44 44) u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4794 u8 8) u20 20),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z2122 109),(R Z5380 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3009,Z5962,Z3009,Z3009⟩⟩,⟨⟨Z329,Z4246,(R (R (R Z7751 u44 44) u98 98) u108 108),Z329⟩,⟨Z1376,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R (R Z5504 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3208 u94 94),Z6164,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z550,Z4436,Z550,Z550⟩,⟨(R u93 Z1580 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R Z5625 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,Z6434,Z3430,Z3430⟩⟩,⟨⟨Z923,(R (R Z4660 u56 56) u120 120),Z923,Z923⟩,⟨(R u45 Z1873 45),(R (R Z5281 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2779,(R (R Z5748 u56 56) u120 120),Z2779,Z2779⟩,⟨Z3680,(R (R Z6630 u44 44) u108 108),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R Z6640 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z930,(R (R Z4680 u56 56) u120 120),Z930,Z930⟩,⟨Z1894,(R Z5289 u103 103),Z1894,Z1894⟩,⟨(R Z2784 u120 120),Z5754,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z172 76),Z3886,(R (R Z7208 u44 44) u108 108),(R u76 Z172 76)⟩,⟨(R u24 Z1151 24),(R Z4799 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2146,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z2146,Z2146⟩,⟨Z3018,Z5994,Z3018,Z3018⟩⟩,⟨⟨(R Z348 u103 103),(R Z4258 u20 20),(R (R Z7769 u44 44) u108 108),(R Z348 u103 103)⟩,⟨Z1400,(R Z4886 u8 8),Z1400,Z1400⟩,⟨(R u45 Z2397 45),(R (R Z5517 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3234 u64 64),Z6182,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z558,Z4461,Z558,Z558⟩,⟨(R u93 Z1591 93),(R Z5171 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),(R (R Z5643 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,Z6444,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z6680,(R u65 Z32 65)⟩,⟨Z979,(R (R Z4719 u56 56) u120 120),Z979,Z979⟩,⟨Z1960,(R Z5314 u20 20),Z1960,Z1960⟩,⟨(R u49 Z2907 49),(R Z5789 u103 103),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4010 u8 8),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u1 Z207 1)⟩,⟨(R Z1199 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2210 u44 44),(R Z5417 u20 20),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3043,(R Z6028 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4300 u20 20) u56 56) u120 120),(R Z7814 u64 64),(R u1 Z408 1)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5066,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u80 Z2471 80),Z5542,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3300,(R Z6252 u92 92),Z3300,Z3300⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4505,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5205 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z5669,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3501,(R Z6528 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R (R Z6841 u44 44) u98 98) u108 108),(R u65 Z66 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4765 u8 8),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,(R Z5333 u20 20),Z1996,Z1996⟩,⟨Z2968,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2968,Z2968⟩⟩,⟨⟨(R Z273 u8 8),Z4122,(R Z7611 u64 64),(R Z273 u8 8)⟩,⟨Z1304,(R Z4838 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2315 109),Z5452,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3079,Z6080,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z489 76),Z4357,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),Z5091,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R (R Z5577 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R Z6360 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4556,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1813 u103 103),Z5235,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2675 u120 120),Z5708,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3575,(R Z6560 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R (R Z7002 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1105,(R Z4783 u8 8),Z1105,Z1105⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5361 u20 20),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2992,(R (R Z5869 u56 56) u120 120),Z2992,Z2992⟩⟩,⟨⟨Z297,Z4194,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z297⟩,⟨Z1353,(R Z4858 u8 8),Z1353,Z1353⟩,⟨(R u109 Z2360 109),Z5480,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6130 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4406 u56 56) u120 120),Z531,Z531⟩,⟨Z1553,(R (R Z5134 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z5603,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,(R Z6408 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z5256,Z1850,Z1850⟩,⟨Z2742,Z5735,Z2742,Z2742⟩,⟨Z3639,Z6596,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R (R Z6646 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z934,Z4691,Z934,Z934⟩,⟨(R Z1920 u103 103),Z5296,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2802,(R Z5762 u103 103),Z2802,Z2802⟩⟩,⟨⟨Z179,(R Z3984 u8 8),(R (R (R Z7277 u44 44) u64 64) u108 108),Z179⟩,⟨(R u24 Z1158 24),(R Z4804 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5401 u20 20),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3028,(R (R Z6002 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z352 u103 103),(R Z4265 u20 20),(R (R Z7778 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1404,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2420 109),Z5525,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3246,Z6198,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4471,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2587 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,(R Z6498 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z6694,(R u1 Z37 1)⟩,⟨Z984,Z4730,Z984,Z984⟩,⟨(R Z1972 u98 98),(R Z5318 u20 20),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2934 113),(R (R Z5803 u56 56) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4020 u8 8) u103 103),(R (R Z7539 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z4823 u8 8),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2232,(R (R Z5427 u56 56) u120 120),Z2232,Z2232⟩,⟨Z3047,Z6038,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z446 65),(R Z4312 u20 20),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),Z5071,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2481 80),(R (R Z5555 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3311 u120 120),(R (R Z6266 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z722 u94 94),Z4528,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1735,Z5213,Z1735,Z1735⟩,⟨(R Z2649 u56 56),(R Z5682 u103 103),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3519,(R Z6536 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R Z6856 u44 44) u108 108),Z88⟩,⟨(R u29 Z1051 29),(R Z4769 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2030,(R Z5342 u20 20),Z2030,Z2030⟩,⟨Z2978,(R (R Z5847 u56 56) u120 120),Z2978,Z2978⟩⟩,⟨⟨Z282,Z4134,(R (R Z7616 u44 44) u108 108),Z282⟩,⟨Z1317,(R Z4842 u8 8),Z1317,Z1317⟩,⟨(R u109 Z2319 109),Z5457,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u92 92),Z6088,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u76 Z498 76),Z4376,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1498 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R (R Z5583 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R (R Z6374 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4566,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R Z2679 u120 120),Z5715,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3589,(R (R Z6568 u64 64) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7082,(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),(R (R Z4787 u8 8) u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2083,(R (R (R Z5369 u20 20) u56 56) u120 120),Z2083,Z2083⟩,⟨Z2996,(R (R Z5926 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z314,Z4216,(R (R (R Z7741 u44 44) u98 98) u108 108),Z314⟩,⟨(R Z1358 u94 94),(R Z4867 u8 8),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2364 109),Z5493,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6142 u44 44) u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4413,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1557 29),(R Z5140 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z5607,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,Z6416,Z3385,Z3385⟩⟩,⟨⟨Z901,(R (R (R Z4636 u56 56) u103 103) u120 120),Z901,Z901⟩,⟨(R (R Z1865 u98 98) u108 108),Z5261,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2756 u56 56),Z5740,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3649,(R (R Z6604 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R (R Z6652 u44 44) u64 64) u108 108),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R (R Z4695 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1936,(R (R Z5303 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2831,(R (R Z5775 u56 56) u120 120),Z2831,Z2831⟩⟩,⟨⟨Z183,(R Z3990 u8 8),(R (R Z7313 u44 44) u108 108),Z183⟩,⟨Z1187,(R Z4810 u8 8),Z1187,Z1187⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5407 u20 20),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3032,Z6007,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z384 80),(R Z4278 u20 20),(R (R Z7797 u44 44) u108 108),(R u80 Z384 80)⟩,⟨(R Z1409 u92 92),(R Z4901 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2435,Z5529,Z2435,Z2435⟩,⟨Z3260,Z6210,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4488,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z5189 u56 56) u120 120),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2591 49),(R Z5655 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R (R (R Z6506 u44 44) u92 92) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z6706 u64 64),(R u1 Z41 1)⟩,⟨Z1018,(R Z4754 u8 8),Z1018,Z1018⟩,⟨(R Z1976 u98 98),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2952,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2952,Z2952⟩⟩,⟨⟨Z247,(R (R (R Z4033 u8 8) u56 56) u120 120),(R (R Z7549 u44 44) u108 108),Z247⟩,⟨(R u29 Z1255 29),(R Z4827 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),Z5436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,(R Z6058 u92 92),Z3051,Z3051⟩⟩,⟨⟨Z465,Z4332,(R (R Z7828 u44 44) u108 108),Z465⟩,⟨(R u29 Z1475 29),(R Z5076 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),(R Z5560 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3315 u120 120),Z6278,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4538 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(R (R Z5218 u56 56) u120 120),Z1770,Z1770⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z5694 u56 56) u120 120),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3546,(R (R (R Z6544 u44 44) u98 98) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R (R Z6865 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z4773 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,(R Z5350 u20 20),Z2041,Z2041⟩,⟨Z2984,(R (R Z5853 u56 56) u120 120),Z2984,Z2984⟩⟩,⟨⟨Z289,Z4152,(R (R (R (R Z7690 u44 44) u92 92) u98 98) u108 108),Z289⟩,⟨Z1327,(R Z4848 u8 8),Z1327,Z1327⟩,⟨(R u109 Z2323 109),Z5462,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6102,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z502,Z4383,Z502,Z502⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),Z5593,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,Z6382,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4576 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1824,Z5245,Z1824,Z1824⟩,⟨(R u49 Z2693 49),(R (R Z5721 u56 56) u120 120),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3614,Z6578,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R (R (R Z7130 u44 44) u98 98) u108 108),Z139⟩,⟨Z1140,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R Z5376 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3000,Z5954,Z3000,Z3000⟩⟩,⟨⟨Z320,(R (R Z4239 u56 56) u120 120),(R (R (R Z7748 u44 44) u98 98) u108 108),Z320⟩,⟨Z1368,(R Z4874 u8 8),Z1368,Z1368⟩,⟨(R u45 Z2383 45),Z5498,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,Z6154,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z546 76),Z4428,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1567 29),Z5146,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z5614,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z6426,Z3417,Z3417⟩⟩,⟨⟨Z920,Z4651,Z920,Z920⟩,⟨(R Z1869 u108 108),Z5266,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,Z5744,Z2770,Z2770⟩,⟨Z3668,(R Z6625 u64 64),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,Z6660,(R u65 Z26 65)⟩,⟨Z969,(R (R Z4712 u56 56) u120 120),Z969,Z969⟩,⟨(R Z1945 u46 46),(R (R Z5309 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5783 u56 56) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z3999 u8 8),(R (R Z7370 u44 44) u108 108),(R u76 Z187 76)⟩,⟨(R Z1195 u88 88),(R Z4814 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,(R (R (R Z5412 u20 20) u56 56) u120 120),Z2203,Z2203⟩,⟨Z3037,Z6016,Z3037,Z3037⟩⟩,⟨⟨Z392,(R Z4292 u20 20),(R (R Z7801 u44 44) u108 108),Z392⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5538 u56 56) u120 120),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3293,Z6226,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4498 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5197 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z5661,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R Z6518 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z6772 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4759 u8 8),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1987,(R Z5327 u20 20),Z1987,Z1987⟩,⟨Z2962,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2962,Z2962⟩⟩,⟨⟨Z265,(R Z4039 u8 8),(R (R (R Z7590 u44 44) u98 98) u108 108),Z265⟩,⟨(R u93 Z1287 93),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),(R Z5446 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,Z6070,Z3061,Z3061⟩⟩,⟨⟨Z478,(R Z4340 u103 103),Z478,Z478⟩,⟨(R u93 Z1490 93),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z5568 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6288,Z3319,Z3319⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨Z1799,(R Z5227 u103 103),Z1799,Z1799⟩,⟨Z2668,(R (R Z5702 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3559,(R Z6552 u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R Z6873 u64 64),(R u1 Z102 1)⟩,⟨Z1095,(R Z4777 u8 8),Z1095,Z1095⟩,⟨Z2071,(R Z5357 u20 20),Z2071,Z2071⟩,⟨Z2988,(R (R Z5859 u56 56) u120 120),Z2988,Z2988⟩⟩,⟨⟨Z293,(R (R Z4176 u56 56) u120 120),(R Z7708 u92 92),Z293⟩,⟨Z1332,(R Z4852 u8 8),Z1332,Z1332⟩,⟨(R u109 Z2328 109),(R Z5473 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6118,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z512,(R Z4390 u103 103),Z512,Z512⟩,⟨(R u29 Z1507 29),Z5126,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),Z5598,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3355,Z6392,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,Z5251,Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3619,Z6586,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3882,(R Z7151 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1146 u94 94),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2128 109),(R Z5381 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3011,Z5974,Z3011,Z3011⟩⟩,⟨⟨Z332,Z4248,(R (R (R Z7752 u44 44) u98 98) u108 108),Z332⟩,⟨Z1380,(R (R Z4880 u8 8) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2393 45),(R (R Z5505 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3209 u94 94),(R Z6166 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z551,Z4443,Z551,Z551⟩,⟨(R u93 Z1581 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R Z5627 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z6436,Z3451,Z3451⟩⟩,⟨⟨Z924,Z4663,Z924,Z924⟩,⟨(R u45 Z1879 45),Z5283,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2780,(R (R Z5749 u56 56) u120 120),Z2780,Z2780⟩,⟨Z3682,(R (R Z6632 u44 44) u108 108),Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38154 ok38154)
