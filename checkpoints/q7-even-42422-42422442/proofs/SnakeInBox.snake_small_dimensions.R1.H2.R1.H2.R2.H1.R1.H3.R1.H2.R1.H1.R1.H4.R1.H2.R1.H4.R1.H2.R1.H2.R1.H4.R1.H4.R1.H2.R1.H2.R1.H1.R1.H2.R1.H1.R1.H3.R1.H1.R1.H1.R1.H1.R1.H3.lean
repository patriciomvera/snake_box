import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048269376) (lf 57349) (lf 57349)) (node (lf 35737416605713) (lf 8707836057283482812428) (lf 35737416605713) (lf 35737416605713)) (lf 1827037) (lf 3473695)) (node (node (lf 1006739467) (lf 85221546655756) (lf 1006739467) (lf 1006739467)) (node (lf 106115288719541) (lf 13153894432) (lf 106115288719541) (lf 106115288719541)) (lf 15638241477) (lf 3162467)) (node (node (lf 14161207443) (lf 135250937339940) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 135255500324912) (lf 141300197744825) (lf 141300197744825)) (lf 139104127590605) (lf 7822230214356251344912)) (node (node (lf 98967590576260) (lf 15973179502) (lf 98967590576260) (lf 98967590576260)) (node (lf 130305886871749) (lf 1108019663248195672) (lf 130305886871749) (lf 130305886871749)) (lf 16577872102) (lf 123157516910646))) (node (node (node (lf 1409392645) (lf 7084360466799689891884) (lf 1409392645) (lf 1409392645)) (node (lf 1089971177462849682) (lf 7969822180245194080270) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 6510321741) (lf 3457327)) (node (node (lf 112709673787525) (lf 738675560569667598) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564851) (lf 1098997064119549984) (lf 1564851) (lf 1564851)) (lf 16577798375) (lf 3187075)) (node (node (lf 10671546515) (lf 1269808) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 1108016362565779512) (lf 117111747289221) (lf 117111747289221)) (lf 131957436268774) (lf 100066161770526)) (node (node (lf 1400875) (lf 135255903395950) (lf 1400875) (lf 1400875)) (lf 183625824419854) (lf 2056435) (lf 138552156323916))) (node (node (node (lf 1105927) (lf 7822239241346715402292) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 1108004265119121422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1585320401323098144) (lf 3506497)) (node (node (lf 96216999387271) (lf 882790749048438804) (lf 96216999387271) (lf 96216999387271)) (node (lf 8389107765) (lf 17181212708) (lf 8389107765) (lf 8389107765)) (lf 131957033582820) (lf 94567664025616)) (node (node (lf 14564139145) (lf 891820488761327684) (lf 14564139145) (lf 14564139145)) (node (lf 40136939708425) (lf 134153707094086) (lf 40136939708425) (lf 40136939708425)) (lf 141303419363565) (lf 1835104)) (node (node (lf 130303739076749) (lf 118756383326216) (lf 130303739076749) (lf 130303739076749)) (lf 134704738771141) (lf 3129406) (lf 7379472335485979164702))) (node (node (node (lf 11208417415) (lf 85221278351368) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 16509992980) (lf 101717107859607) (lf 101717107859607)) (lf 1990887) (lf 3391829)) (node (node (lf 26940249612303) (lf 16846340128) (lf 26940249612303) (lf 26940249612303)) (node (lf 516151) (lf 13288128560) (lf 516151) (lf 516151)) (lf 68727060930605) (lf 100065222246416)) (node (node (lf 10551816850382935736334) (lf 1130522267014070342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595131529) (lf 134155988795496) (lf 128106595131529) (lf 128106595131529)) (lf 7852679221) (lf 109962840309806)) (node (node (lf 131403384971431) (lf 8560117989505461846028) (lf 131403384971431) (lf 131403384971431)) (lf 1777753) (lf 3449251) (lf 105564659515436)))) (node (node (node (node (lf 1106053) (lf 112163608428616) (lf 1106053) (lf 1106053)) (node (lf 11215908654132681342992) (lf 82472901722126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1810587) (lf 3244321)) (node (node (lf 11476787339) (lf 882790748511567884) (lf 11476787339) (lf 11476787339)) (node (lf 105565532897460) (lf 13288128544) (lf 105565532897460) (lf 105565532897460)) (lf 15906676901) (lf 3309929)) (node (node (lf 10182981059645083369476) (lf 882796796832153638) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140750441922748) (lf 17181884464) (lf 140750441922748) (lf 140750441922748)) (lf 9298240007368016167084) (lf 8265006115321614434320)) (node (node (lf 1026919682631049348) (lf 2015259) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793800333) (lf 1108019664724590702) (lf 121509793800333) (lf 121509793800333)) (lf 16577773750) (lf 112163071557696))) (node (node (node (lf 4630814725) (lf 8855301941074556616748) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 1107986672932814862) (lf 64325255864341) (lf 64325255864341)) (lf 8389369933) (lf 3244337)) (node (node (lf 918813498284261508) (lf 891797947900542990) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466539) (lf 91270471270436) (lf 1466539) (lf 1466539)) (lf 16040911047) (lf 3416479)) (node (node (lf 12282159239) (lf 882806692436803640) (lf 12282159239) (lf 12282159239)) (node (lf 1026937276696404100) (lf 118760409858116) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 131957436235950) (lf 116558836432926)) (node (node (lf 15772000427) (lf 5534653800828964536328) (lf 15772000427) (lf 15772000427)) (lf 14295916691) (lf 1711436585663037500) (lf 138553498501216))) (node (node (node (lf 4764803079) (lf 9298023803242437673012) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424645268) (lf 882786895388737556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 141302345474265) (lf 3195205)) (node (node (lf 6420178585566483398790) (lf 1130537656821645332) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980123837) (lf 135251070681126) (lf 16980123837) (lf 16980123837)) (lf 131957033566408) (lf 105562780467216)) (node (node (lf 972878684649324680) (lf 972885282054144068) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 57730333745221) (lf 1108004268877217862) (lf 57730333745221) (lf 57730333745221)) (lf 140753663541484) (lf 98967589650476)) (node (node (lf 1062944631225090188) (lf 16509894664) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8117540287063797563540) (lf 141304224686273) (lf 8855220868584682405918))) (node (node (node (lf 1188959098322862084) (lf 891797947497889800) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7010591510958326464662) (lf 7969885235038023893014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315726437) (lf 3490135)) (node (node (lf 26940249612297) (lf 90170355744804) (lf 26940249612297) (lf 26940249612297)) (node (lf 12953575607) (lf 15570108464) (lf 12953575607) (lf 12953575607)) (lf 139104396091627) (lf 131951059927056)) (node (node (lf 999903581552459918) (lf 1130534361642156102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262138234951729288) (lf 16510713964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852433461) (lf 138550143057966)) (node (node (lf 855780147877691534) (lf 7969876222341210996748) (lf 855780147877691534) (lf 855780147877691534)) (lf 794713) (lf 3211529) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 138552156323916) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 9529720846) (lf 1466419) (lf 1466419)) (lf 1826971) (lf 3309861)) (node (node (lf 42334217707533) (lf 972862741059141644) (lf 42334217707533) (lf 42334217707533)) (node (lf 516147) (lf 140750776483872) (lf 516147) (lf 516147)) (lf 1892455) (lf 3375473)) (node (node (lf 12147925125) (lf 16845684774) (lf 12147925125) (lf 12147925125)) (node (lf 46734412161093) (lf 118759604551736) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007367613317292) (lf 9298077826646756917264)) (node (node (lf 1324114369164140550) (lf 2097403) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1062962225558880396) (lf 7852466233) (lf 138551351017536))) (node (node (node (lf 13221568645) (lf 7379508373079091216430) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447589) (lf 1107994369514323982) (lf 103916265447589) (lf 103916265447589)) (lf 14832804045) (lf 3309881)) (node (node (lf 1171471) (lf 1130531059349127182) (lf 1171471) (lf 1171471)) (node (lf 2056363) (lf 9002893903664964468772) (lf 2056363) (lf 2056363)) (lf 15503777959) (lf 3383707)) (node (node (lf 12416376981) (lf 1130522266074546232) (lf 12416376981) (lf 12416376981)) (node (lf 15436677319) (lf 134153572876356) (lf 15436677319) (lf 15436677319)) (lf 62129856946225) (lf 1409068)) (node (node (lf 1417261) (lf 78074452492296) (lf 1417261) (lf 1417261)) (lf 48933972369477) (lf 141304224653533) (lf 98966650126366))) (node (node (node (lf 4765048839) (lf 8855301946572114755638) (lf 4765048839) (lf 4765048839)) (node (lf 11437260579666835947542) (lf 9932505108) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 140752589668568) (lf 3391821)) (node (node (lf 783713206245908614) (lf 1130531059885998102) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1135012671898681516) (lf 134151559610406) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15906726059) (lf 123154966773776)) (node (node (lf 253979) (lf 1098986071620747332) (lf 253979) (lf 253979)) (node (lf 119310502125765) (lf 1108019662040236102) (lf 119310502125765) (lf 119310502125765)) (lf 16577896691) (lf 112161729380396)) (node (node (lf 1433647) (lf 9395503116) (lf 1433647) (lf 1433647)) (lf 9003002018649834291348) (lf 141304157569216) (lf 7084369466302363254814))) (node (node (node (lf 1188989885118226436) (lf 1071931485487063048) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9076653869361651826838) (lf 1108004265655992342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852630117) (lf 3490139)) (node (node (lf 79724123619464) (lf 1130512369127571492) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292319) (lf 2015280) (lf 12819292319) (lf 12819292319)) (lf 139104127639725) (lf 7527046280379342618640)) (node (node (lf 53330676293663) (lf 140750777180230) (lf 53330676293663) (lf 53330676293663)) (node (lf 15772262603) (lf 16510779508) (lf 15772262603) (lf 15772262603)) (lf 139104664461525) (lf 112162266251316)) (node (node (lf 1071961176664227982) (lf 8560181039900245147660) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123709622493385) (lf 3195149) (lf 131953073193006)))) (node (node (node (node (lf 872488965) (lf 7084333445201925619756) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 9529851918) (lf 16308936883) (lf 16308936883)) (lf 2056395) (lf 3309863)) (node (node (lf 95117487743115) (lf 135250333237260) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548467) (lf 2015264) (lf 1548467) (lf 1548467)) (lf 7449927751) (lf 3252619)) (node (node (lf 1237015) (lf 135251071557670) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 16510287928) (lf 117111747322053) (lf 117111747322053)) (lf 7584210991) (lf 1294366)) (node (node (lf 100067236438150) (lf 138005219835992) (lf 100067236438150) (lf 100067236438150)) (lf 7449698375) (lf 206715971371064) (lf 138551887888456))) (node (node (node (lf 11074183301) (lf 8855256906177794457646) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025317) (lf 16509943822) (lf 134702591025317) (lf 134702591025317)) (lf 15034212510) (lf 3375425)) (node (node (lf 81604190059559036492267526) (lf 135250333253646) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362575925) (lf 129753378816036) (lf 4362575925) (lf 4362575925)) (lf 13282160193960349040712) (lf 3506559)) (node (node (lf 14564139159) (lf 1098979474550980664) (lf 14564139159) (lf 14564139159)) (node (lf 15436669062) (lf 118760544075846) (lf 15436669062) (lf 15436669062)) (lf 1657386792662171696) (lf 1572928)) (node (node (lf 59926403915789) (lf 9127198728) (lf 59926403915789) (lf 59926403915789)) (lf 64327135043605) (lf 9445872513900345000124) (lf 112160789856286))) (node (node (node (lf 13355786375) (lf 9298239993616737894484) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 9002893894868871446548) (lf 101717107957911) (lf 101717107957911)) (lf 1892581) (lf 3457359)) (node (node (lf 18143082831885) (lf 2056224) (lf 18143082831885) (lf 18143082831885)) (node (lf 4362592287) (lf 135252278706224) (lf 4362592287) (lf 4362592287)) (lf 62129722712141) (lf 6420178585559972954128)) (node (node (lf 1302559) (lf 13288128539) (lf 1302559) (lf 1302559)) (node (lf 119310502125705) (lf 134154915053656) (lf 119310502125705) (lf 119310502125705)) (lf 16577880243) (lf 138550008840236)) (node (node (lf 61026049777679) (lf 1062926485121531916) (lf 61026049777679) (lf 61026049777679)) (lf 188022394601542) (lf 3162371) (lf 9298077834343338311710))) (node (node (node (lf 9731907717) (lf 140747891343368) (lf 9731907717) (lf 9731907717)) (node (lf 3825655861) (lf 91262686642208) (lf 3825655861) (lf 3825655861)) (lf 7852564517) (lf 3473761)) (node (node (lf 1543675923) (lf 1071946881670430756) (lf 1543675923) (lf 1543675923)) (node (lf 35737953509409) (lf 1071975465952673840) (lf 35737953509409) (lf 35737953509409)) (lf 132507057823917) (lf 6641611572038928285712)) (node (node (lf 1315106069726666756) (lf 15570526312) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 59928551661581) (lf 8781695132953935151192) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980596) (lf 138550545711156)) (node (node (lf 62125695688749) (lf 130851279847436) (lf 62125695688749) (lf 62125695688749)) (lf 761939) (lf 3277077) (lf 105565330604086))))) (node (node (node (node (node (lf 90117) (lf 112163071557696) (lf 90117) (lf 90117)) (node (lf 62126769446957) (lf 9002983962463372509196) (lf 62126769446957) (lf 62126769446957)) (lf 1810643) (lf 3490079)) (node (node (lf 9597722763) (lf 738675560435449868) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 972885277557686304) (lf 12416639157) (lf 12416639157)) (lf 15638241445) (lf 3195235)) (node (node (lf 14161436819) (lf 140748495478820) (lf 14161436819) (lf 14161436819)) (node (lf 141300197728441) (lf 135255903027248) (lf 141300197728441) (lf 141300197728441)) (lf 139104127590573) (lf 9297969740255699828752)) (node (node (lf 125356406571173) (lf 16846274670) (lf 125356406571173) (lf 125356406571173)) (node (lf 112713566560397) (lf 1108016365787005032) (lf 112713566560397) (lf 112713566560397)) (lf 135805928259766) (lf 131953610063926))) (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 8560117990604973473806) (lf 1482805) (lf 1482805)) (lf 8389402717) (lf 3522863)) (node (node (lf 112711552868493) (lf 747682759824424974) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564843) (lf 140751984590880) (lf 1564843) (lf 1564843)) (lf 15638257863) (lf 3219847)) (node (node (lf 12282159251) (lf 2056240) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276964864197) (lf 1108019661100711992) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1080995317913796782) (lf 105563719991326)) (node (node (lf 3154485291) (lf 140753461534830) (lf 3154485291) (lf 3154485291)) (lf 1504262753647902734) (lf 2056427) (lf 131955623329876))) (node (node (node (lf 1006706695) (lf 8855256909476329340980) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 9003056021156922195982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 193520556802080) (lf 3522881)) (node (node (lf 96217938927759) (lf 891797948303196180) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 8560262117887677497380) (lf 8389107757) (lf 8389107757)) (lf 1080992019110461640) (lf 95667175669776)) (node (node (lf 101165137297544) (lf 1130512371275055172) (lf 101165137297544) (lf 101165137297544)) (node (lf 57730333745223) (lf 16510402630) (lf 57730333745223) (lf 57730333745223)) (lf 141303419363561) (lf 1966192)) (node (node (lf 130304812884109) (lf 127552476479496) (lf 130304812884109) (lf 130304812884109)) (lf 119311307415701) (lf 25636487230) (lf 7822194193255813709854))) (node (node (node (lf 13355901063) (lf 828747552714588168) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 1098960780235374614) (lf 135802102669479) (lf 135802102669479)) (lf 1990891) (lf 3424597)) (node (node (lf 18143082815497) (lf 17181138976) (lf 18143082815497) (lf 18143082815497)) (node (lf 4228243487) (lf 1071965570347876400) (lf 4228243487) (lf 4228243487)) (lf 62129722466349) (lf 105562780467216)) (node (node (lf 855771350710796430) (lf 1044943975603830854) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668906121) (lf 16510681192) (lf 128107668906121) (lf 128107668906121)) (lf 68727329415253) (lf 112161863598126)) (node (node (lf 131403384971407) (lf 9002839847275296391180) (lf 131403384971407) (lf 131403384971407)) (lf 6510288981) (lf 3482023) (lf 109962706092076)))) (node (node (node (node (lf 1138821) (lf 116561655005256) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795126800) (lf 1107967981234864142) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1827027) (lf 3178789)) (node (node (lf 13624270987) (lf 891797947766325260) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 972886377069330464) (lf 516157) (lf 516157)) (lf 16443547845) (lf 3342697)) (node (node (lf 12147925139) (lf 891803996086911014) (lf 12147925139) (lf 12147925139)) (node (lf 140750441922744) (lf 107764488110136) (lf 140750441922744) (lf 140750441922744)) (lf 8855504637150434525356) (lf 8855301925681393827856)) (node (node (lf 1368103) (lf 2015387) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 140753999085678) (lf 130305886822541) (lf 130305886822541)) (lf 135805928259766) (lf 116561118134336))) (node (node (node (lf 9463472261) (lf 8855337969871575646252) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 107761669537806) (lf 64324987297813) (lf 64324987297813)) (lf 15101305045) (lf 3309873)) (node (node (lf 918828891648401546) (lf 1130512367651176462) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466523) (lf 11006246948) (lf 1466523) (lf 1466523)) (lf 16040911015) (lf 3441021)) (node (node (lf 100615985488007) (lf 1130511270958104632) (lf 100615985488007) (lf 100615985488007)) (node (lf 1026937276964839556) (lf 127556503011396) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407344877742) (lf 123155906297886)) (node (node (lf 11745452171) (lf 7305541231908302716936) (lf 11745452171) (lf 11745452171)) (lf 16309182611) (lf 1711436585662906428) (lf 138554572243056))) (node (node (node (lf 2617368583) (lf 8855337974269622157364) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 972858889278324756) (lf 1499191) (lf 1499191)) (lf 123709958095064) (lf 3260741)) (node (node (lf 711647915559436422) (lf 882790749182656534) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12685058221) (lf 1107993271613292582) (lf 12685058221) (lf 12685058221)) (lf 7449976939) (lf 109960827043856)) (node (node (lf 118759605059720) (lf 1130522266879852612) (lf 118759605059720) (lf 118759605059720)) (node (lf 48933166948361) (lf 1108013064970371142) (lf 48933166948361) (lf 48933166948361)) (lf 140753663541480) (lf 100067101294636)) (node (node (lf 1062952877763674252) (lf 17180983304) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9003002018649834406036) (lf 141304224555201) (lf 9297942726354516951070))) (node (node (node (lf 9740205138888510980100) (lf 10402988040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 134150485868566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852597349) (lf 3359067)) (node (node (lf 79724190736521) (lf 1130504672546062372) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953575599) (lf 15838576688) (lf 12953575599) (lf 12953575599)) (lf 132507057873101) (lf 138548129792016)) (node (node (lf 8191210140077751713934) (lf 1098987171132375110) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044953874296258696) (lf 134156391448686) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104664576213) (lf 100067638165556)) (node (node (lf 1071961176664260774) (lf 8560172032700990390284) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 729161) (lf 3227913) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 131955623329876) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1071934784021987342) (lf 3691421747) (lf 3691421747)) (lf 1728715) (lf 3326245)) (node (node (lf 81000834017446539126980612) (lf 1062934733606715404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516123) (lf 14496235552) (lf 516123) (lf 516123)) (lf 7449944167) (lf 3408241)) (node (node (lf 14295408773) (lf 1130531060959739942) (lf 14295408773) (lf 14295408773)) (node (lf 11953940561512800755716) (lf 127555697705016) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1957999) (lf 9298113855443775946768)) (node (node (lf 100617059360903) (lf 1044953871208480856) (lf 100617059360903) (lf 100617059360903)) (lf 1062970472097464460) (lf 7047159865) (lf 112163608428616))) (node (node (node (lf 10000375941) (lf 7822230230848925761582) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447573) (lf 118756785979406) (lf 103916265447573) (lf 103916265447573)) (lf 16980353237) (lf 3359035)) (node (node (lf 2080514063) (lf 1071941932995690510) (lf 2080514063) (lf 2080514063)) (node (lf 2056347) (lf 108862657576996) (lf 2056347) (lf 2056347)) (lf 9076870068535266164902) (lf 3408255)) (node (node (lf 14563860629) (lf 1130531062167699512) (lf 14563860629) (lf 14563860629)) (node (lf 13423403142) (lf 16510386244) (lf 13423403142) (lf 13423403142)) (lf 62129856913457) (lf 1425454)) (node (node (lf 26941055082509) (lf 9127067656) (lf 26941055082509) (lf 26941055082509)) (lf 64327403610181) (lf 139104664527037) (lf 100066161770526))) (node (node (node (lf 9597689991) (lf 8855392024062220468288) (lf 9597689991) (lf 9597689991)) (node (lf 11437233557518980268054) (lf 135249862721556) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 140752589652184) (lf 3457357)) (node (node (lf 783713206178758790) (lf 135250333319190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564735) (lf 972878680487821360) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 131951059927056)) (node (node (lf 1302683) (lf 135253084823620) (lf 1302683) (lf 1302683)) (node (lf 128106595147973) (lf 127557845188696) (lf 128106595147973) (lf 128106595147973)) (lf 16443662547) (lf 116559775957036)) (node (node (lf 26941189316623) (lf 972854491231813644) (lf 26941189316623) (lf 26941189316623)) (lf 5973368903) (lf 141304157438144) (lf 9297978755151535980574))) (node (node (node (lf 9731907719) (lf 1071941932593037320) (lf 9731907719) (lf 9731907719)) (node (lf 9076653868811560468630) (lf 1108013061749145622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693637) (lf 3318163)) (node (node (lf 9731948684) (lf 11007123492) (lf 9731948684) (lf 9731948684)) (node (lf 12819226783) (lf 2097200) (lf 12819226783) (lf 12819226783)) (lf 130307900154029) (lf 8264916043329066860560)) (node (node (lf 53330676293649) (lf 140754334302278) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758980235) (lf 17181868148) (lf 13758980235) (lf 13758980235)) (lf 139104664461493) (lf 116560312827956)) (node (node (lf 8781505959233624260750) (lf 118756651761676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101272277) (lf 3244301) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 7379481350381815316524) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1071934784022118414) (lf 12282388627) (lf 12282388627)) (lf 1663131) (lf 3326247)) (node (node (lf 112709673787531) (lf 140747891376140) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548459) (lf 2097184) (lf 1548459) (lf 1548459)) (lf 7449927719) (lf 3375481)) (node (node (lf 30238650327059) (lf 140748629696550) (lf 30238650327059) (lf 30238650327059)) (node (lf 112713432342661) (lf 17181376568) (lf 112713432342661) (lf 112713432342661)) (lf 909359) (lf 94568603549726)) (node (node (lf 126455515504774) (lf 1130534364192292972) (lf 126455515504774) (lf 126455515504774)) (lf 7449665551) (lf 206715166064696) (lf 116561923440716))) (node (node (node (lf 13221666949) (lf 8855301942174068244526) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 8560262105793049591822) (lf 134702591025301) (lf 134702591025301)) (lf 1843297) (lf 3408193)) (node (node (lf 87420906365067) (lf 738675560972320788) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362575917) (lf 130852890460196) (lf 4362575917) (lf 4362575917)) (lf 132506789404873) (lf 3539327)) (node (node (lf 12416360585) (lf 1130537659237564472) (lf 12416360585) (lf 12416360585)) (node (lf 1646665) (lf 127556637229126) (lf 1646665) (lf 1646665)) (lf 1657386792662138928) (lf 1638472)) (node (node (lf 90673421238059478307651620) (lf 135249057415176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 102762974726248130400632900) (lf 9445872513899808129212) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 698134917183275016) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669491) (lf 108861583835156) (lf 135802102669491) (lf 135802102669491)) (lf 1925349) (lf 3490127)) (node (node (lf 26939175854093) (lf 138003205521440) (lf 26939175854093) (lf 26939175854093)) (node (lf 532543) (lf 13153894448) (lf 532543) (lf 532543)) (lf 62129722712109) (lf 9297870661063897497616)) (node (node (lf 18144022421519) (lf 13288824902) (lf 18144022421519) (lf 18144022421519)) (node (lf 128106595147913) (lf 16510550104) (lf 128106595147913) (lf 128106595147913)) (lf 16309182643) (lf 98967723868206)) (node (node (lf 91276186993368266130636814) (lf 135249325850636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 188022394601494) (lf 3195139) (lf 9298113863140357341214))) (node (node (node (lf 13490004101) (lf 698136016963354636) (lf 13490004101) (lf 13490004101)) (node (lf 4362543159) (lf 1071947978161569824) (lf 4362543159) (lf 4362543159)) (lf 6778560549) (lf 3490145)) (node (node (lf 10134659219) (lf 1130534359360454692) (lf 10134659219) (lf 10134659219)) (node (lf 11806208975238779568176) (lf 1098997064119550000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104396091597) (lf 7084333429808762830864)) (node (node (lf 1315106070263537668) (lf 16846225512) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12249052438445024641036) (lf 1108013066178330712) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1135041812513849524) (lf 105565330604086)) (node (node (lf 35737416622097) (lf 134149814779916) (lf 35737416622097) (lf 35737416622097)) (lf 761931) (lf 3162391) (lf 109963377180726))))) (node (node (node (node (node (lf 90119) (lf 116561118134336) (lf 90119) (lf 90119)) (node (lf 62125695672337) (lf 9003056020057410568204) (lf 62125695672337) (lf 62125695672337)) (lf 1810635) (lf 3522847)) (node (node (lf 11476770955) (lf 85221546786828) (lf 11476770955) (lf 11476770955)) (node (lf 12953526455) (lf 1098986069003108384) (lf 12953526455) (lf 12953526455)) (lf 16443613413) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 91269867372582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 140753461166128) (lf 106115624304824) (lf 106115624304824)) (lf 139104127393965) (lf 7527136352371890192400)) (node (node (lf 125355869642884) (lf 16375832692) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 1108019664321937512) (lf 130305886871693) (lf 130305886871693)) (lf 16577872054) (lf 138550679928886))) (node (node (node (lf 4630618117) (lf 9297969755648862617644) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 8781478919489890746382) (lf 31339638464533) (lf 31339638464533)) (lf 6241820749) (lf 3178801)) (node (node (lf 112711552835717) (lf 85221681004558) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564827) (lf 140753058463776) (lf 1564827) (lf 1564827)) (lf 15638257831) (lf 3375485)) (node (node (lf 10671546503) (lf 138003205521456) (lf 10671546503) (lf 10671546503)) (node (lf 954875284611965060) (lf 108864805060676) (lf 954875284611965060) (lf 954875284611965060)) (lf 1080995317913796782) (lf 109961766567966)) (node (node (lf 11745468587) (lf 135256306049140) (lf 11745468587) (lf 11745468587)) (lf 696403) (lf 2072701) (lf 138552693194836))) (node (node (node (lf 1543577607) (lf 9297978767246163886132) (lf 1543577607) (lf 1543577607)) (node (lf 9002839869819446395028) (lf 9003083042754686468110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 193520556769312) (lf 3547567)) (node (node (lf 96217938911371) (lf 10403086356) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953559221) (lf 1108016361223602212) (lf 12953559221) (lf 12953559221)) (lf 128108541542600) (lf 98965710602256)) (node (node (lf 118757323341960) (lf 13154607172) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933166964745) (lf 17181491270) (lf 48933166964745) (lf 48933166964745)) (lf 141303419347177) (lf 2064508)) (node (node (lf 846771849111306380) (lf 129751499767816) (lf 846771849111306380) (lf 846771849111306380)) (lf 134704470204565) (lf 25636487230) (lf 8855211861385427648542))) (node (node (node (lf 13356032135) (lf 1130504670667014152) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669463) (lf 90170020102166) (lf 135802102669463) (lf 135802102669463)) (lf 133056612319460) (lf 3359063)) (node (node (lf 26939175837705) (lf 17181925408) (lf 26939175837705) (lf 26939175837705)) (node (lf 516143) (lf 135253218345008) (lf 516143) (lf 516143)) (lf 68726792233005) (lf 109960827043856)) (node (node (lf 999886538786652302) (lf 1130533262130511942) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 972888033719779464) (lf 17181769832) (lf 972888033719779464) (lf 972888033719779464)) (lf 8389566549) (lf 116559910174766)) (node (node (lf 131404458746023) (lf 7305793435686459179020) (lf 131404458746023) (lf 131404458746023)) (lf 5973385289) (lf 3547567) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (node (lf 91882494649641645491191824) (lf 747675606019473422) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1827019) (lf 3195173)) (node (node (lf 7453250302387237781643) (lf 10403020812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 1044943972181000224) (lf 499763) (lf 499763)) (lf 16443547813) (lf 3195245)) (node (node (lf 14295408787) (lf 1130512369261789222) (lf 14295408787) (lf 14295408787)) (node (lf 140750441906360) (lf 9002893914660080746552) (lf 140750441906360) (lf 140750441906360)) (lf 9298240007368015970476) (lf 8265060158517142978576)) (node (node (lf 1324087980348203014) (lf 2056438) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1062970472097464516) (lf 7852597337) (lf 123158187999296))) (node (node (node (lf 10000343173) (lf 8855355984270085161004) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740197) (lf 108861181181966) (lf 101716973740197) (lf 101716973740197)) (lf 15101305037) (lf 3424567)) (node (node (lf 918828891447050372) (lf 10403037198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 101166076067876) (lf 2056371) (lf 2056371)) (lf 16577781959) (lf 3506557)) (node (node (lf 819742003734659206) (lf 1130512370469748792) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 129755526299716) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 131951999451166)) (node (node (lf 15772016811) (lf 76974940848136) (lf 15772016811) (lf 15772016811)) (lf 133055135768722) (lf 1711436585126035516) (lf 94568603549726))) (node (node (node (lf 2617434119) (lf 7822338320538517733428) (lf 2617434119) (lf 2617434119)) (node (lf 31339772698647) (lf 1098959680723746836) (lf 31339772698647) (lf 31339772698647)) (lf 1153045214564942040) (lf 3293509)) (node (node (lf 783705509597364358) (lf 10403102742) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980091061) (lf 118758396592166) (lf 16980091061) (lf 16980091061)) (lf 16040960235) (lf 112159850332176)) (node (node (lf 118759605043336) (lf 1044942876092203076) (lf 118759605043336) (lf 118759605043336)) (node (lf 57729259970569) (lf 1108016363505303622) (lf 57729259970569) (lf 57729259970569)) (lf 140753663525096) (lf 105564659515436)) (node (node (lf 8707709974640019669132) (lf 1108016359344553992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9002984002601856041108) (lf 141303419248833) (lf 7822230222052832739358))) (node (node (node (lf 1188989884648439812) (lf 16845438984) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653869361651925142) (lf 16510009366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258181) (lf 3391835)) (node (node (lf 79724123619464) (lf 882795697320525860) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575583) (lf 15972810800) (lf 12953575583) (lf 12953575583)) (lf 132507057873069) (lf 6420241635954756255760)) (node (node (lf 35736342749201) (lf 135253219041350) (lf 35736342749201) (lf 35736342749201)) (node (lf 1044953874296242312) (lf 16510730350) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104664576181) (lf 105565196386356)) (node (node (lf 1071952929991475342) (lf 108861046964236) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510288981) (lf 3293449) (lf 105564793733166)))) (node (node (node (node (lf 80273610948740) (lf 138552693194836) (lf 80273610948740) (lf 80273610948740)) (node (lf 12282405043) (lf 90169483231246) (lf 12282405043) (lf 12282405043)) (lf 2056403) (lf 3162407)) (node (node (lf 9887797121270329483274) (lf 1071941932861472780) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11584834534455200006170) (lf 15570108448) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7047274567) (lf 3457393)) (node (node (lf 14295670933) (lf 1071947981182058534) (lf 14295670933) (lf 14295670933)) (node (lf 11953940565910847266820) (lf 130854232637496) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 925807) (lf 8855446040869469945872)) (node (node (lf 127005875364007) (lf 1130533263338471512) (lf 127005875364007) (lf 127005875364007)) (lf 8707854107422429315212) (lf 206715971502168) (lf 116561655005256))) (node (node (node (lf 11074117765) (lf 8855247898978539700270) (lf 11074117765) (lf 11074117765)) (node (lf 134702859493557) (lf 127552879132686) (lf 134702859493557) (lf 134702859493557)) (lf 16980353229) (lf 3522875)) (node (node (lf 3154255887) (lf 1130534357884059662) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150015983770) (lf 118758262374436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1908841) (lf 3441023)) (node (node (lf 12416376969) (lf 1130533261190987832) (lf 12416376969) (lf 12416376969)) (node (lf 126457260597382) (lf 17181474884) (lf 126457260597382) (lf 126457260597382)) (lf 62129722695729) (lf 1474612)) (node (node (lf 59926672416805) (lf 972852292208558088) (lf 59926672416805) (lf 59926672416805)) (lf 48933972254741) (lf 9445872513900345131228) (lf 105563719991326))) (node (node (node (lf 10134560903) (lf 9298113881832055013440) (lf 10134560903) (lf 10134560903)) (node (lf 11437260579666835849238) (lf 101165002326036) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 843877) (lf 3490125)) (node (node (lf 1187857) (lf 10402267168) (lf 1187857) (lf 1187857)) (node (lf 4362592311) (lf 1044936275599491120) (lf 4362592311) (lf 4362592311)) (lf 9224444023324234301610) (lf 138548129792016)) (node (node (lf 1269907) (lf 138005219672132) (lf 1269907) (lf 1269907)) (node (lf 110514274869385) (lf 129756868477016) (lf 110514274869385) (lf 110514274869385)) (lf 16443662515) (lf 123156845821996)) (node (node (lf 61026184060967) (lf 90169349013516) (lf 61026184060967) (lf 61026184060967)) (lf 5973270551) (lf 1157563658807279808) (lf 8855301933377975222302))) (node (node (node (lf 110510650499207) (lf 1098963530357309448) (lf 110510650499207) (lf 110510650499207)) (node (lf 1515577) (lf 1108019658819010582) (lf 1515577) (lf 1515577)) (lf 7315693605) (lf 3375457)) (node (node (lf 9731948680) (lf 1044925283906158628) (lf 9731948680) (lf 9731948680)) (node (lf 864796144030826654) (lf 1044953867785797680) (lf 864796144030826654) (lf 864796144030826654)) (lf 139104396091621) (lf 8855211853688846254096)) (node (node (lf 1297071879269629968) (lf 14496784472) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 128656552321162) (lf 2097398) (lf 128656552321162) (lf 128656552321162)) (lf 139104664330421) (lf 123157382692916)) (node (node (lf 35737416622125) (lf 127552744914956) (lf 35737416622125) (lf 35737416622125)) (lf 14564368585) (lf 3162383) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 7527055302971760164908) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 135249460068366) (lf 16308953267) (lf 16308953267)) (lf 9224371956932425629850) (lf 3457325)) (node (node (lf 112711552835723) (lf 85221680873486) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 1044953867785797664) (lf 1548443) (lf 1548443)) (lf 6912794663) (lf 3424633)) (node (node (lf 3691241495) (lf 138001057775664) (lf 3691241495) (lf 3691241495)) (node (lf 125908377215173) (lf 1108004267937693752) (lf 125908377215173) (lf 125908377215173)) (lf 132507192090799) (lf 95668115193886)) (node (node (lf 126456052375686) (lf 1099009161364930670) (lf 126456052375686) (lf 126456052375686)) (lf 183625824419910) (lf 1693417238545760312) (lf 123158993305676))) (node (node (node (lf 13221798021) (lf 7822320302841473335342) (lf 13221798021) (lf 13221798021)) (node (lf 134702322458773) (lf 8781623034677966864398) (lf 134702322458773) (lf 134702322458773)) (lf 53332555800609) (lf 3440961)) (node (node (lf 96216999387275) (lf 1130493676355878932) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389140541) (lf 134151425392676) (lf 8389140541) (lf 8389140541)) (lf 132506789388489) (lf 86871082516496)) (node (node (lf 14563844233) (lf 138005219573816) (lf 14563844233) (lf 14563844233)) (node (lf 48933166964805) (lf 129755660517446) (lf 48933166964805) (lf 48933166964805)) (lf 1657386792527921200) (lf 1671244)) (node (node (lf 130303739125901) (lf 107761266884616) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726248130400632852) (lf 9335178535360133824700) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 85221278220296) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 127553281785876) (lf 105015777091751) (lf 105015777091751)) (lf 1990885) (lf 3539279)) (node (node (lf 18143082831881) (lf 138004279394336) (lf 18143082831881) (lf 18143082831881)) (node (lf 4228309039) (lf 1071964470836232240) (lf 4228309039) (lf 4228309039)) (lf 68726792478797) (lf 94567664025616)) (node (node (lf 10551816850933027127318) (lf 16845946950) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 128107668906181) (lf 129757942218856) (lf 128107668906181) (lf 128107668906181)) (lf 9224480056519836713138) (lf 100067235512366)) (node (node (lf 91277957943850287122169870) (lf 101164465455116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 188022394503190) (lf 3219847) (lf 95669054717996))) (node (node (node (lf 13490069641) (lf 698139315498287116) (lf 13490069641) (lf 13490069641)) (node (lf 4362543157) (lf 393248) (lf 4362543157) (lf 4362543157)) (lf 15906709733) (lf 3514795)) (node (node (lf 12013707411) (lf 1098968479434702884) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 135254426452016) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104396091565) (lf 8855220860888101011472)) (node (node (lf 99517413499013) (lf 15838961772) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124504285601153036) (lf 8781713147352444665944) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1103514964915290292) (lf 112162400469046)) (node (node (lf 62126769446959) (lf 16509927436) (lf 62126769446959) (lf 62126769446959)) (lf 680011) (lf 3359007) (lf 123157516910646))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131954281152576) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 62126769446929) (lf 1153052355886694412) (lf 62126769446929) (lf 62126769446929)) (lf 2056413) (lf 3211553)) (node (node (lf 13624254603) (lf 828747552983023628) (lf 13624254603) (lf 13624254603)) (node (lf 12953526453) (lf 140750642249760) (lf 12953526453) (lf 12953526453)) (lf 15906676933) (lf 3211625)) (node (node (lf 1220629) (lf 1130504672680280102) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 135256305729584) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9298240007368016167116) (lf 7822284257551779889168)) (node (node (lf 125356406513796) (lf 16846323828) (lf 125356406513796) (lf 125356406513796)) (node (lf 130306960629957) (lf 140753999036520) (lf 130306960629957) (lf 130306960629957)) (lf 135805928259766) (lf 109964048269376))) (node (node (node (lf 4630683653) (lf 8855256905078282829868) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 9002839848374808018958) (lf 64325255864357) (lf 64325255864357)) (lf 8389369941) (lf 3211569)) (node (node (lf 774698310208405636) (lf 882790748645785614) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2056383) (lf 140753461166112) (lf 2056383) (lf 2056383)) (lf 16577847527) (lf 3391869)) (node (node (lf 12282224791) (lf 138004279394352) (lf 12282224791) (lf 12282224791)) (node (lf 1026932878649892996) (lf 1107994373138202692) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 131957436268718) (lf 112160789856286)) (node (node (lf 11611234443) (lf 138005220065396) (lf 11611234443) (lf 11611234443)) (lf 16309199059) (lf 1711436585663037532) (lf 131956428636256))) (node (node (node (lf 2617319431) (lf 7822284277342989189172) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 1108019658282139662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 141302345490649) (lf 3178821)) (node (node (lf 96217938911367) (lf 16845537300) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953559213) (lf 11140464678) (lf 12953559213) (lf 12953559213)) (lf 131957033582792) (lf 100065222246416)) (node (node (lf 118759605059732) (lf 16845930564) (lf 118759605059732) (lf 118759605059732)) (node (lf 57729259986953) (lf 8560262136579375169606) (lf 57729259986953) (lf 57729259986953)) (lf 132507124990184) (lf 95669054717996)) (node (node (lf 1062952877763674276) (lf 134149546344456) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9003002018649834406084) (lf 141304224686305) (lf 6715398556030482104350))) (node (node (node (lf 1122313) (lf 882790748243132424) (lf 1122313) (lf 1122313)) (node (lf 135801968320663) (lf 135249996939286) (lf 135801968320663) (lf 135801968320663)) (lf 1876069) (lf 3424599)) (node (node (lf 26940249612301) (lf 747687708499165220) (lf 26940249612301) (lf 26940249612301)) (node (lf 516127) (lf 14496235568) (lf 516127) (lf 516127)) (lf 110016382146554406048989228) (lf 116557896908816)) (node (node (lf 999903581552459926) (lf 1071965573368102982) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044945627757707400) (lf 130857722298476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389566517) (lf 131953073193006)) (node (node (lf 131403384938639) (lf 107761535320076) (lf 131403384938639) (lf 131403384938639)) (lf 729173) (lf 3178761) (lf 131952938975276)))) (node (node (node (node (lf 1138823) (lf 116561923440716) (lf 1138823) (lf 1138823)) (node (lf 11216124835161333678096) (lf 78068547059726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 2056415) (lf 3227941)) (node (node (lf 1155085) (lf 16845471756) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 1098987168514752544) (lf 499755) (lf 499755)) (lf 15369543845) (lf 3285391)) (node (node (lf 117110136283283) (lf 11141341222) (lf 117110136283283) (lf 117110136283283)) (node (lf 1613893) (lf 108863999754296) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140) (lf 8855355968876922372112)) (node (node (lf 1324114368627269638) (lf 2097307) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 990904631520952460) (lf 7852597305) (lf 131954281152576))) (node (node (node (lf 11074084997) (lf 9298077842039919706156) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025331) (lf 7969885230639977381902) (lf 134702591025331) (lf 134702591025331)) (lf 16980386013) (lf 3178809)) (node (node (lf 918828891648401540) (lf 16845488142) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400987) (lf 107763145932836) (lf 1400987) (lf 1400987)) (lf 16577781927) (lf 3359103)) (node (node (lf 10134659209) (lf 16845832248) (lf 10134659209) (lf 10134659209)) (node (lf 598087) (lf 130855037943876) (lf 598087) (lf 598087)) (lf 62129856946281) (lf 138549069316126)) (node (node (lf 1053937981860438154) (lf 7969624018563054534664) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1744981) (lf 141304224719085) (lf 95668115193886))) (node (node (node (lf 4764917767) (lf 8855392017465150701620) (lf 4764917767) (lf 4764917767)) (node (lf 11437260579666835947558) (lf 90169885884436) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 140752589668572) (lf 3342661)) (node (node (lf 783713206245908618) (lf 16845553686) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091053) (lf 130853024677926) (lf 16980091053) (lf 16980091053)) (lf 15906726091) (lf 116557896908816)) (node (node (lf 1269787) (lf 1071964473856475204) (lf 1269787) (lf 1269787)) (node (lf 57730333745161) (lf 1153052359779008582) (lf 57730333745161) (lf 57730333745161)) (lf 1990771) (lf 109962706092076)) (node (node (lf 1062952877763625100) (lf 78074720927756) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9003002017000365523092) (lf 141304157569248) (lf 9297969747952281223198))) (node (node (node (lf 1188989885118226438) (lf 1044920334828765192) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 9076626847213796245654) (lf 8560262110191096102934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047258149) (lf 3473755)) (node (node (lf 79724123619464) (lf 891802896575283236) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292335) (lf 16375513136) (lf 12819292335) (lf 12819292335)) (lf 139104127639757) (lf 7084324422609508073488)) (node (node (lf 53328528793617) (lf 138005219688518) (lf 53328528793617) (lf 53328528793617)) (node (lf 630859) (lf 17181818990) (lf 630859) (lf 630859)) (lf 134706483601589) (lf 109963242962996)) (node (node (lf 1071961176664260750) (lf 7969885229540465754124) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510288969) (lf 3326217) (lf 109962840309806)))) (node (node (node (node (lf 1089541) (lf 138554572243056) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 91268994875406) (lf 12148170899) (lf 12148170899)) (lf 1728667) (lf 3211559)) (node (node (lf 9887797121270329483268) (lf 1098963530625744908) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564861) (lf 16375513120) (lf 1564861) (lf 1564861)) (lf 7047274535) (lf 3482023)) (node (node (lf 954862087049461892) (lf 1098969578946330662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11953940565911115702276) (lf 134152767569976) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7584210991) (lf 9298239956233342550032)) (node (node (lf 127005338427527) (lf 1130537661385048152) (lf 127005338427527) (lf 127005338427527)) (lf 1062970472097415308) (lf 206715971502136) (lf 131954818023496))) (node (node (node (lf 13221601413) (lf 9297969756748374245422) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 130851414065166) (lf 101716973625493) (lf 101716973625493)) (lf 15101321375) (lf 3350935)) (node (node (lf 3154370575) (lf 1098963530759962638) (lf 3154370575) (lf 3154370575)) (node (lf 1548349) (lf 127554355527716) (lf 1548349) (lf 1548349)) (lf 7584161865) (lf 3473791)) (node (node (lf 14563860617) (lf 1130534360702631992) (lf 14563860617) (lf 14563860617)) (node (lf 126457260597382) (lf 1108016363371085892) (lf 126457260597382) (lf 126457260597382)) (lf 1657386792662171752) (lf 1490998)) (node (node (lf 59926672416781) (lf 90169080578056) (lf 59926672416781) (lf 59926672416781)) (lf 64327403610133) (lf 9445872513900345131196) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 9298113886230101524552) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 107762072190996) (lf 101717107957927) (lf 101717107957927)) (lf 1594336947366314084) (lf 3359055)) (node (node (lf 9346855575561) (lf 138001997414432) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592303) (lf 1098979471933243440) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 86871082516496)) (node (node (lf 1269899) (lf 140750642962500) (lf 1269899) (lf 1269899)) (node (lf 128107668906183) (lf 130856380121176) (lf 128107668906183) (lf 128107668906183)) (lf 16577880275) (lf 131952938975276)) (node (node (lf 61026184060943) (lf 9395634188) (lf 61026184060943) (lf 61026184060943)) (lf 5570617367) (lf 141303352131776) (lf 9298023791147809767454))) (node (node (node (lf 13490004103) (lf 135250333204488) (lf 13490004103) (lf 13490004103)) (node (lf 35737953558581) (lf 11006148640) (lf 35737953558581) (lf 35737953558581)) (lf 7852564549) (lf 3408225)) (node (node (lf 9731932296) (lf 1062939682415673380) (lf 9731932296) (lf 9731932296)) (node (lf 1581121) (lf 1062968266563715120) (lf 1581121) (lf 1581121)) (lf 132507057823949) (lf 9297933711458680799248)) (node (node (lf 1351717) (lf 16846094424) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8707908156658962727000) (lf 1679437) (lf 1679437)) (lf 1135041812513980628) (lf 131953475846196)) (node (node (lf 26941189365777) (lf 129751768203276) (lf 26941189365777) (lf 26941189365777)) (lf 15101272265) (lf 3195157) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 8855220876281263800364) (lf 4630585349) (lf 4630585349)) (node (lf 16308920467) (lf 101164599672846) (lf 16308920467) (lf 16308920467)) (lf 6510321749) (lf 3359023)) (node (node (lf 95117487743109) (lf 137998239006734) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056381) (lf 1071975465952673824) (lf 2056381) (lf 2056381)) (lf 16040927463) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 138001997414448) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 1108013064030847032) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058031) (lf 98966650126366)) (node (node (lf 1035927981531652230) (lf 135255903027227) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 183623408467982) (lf 2072827) (lf 131955086458956))) (node (node (node (lf 7231862348606289805445) (lf 7379517383576880857140) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936804533563976614036) (lf 9002983963562884136974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 193520556802136) (lf 3473729)) (node (node (lf 87420906365063) (lf 1130504671472320532) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094074925) (lf 16510124068) (lf 4094074925) (lf 4094074925)) (lf 1080992019110461640) (lf 1179664)) (node (node (lf 14564139157) (lf 140749837656120) (lf 14564139157) (lf 14564139157)) (node (lf 57729259987013) (lf 130855172161606) (lf 57729259987013) (lf 57729259987013)) (lf 132507192107241) (lf 1736788)) (node (node (lf 130304812884133) (lf 108860778528776) (lf 130304812884133) (lf 130304812884133)) (lf 119311307530437) (lf 3129454) (lf 7084324430306089467934))) (node (node (node (lf 13355835527) (lf 738675560167014408) (lf 13355835527) (lf 13355835527)) (node (lf 135802505339063) (lf 134150351650836) (lf 135802505339063) (lf 135802505339063)) (lf 1925351) (lf 3375445)) (node (node (lf 26939175854089) (lf 138004682096672) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309023) (lf 135253084110896) (lf 4228309023) (lf 4228309023)) (lf 68727060930637) (lf 95667175669776)) (node (node (lf 10551816850933027127310) (lf 972886381565771846) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 119310502109321) (lf 130857453863016) (lf 119310502109321) (lf 119310502109321)) (lf 2007157) (lf 105564793733166)) (node (node (lf 96218744414351) (lf 7969822179145682452492) (lf 96218744414351) (lf 96218744414351)) (lf 188021991850006) (lf 3350935) (lf 98967589650476))) (node (node (node (lf 900799099506311300) (lf 698140415009931276) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1405158271937331252) (lf 130849266073632) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 16443580645) (lf 3539297)) (node (node (lf 12013723795) (lf 1130537657895387172) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238779502624) (lf 1099005860212703280) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 132507057627309) (lf 9297942718657935556624)) (node (node (lf 125906229502117) (lf 16846258284) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 1108016364713263192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1135041811574325428) (lf 116560447045686)) (node (node (lf 62125695688721) (lf 8560262104693537964044) (lf 62125695688721) (lf 62125695688721)) (lf 1558296054108602394) (lf 3440927) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p22661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abc1e18481194f0d741944c55849a3154037452595662ae455a8ca7155a149455484a5033a32b61318abe8a4b2ad45598abf19462aac6538aad04ca128424e804900de17b429286730c32063c0ea8abb1957150c5604ca983a6063a653c0490b2201bc55f8abd0bda12842a88ca58ce618646528aa90b0e099c6514ca5893a0644125858699470f545324525893a17a42f686a30ce61a0c30c818f03a214922a7c6a10bce01ba292c58708c6153c292845709962aea2c5c1d10736162c55d4ca18496327e2c28abe993b002424583c10651326e0a08c9987aa2ad25e7c40d0719136619f84b90a5a14bc55d8bcf0c2e1a8c34186490626136455f8457094e153c2c04bcf8322063c1258abf03a2129c5e78c9788c6148a2c5c4a70b163256231852a992729dc0748aaa992307540c74c8f88c615da646c47707660c52645c355188532260328c02990f0ed418a4c8580862852641c48b07823112640c6730bd931fe256827180b20cda137c26f054209c263ec47f09892fae24b804d0321092602f8334848b092414c8244904b01945f54821904a21241618820904b0af415c82bb104930ae01a81808aff0b64615457b88560fc422545118afe11742bd450d8a22116c2864c7b885e171c227461d8d2e187242ac5670ad2215263cc5d108a1290e2478188947f13342914a278106029a510c551091615e2501c42f0ba1096e12f825b0569278e177826893c328fc51049df9406277c4f189e09447116c2914a219442288c2c68a26947f290c2c9858f147d290e51d85911485281631b868a94072814501858f13fd28162c985911409278e2c689e298eb31d45b08b530b222c4a63bc023037205e263acc7516b2163c5884c758b26163458b4c6598ca273c0738a1898e7020c0664c718b3e174a2c4c5510af916162c284610b1131be5758aed0a5e2ba2636c2eb17f519165778ae90b1a2b9a229c42b085a0caa228c4530802114231ac6bb052a191431a4c6b84a21a7e35a862d8d3e18b2634c4590a45319e21b844a98cb038406c89d698c7020c0544c6182ae02a262fc3a70ab9317604180ca95b32b645804b81834e0052591c2eb06092c76591858f0b1a2c72591cb230b262e0262dc2150569316614e82af0389315e255846498ab0644629c5290bcd314608083ac8e2712ac381c05703351c0638987030aca1c02389c5670ad21c4a627c06b0c1b183435185e88c531a643144c4d8972063c29486848c4b1a8431246af8d5e1ac432f4c4b8022004c0654c49834a07a2464c93b044a2322623c5670aca1fd2331c69f0cc531161af8c4380620ca22abc4650b42155c20e4c4186ba12fa61fc49f09811a7616b82fa8bc3178434e4c3d81c603a44eb4c3b83d2149261cc2c10b5130de24f84be8aa716842a9841c986b274406d8a10986715d42dc40af86de10841bd40ab8156002c0574bb185e22ec2615cc2b088130c62188319071d30be0a882e3016e057a616c2c309ca16b2615c2ff0cf619f4320416782a6059a349c42909be1a4a614c6670bfd16ee21a85ba96df14545b74c278b3e16e42dd8551090a11922eec02f061b123411c818686170c3414b830a8bb7001c2ee85da97ef018c5fb4c258886170c611cb9b0ce92b6657e859315b130862408322983f11bc0bc4c1d81ca038c53e4c1b88fe130260cc4ad0aa209942c34c17843a0ad260ac4310725304e58c8b630b262d6a45ac03d002922ce45a88b308393046247803d064d303e339864c981b1a8c3064c0b8aa2161a604c4a30669184e07e82b48bbf177c309408d82ae0232603c0910ead300604580ca8c0b12a425881ea8bcb181422185e50cfd17f660085fc975b144c0f746018bc6180232ccbad0cb130162668520980712c419a4c018d6219d25ffc10d022600525fec4630af12fee0d281ee97f310c41e44bf7895a0ce25f4cbe908851a3e25883388be71a642f9465785920c22325c6b10cad17e6325868f0bf12fd62a8857697e710b41c74bf1885e0b345f7c59f0b752fb6351864897d712c40ce46658d6219922f1c5e30cb12fa6353867697cf199435886a48cd319f433446678bc2199a5f2c64d0ce618425f1c2c7178d2f8632486a30d0d2f7e0a9815701952f762b382c10b552f6e266850897b31a4429c4bd7834a07aa5eac4a1097d132622c8582898f131c22c84c897a71184231852097a3116422d8520979f129c2c146918d5e1ac434846958bc61a525e6cb9b0d492f2e28a85be97930b1c1824b95850e2e525e3c1a503952f162cf82cf0a0a16f25e1c05300fe002c0654bb585aa2ed25e0c32100292efe0318334977b08545ddc1a505960ad25dcc6a70c752ede16581ca976b084c1284bb3822a05325d8c153024e059a5cfc48b065114a635086148a4f149c22f852881a302cc5cf40cf819e003c0684baf8d760bec321c5e50c85188e2f28622975b1a5c35b4bab8b86077435b86218d2e18825d4c5170b852e9e28a85c28c3f077434886b10c3d2e9607d801482d3054c0b446938a7216b434986a78d521a9a5d1c63917431ac42fe4b9f82a2145417385c302be2e7635c86038cfa180a5cdc6b10d5d2e6614c826a972f0fec1d04b95858a0c12340c4570d0a1a843404b9385fe2e4635786b10c7127e64fb89d70a6227e25c7c15105b205725c6c1fd0a3214ea1b8c3710719) (q (ReplayFast.packedGroup 6 0xce2479cab511e604fc5564c8f804a125c2f686730c32328c6474261808e01145548a6504c2209262ac497195123ce2388ab5136e04cc5328a7701d223cc6518045092212c462a8aa89947017c19c4c9b88da124c29984b8991f32a450a447188ce2aa455989b7004a0d1c23880490bda19cc30c8c8e993312bc65c4467956e119c5564589804a14b429a85330b122ae255bc0250b1e2af455f8a058aa2275625785808ff717bc50284b88d1b28142f746338d42179c238462f98a601a22fbc4a306760cd213fc06304fd01be21883ca804b009455b806f09460cec19845f582822ad22a7c0df00d101c6351868c80df2acc0128ab700de01c455a8345067a26dc557854f1925158635085f480e3050403844cb836e11cc1bc84ca80e32aac55b89b7009232bc0388491094a127c5548abb03aa063c30a86a10bce29dc074806880e326dc55b802506760d0403844998c4a082a22ac01301a501be559806f156e153c012833b156e2ad419e807180e22aba037c06f15650a56240829480df12644db813700dd04260db8379012501be55f8455155201445568aab14ca01bc30a86a10c5e093424c89b7027a293c0848aaf19062af41148560821312644db813d156e128422a8aa900a22ab4532806f0c2e1a8c2fb8a4f004e03e40848cbd13a9042653280f9155a0ebc0848229196d1266012833b156e0d0455784810ff5115655f8ab7094a009419d8cc6852b0f0c653420d8d6218cc14a4025956e00941068c9900be285402c89b700ca2aa40208aab19462ad406f80010bd217b455f86a30ce6192430c8ca908aa126c24c8abb155e32ac64d4ca386ae327e25183309933018c02c8065136e010402f8a1515522ab4532824d19322aaa64dc4a31945326606f81d30002314c0c6420d804a2adc559820d1932015464d8a6499332adc64c802488e311c40004c99993204a464f4c999566332455489b7041a01045328cb319322aca659ccaf00da04fc5278caf0bd217b435186730c92186455f84a11966092c6058587157a1174262835d19862aba664c20d08cf2afc1318584841b119c02b805500ee2aa45568a65049a08324eacabd0b1708a41dc810888cf2acc020846700c2016c0948aa9136e285455f849d14ee037400085ed0ce618642c5818e88cf26dc5598a6508ce2acc5568a65008226dc4ea8aa900ba23ce5328a1514ee056c4798aab01ea0be436b86e305da058a661c47707720c5265ec47f0aa215f42bb8587042a0b3411f446782962ab40208caf08ce2aa40368c5300dd275624e8c5488cf017465e406f849a32ca012cab700de26dc1e8806f136e2adc012846719920d8c661854f155a2ad453b80d51556039c07089d5142a020c6664cc3956633246618a649993035453b807f005633244ea4ccd957e16440658abd024e302a664c0e71555009603789b7156e00941e8c4a306b60cd21e6c3cd08060f42012cab700de26dc012846788ce2aca658c47f0a8630fa233cc9b026a2992012c02508ce1fec1b08aaf08e62ae45608abf0a8a19323fdc54f09890096556802514ca1afc03e8ccc8dcb11fc326c4a1098100965568ab302320094554824d1986083653b8aad15560be43fd8cc51001009655986e513aa2ab46618ca5155e0094252819b03a2131c262852d08fa2ae41bc83130c9a19cc3158aab036e32c410646e595662ab43728aa900a212746648a6514ee33341b18ab50b222afc5608abd094211fc260852d0a862aac55d82f9199f07540c7820f0c4b189430a4ccd826e2ad455f8591094231f455e4ccb853607a2664cabf09420f5455a8363198f131422e8580998b0ba4134829906091b96252819d0dca29941338abe8dcb12940ce819b05de1b94661c36319311b9653b811911e61b940758a1502c6056c3db4ca5894a324e1b080708bf71a842fd406f992601ba0c8c24d0321139e01b8ca48997132c2734cc1898e32fe2408364997b285406e8a76997711f401b8353194b0e2c193438987120e0c20e4ca3890232ea132c265194511c60748a7680df2adc238806e947f155415a44718a9e11c22c4cc051575136e29f8a3e88e311c4233858888e32ae42398aaf08e2128c26d4471956611c42a7c4a1157d11c60248ab908e62abc2388abd08ce153c55a8001157e154465285ec8a9f019c1ae83c1065200dc07b86ca8413128c1a9807189021312037cab70412153c251847d0b110006037800100e132ee1a984be9973098c0ce4ca1803e0c52646c53f1809153e55b8209156601246468aa90a9e323e6508cb28a9f01242a78614991b11f425285898b121302341cc8f0a0d18c62a885af0aed16262a28ac084132adc22b82088933007c18a8c8d076a126455e823b149d14960d682b489b70d4c19a4499803e0c5464683af157a11fc2c4445789460ce213fc4a306ae0cd2104cab9156e2acc0248525195e01ac2f686730c32327c1258cb3155208246568aac84132adc0248caf00d617b43398619193e092c6598aa9094a082424c8abb1582150c5e884c08413012455b8caf00d617b43398619193e092c6598aa90c5618c42f486a30d062afc55b84a50496066c0e88aab196a2af4658827f041e082426d8456996f2af465ac5510b011586658827e88af158422b4ca78076329a659c49d032132c617c8a76995f005c00f801b149e) (ReplayFast.packedGroup 6 0x34d65e685aa9a671664698c5e10d6918de31b86b89a5f18d42e24d2d85d60c22695c3eb169134a617581ee9a4f0cbc1f283a507b1349617085c09a47102c1e34d2181861a8268fc0c303dd188e311865c94df13943d546698cd21ae251dca3b153a056c5374d1d86ea107268dc1c50352141a68cc3cb078e345e01d8a649a2b0ba414283069a27120c688c02f0309153e021854e974b016c5d24c4f804603946274d0f99020002686c0fd0441342e04180f688ab016c22a812c9a1300740728c4f19ed307660e80009a0f017c3894d058906130234cc05d0d31340e01a818499d3123c6744d018c1a05ea673c03919cd33fe0d880f5015515562aa822099fb00cc08b4cfb8072123411e818699f300dc1924cf788de008a67ac48f007a0caa679c2e9172933c624a8347003a33be23787fa99db118c22d857c99d711bc24985331992008a2f6c019008617b21a8c351180533a601e83288ff71fec0354ab588da0ffa329c03b15690ffe18a8313084a0e941be865307fd324624d8c9099cf120c672c237030d30260318c0899c711ec1894ce1842a09b266fc06b18a6063a1abc4a306ae131266ec4a50989336e017807e97c30c4c5f084b88047008c0d9817899b312340c34cd7842a0bbc1364cd588b20cd2669c2cb178d33460518390999b120c0c24cc9981a1a1c25c4cc78816112a25fc49f097d32f6247818699730b1c1828cb78546072a659c48f03093216017818086b701641ad807e87a301641e84397808e32121c8c391080a0e5a64bc4ff0a8d067e0f384ab033d1a660f386988ab30eac2ac8104823f03e408f44d1850a0c120dec1bd09a2325a657c215047d32b6257819a835b06b42324cab820a0052654c3c50655329e22f8506992f02140d74c8f85da0c22643c49f191931de23e84c098bf121c1954c5585d60c1a620c4a9067130ce21583c8983310b41c64c0b852e09ca5f5c031179312041934bc5894213125dec2ed02c52ed62508cc6897f150c25f4b8f80ae01fa560c4a119252afe10d8104957b10b41c78abb881a112a55cc327064a122c1e545db886e0592010c0f9004202042ed4ab5878a2e7a559c37301192abe47788f10839130e23e853f09852ab6554846d004e1a1c5f683148097012c62a4aab892e063a554c46d097129962438326949f1a8c26346b18a86131a354cbd30d151a8e2e6830a8d4310dc0b446998956066a2bfc1710afd1a1624b86848c2b129c30a469780863152265c53109951a3e0238ca88cfb167c619467b890231020afc15102bd19c613b8bb482c305440b0415d82a20572337c3490d1d19b633e866c8cb719f433d46558cfa196a31bc67d0ca917be31b85ee8ca71a5c32945d98d521762328c6a90ca119ae358866a8c131a6430445f18d4617c2003c6a1000d0ffe33783fe8cd719ac1ff466d8ce20ffa2ecc66d07fd001e2ec80068c37118c28445bd89520cc22ddc5a118bd16e623a8c768b6f167c2dd45b585d62f22082c155020915762d0855c89b305c45c744d58b461352233c59f0b710d662cf85b6866f167c2da416582a605920b5c15302d5058e0a9816284cf167c2de4261895a2efa0c8c435178900960128ab3032201442338aa8839f048400a4025827e073c02a8025156a0d641994025839e00942c9858d155a2afc60c8abc839f04fc133805714ca073c0278ab309620cd40128337155a04fc53281cf009e2acc1ac84d8839f0cdc13041c983920a6c0e74589820e051a19bc13f04ce285455f426794ca2aa40268191004a125c09f833706760d54557846d04ce2aac3428beb1576186c25486370b11099e5328aa9009a06445278ab504962afc2568266866f01340c8813f00b20cda527c04d149d2ade1ac8a7780b20cca130ca4f04c11a3e013868e949f04fc0c885f5157d26de02c871389520cd22fac35918fd139e266850684cb121c273420f85de2ef20f2c629041d078602b8713095607840f285f483232acc0128191156a164c1328aac832326dc0c84a1580ae32624dbc13d027d23ce1b983928beb067412bc2570569064655981910bea099655f82650b0917d609f85f503211a2e25385808b131a2c2c4468583aa14cc6264649811603320c8c19104c113662c98ab483232ab40128ab3027e064419f8aaf190623ca0c8c13f032204dc53241919566293c556819115522adc5564191804a125409f81910b1e2afc30b861b157a1a8c31b8c830c921a2c557846d004e136418a8ab9075e11c456045898b1212e22fdc5fb0d09198635486608d1f11b4643426184c22ad2319cc51083918c6032868e8c2b325c2c04191892e06422f6c0d700d504fe09f8aaa88e312143184267804a16346058abc84c317b4012413f936e04fc2388a7704c200941a78c8f1552099c319861484cf009424b8a1504ce0ce2647ccad1049321600d806c94ef009409f85ed8b262ab2133c4b109522aa46488aba827f26dc55a82670676321409f8a4f003611c413085ed14ed19ce03183328bdb03a403485ed0ce6186419b8a15804a019402f8aa918aa2852642c9b7004a099c1a68aaf067611c455a8aad190a0cde19b84ad157d32160128c9d11e7163c55e4267936e11c44798a4f194e299453b80e900022afc256826719463212133c4ad191e2aa41338824994f2afc00d804500da12b46478aa900ca))) (q (ReplayFast.packedGroup 6 0x11c44d1891b0a9f133462b44bf92da25c4238896a88d3098c2c141b7809201b2084c47d09890016002892080d318340344005800a25f2011c04500d1001614e82af039637cc002846910d50016446800501ca06dc0338df3053a0abc0e580231be225e401e8535004a33dc3078629041607446fc8dee8047106c204839301ca06dc033829d055e072c01140938c2201c66408c1c804703dc3784005836e01c46f98017053a0abc0e582ab021205dc23a84bf000a01246278341128a261401d8247118a08ac3a44005897e127c07281b700ce005c14e82af0396001419d86c101e2341c2a7854312e1001623a80230c22320430785f301ca06dc62785ed000a024c6f888ad12b60d4c683454f88120a7413384750046184460781b7002e0abc0e5896b0a9e106c204867b072a25041bc83170aca20ba2a7c96b02ee0a7420482ab082e257c1a589410076091c46183cb04560edc41144bf88ea008c30785f301ca06dc00b854f01260014627833b08fe12fc4c7462592b60d144ba454f88ea005c6f8854f06760d4c627804912b5153e1bb8475004618446408c21078225d460e854f068a22b4683895a821306dc14e82af039605540ab8025116a102420d8395021116e60ab815303ce034a234c41b081200c40178395112604266f8875080e30abc152862503de07446f9829d0396055c0a981090c56005c234853100e2216c018802f1112224c4418473041605e4265cc0d0c4d01c629881b70416189c0388c0d099616e43fd803d0062217a3fdc867005e23b2234c41b0812225443981b711ed042615782a50c4a07ac0f781d11be6005c084889308d211d40bc860f0c521fec105853113011fee15782a51bbe07ba084c2af054a18940f581ef1be60a740e5841b02aa10240ab8153116a0e54084862b81aa032a084c15702aa22d40e880170212207429887fb111606dc105862b190201a2445c8890682222a3fdc53102ae055445a806b0bd217ac5f6862911dd04260ab8155116a00143fd80010bd217ac5f685f10c5223d444a8109129d23d629888ef841606dc44484731be20c4a3fdc0490676222c47787fb12cd222e19d87fb111523be29881b70416189c03884cb12821fee258824888d3005c20d84110812105c449888311f203942988469041618ac6408c1d00d20cec0248249155d11a624884b1094a23bc47a804908d20d1c3fd468d8d1a01aa6f7c0ed0d81189614e82af03961894449873091ef00c41ca88f7129d189614e82af0396106c0aa840902ae22d41ca8625103b253c6f788948c4b102420d815702aa22d41ca829d055e072c44681b7128a0de428d881c8937075424d8047041618940c74def836e23de1bc8750912723dc6f7889291ef06cc0db88f6916722cc0eb81d3122922ce20d84110812105c45181d5116537e60ab815301a5337e0ab815301a62f7c0e880d519bd37de629806a9beb0b6417e4df19be222326f9c15502ae0052664ccc9183d37c61bc89449bdf06d44414ddf81aa2f7a33ec433059a19f227bc1731bbd13ae27584f708c937b60d581ee86fb10841be44e989ea13a423245738ada15cc2324deb9a4a308c2204dd5834602d46ea4de988c211642be445786da115c1b24de785e2049c0b14dd583ee0b946ea412b85e204ac0b14de582be378e2fe84409bc31b246efc16f0e45377659589c306822cea6d9c4cf06e907c61738db283db07c415181ec985b10846aa8c2c9bb7023c0774dd982b60f6a6b4c3a50cd534c62e08d3104fa35a26c8c3a51b21375e5c885c090af159c2b488569af3084c6bc4dbd885e36f26eac51b1755374e17581ea9ba3366c3524dcf88462f726e6c02d00fd372e16485cb061136d61738db49b930b1414383069b8f01740cc4dc584c2300c1354dc385ce170a6e0c4890309188e0ee8623074136fe1758b949b7b172c5f74dbb885216b26dcc23b0af118d610986350b8136de2cc8d310b8136d608e85c51b672e740b04bad81622eb20c1c489030536c620f83ed087d36be0c1848d0912099a6d6c287061536ae2148c2c86fb0dbc1be4da987ce15942cc4da7874a0f9c1ed4da58326278a6d1c4f909da11926d0c07901ed367e16d85c089a30ba42684d9d8cd20f6a357c3a507ce0ef435785c09b372e6c6ccc2e70b81355e1678d568b1304642c44d97885a112a6c7c09f1b1d36565cd8d9385ce2e9a6bfcd7f0f31364621285c10d660dbc2ec4d8f813200526c6c6a5173617026c5c2150485362605185051ac1361e20683929b0b0e3c6c1c487065136063528b9b1a49359e16f8d250d6a18b46b34d7f8aca1e526bec0a301ed35ee0c5824e9af30b7c08e816104a218b42ff4d57885e355a6bbc48b064d35d62b384290b5535ce1d481049aaf171c6ab4d718b8e11426b7c0b702c135b60e28489030d1aae35585aa9ad70b1c696469f8d3e093a6b4c5690b31359e08e82509acb01cc0694d6386de0e826b0cabb0725357e08a82429abb017400a4d5b8a2e2f626acc05301a5355e27e8bee9aab1ab46a9c65b087d354627f8d4f8146072a6a6c42717b92f665ec85c28c0318041d04d4b886e2ec2697c2131a5d34861798d209a930fa42224d4785ce17045ce815e9a8b12b41984d4386de34ea6a0c4d706f934fe3598d3d8d4e2f7269dc5c30cb20e8269cc4270aca16aa69bc51b0ecd) (q (ReplayFast.packedGroup 6 0x142c115848512a10ffe5f6814f829e0ffa20dc5df183d105e3748417124203544ad841b1301160e0048bde883712544be8533083621e463080ab002e00dc01a81b111da11bc664441b811e053c00f8c9b0d0e2fb41cc8ab4882f1ba43db89210836160c4b384930a66105c64d887f9a1e1a2220bc97d02aa055c4a08037002a105c0208cee8b07023c4be814f02ae012403585e919022fb460686890b0621fc1ff894f11020e2c60f81b101590ffe23683ff062521fe047814f006e00d44a788f908da338c1ffc36f07fd160e4be85331936160c43d8037006a063a43dc87902ae02b40e08024883725f40aa8157002e007c00e8881082e0e6c6ae887e882f106c2088409082e055c557887b128122060ab894f10f623e243fc157114e21ec45047b78f6e248243dc38b038202b23dbc7b70dd22604023897d02ae14cc64886850932186423681b1190201ac00b80ad10f30e2c4a247b78dd225f4482890b122a14cc2c1886f11cd1ba600286e90f6e030441147b78dd2019c3db468f88da0c4a24ec49d0d1d148e26685410a451ba6033887881031b740fc86e8800f22b4466888d121e000400c808103a6001a43cc0f1104521de48781d3115921be01a886e8bdb11f42f64875814e002462e487392c60d044a6486f891207040c24869915a0e6c4c046ed82a613dc3764867801200ac0024007800e179a2b0c2af053a055c05480ab006a071a11bc02b00fd06360aa815700ca005208dc41b0812055c05580a7006e0e3205cc2370795001e2b08529031a02e408d800690c70fdc198486181aa033a42fc00901a520be44981b911d11bb60a9882f02a61bb242ec92113023244487485b823a234a3dbc15301ee033a31fc7ef016e1eda30ec61d0c7d20be35e81710da1208e38486be8997054c36b82af054a07bc36f80b71159082e67b84cb041512660ea849919212076134824d0fd51fee038886e8e131c2400287fb110a038c06c886100a622923fdc0e901ce038442d805310f51c2600288d51102036c072889d00a62172376cde10e1118ae376862b067e0d244af46ed928225341a189488c57258c19e89928bdb151426044bf8c56238a022c2af054a1bb2002c00502aa055c022802f002901164468921055e0a740e2802503661cc2002c2af054a055c0a985ed12b600144c0804503d6034c1cd88ac808b01144bc84a5000a0abc152819b097e07ba385cc99131500160028045190e25e237dc47d0a7e30da2f6c04512f200142f68545131d17b62f684b118ee00122fbc1c50a1917b6435888d0df617dc2f6462f808e18bc64845ed924217b437d8005190e0064487804700d6179c2948c9113011bee02289788ddf0e6c45146ed83d637e2346c019003e2222337c4a5098118ae17c893e8be717cc31486ef03f21c2a314c1f503fa1bd22f9c6ed0be61bf2313cbfd0a111846221860f9b2a19d22f9c2030df511c600e8019110501c6434833f10cd0116435804500e20cec1a3871312b501c6022815502ae01c445a835190d60d344a24071808a2484435834f069a0d1c2f6894512ea22344c0802512b614cc0d98cf70c1e18a410581d506a2243a022c88d096a05540ab8071116a0114049c3670e75011620d840902ae055403888b5071e0014244886b0032011404984cd0a0e30742f48bed0c2225144c78cc30b5e2612049c92110d601c40ab8155116a26044a285330c5501c6490886b01260092022c92110d614b42f6888d008a01c42388583004911c620d84110812105c5578d0919d6011c021896712161a64454418f9282160c47640718bda05540ab88b5128a00644ad8495009217ca022c18f12ea2484435888d0126009425a8005124221ac44686270a9614b42f6801902aa055c45a862b129e124c03884b908d6254433788cb008a008c2f38529192211c4484467b88c6143a238c00502ae055445a895308e20fd4601466f82aa0a941558153027204b46e283f508e2254a315c62b00e301c4344462b9552124419c4627812600640aa8157099a15042548c1d0bd22fb44818489116a18442328957198626142a8898a8c2305540ab8015007223122f9c68d155117b6072888c8b07012467844bf81ee2f7a0cfc0510d09063e4908005055e055414e8157031e067c42d8867090e22d40e2885f19d621cc266858d10ea21e42d785410a11067e49083e1000a0abc0aa829d02ae164c2c684bf116a07142f68583112e24e447e8d0919d6011c021899d122e22dc131819e8bdb22644808d0919d6011c02189a1123216e445c458382ae055445a85ed08e2226c4818d0919d6011c2c145ed82ae055445a85ed1136024c48145ed82ae055445a85af0bda14b42a085f30c22307444646118926320434484b908de00922f9c89511f2024e0498cf68bdb05540ab8bc10a1912fe2048417125225444ab84bf12a5063e1f08005061e164c2c6818f0812105c431887510f221dc25fc48508e215442d78db90791063e490858d0b26007c2f985ed0c8e2fb42948687193612fc554818f0c4e06dc308896a8c4f0ce425484ad1341063e023818f03fe01aa25fc58d061e0f8420484170922125424b84bf078e0ce4308c96d140a242a25fc005067212fa2f9c01f08da17a45f683e7062917b600f866f0bda307444345ed983a21f4098806d008a21fa2c1c4850aa2) (ReplayFast.packedGroup 6 0x67237dcc3514f91bbe10c82b48ddb117426446578596195a374c16702d2016c0664697806e0caa347c05703311a3618c838c835f02240d746898166057a342c17d03911a0e18c83f50799195e0e3822d845a0ad231fc64305f918a632182fe8c4b0bc415a44d58352135230bc11d02b917a6209838c8bcf137c6dd417f859605fc2efc1a5038d147628e851f08c916e61a281b68a7f10bc6c4452385ca2ea2040c1fb0c5101c604089788047008c0384397869e0e5a279c43b0dd9136e0148ce28997129c29144c38906061a25fc2ed0d4101d6245807488e300f4659441b859236f220bc36117d50ffe01e8a42878b10842214387886e0fcc2264381859a04542ba824286a30fa408e83db09b20fe46f1431385460a5c0e3429183fa1a7212ac5c90cad094e220823d984617020f2c3f905b636742e041c1824e0bc413441bf83d607bc0418d5c831f0af469c418d8a0a16da0a7cc71132104fe1c083870839042612a829104a503c60238aaa812712240df818480eb00ec654406d82aa055c0324045890a1a0a011c347069a2502010c05b0259006602d80d2802f11b41a48684800f001c435801700e6008200bc023000a219c4be8109002e0cec00c8c60804701dc00b4019871601140124017802e001438482a500ae0abc02981e900d9005e433801912fa055c053810904ca06c400b8df30082016402b8025008a18ac24f8022808b055c05381b118c20ddc0218944802f25f44338265002e01fa021c47b0089005e4338c6112fa055c05384f30362005c020805700a6053c01140198086006402c802190ce37ca00cc00710d6006403a897d00420014132873b0103256c19f89448043256c02988ad00ea006449082a500ae0abc02981e900aa01040a9863f12fa0cfc4a2890f119a121c622826500960f0c44686170042231200cc01912f101d600c80f100860d7c433897912fa0abc152807501260424002805700a607a4040410982ae0422040c97d02ae0204084c1c1014d0206002870900a601b603686de80eb0abc1528109000a1c244908c5900ea015c029808103d21b7a084c33b0126055c0548377014e06c44a2846d004a0116014804481e3001c43580f1000a01d441140f192fa00ac00b809380ea37ca036c8771241019e01580148087001c4354019800e00641b1886a80330064263402392fa055c05381c1004a2514011818f0c15008e014847b02f10066003897d055e0a94155853f0032129425081eb00460014435805300aa09cc02188b31241010e0a987af10b61faa011c97d000e008c004801700e621aa011c00510d600ac6f94019821225f200bc157014e13fc054400792fa05540ab80670086005c003833b012600642528023027e099400a870900ba01b2011c33b098500664be8043000e0cec37d8007012618944be80070126260415782a503d60cec0218067027e099414a80050e1201040c680f100b6217430c8c810046006400d887c8047008c466418d82a6033c456839b12b501b607884ca800f01b4003895a829f0abc1528c3a800f005c6f98007008625f465d8017031a248415782a50082017c0f4814f0946136a0a7c3ff128a217400f8df6800f005c490806d000a1c24020895b031a018c02f800680db005c021815500da006400d814f0d1a11c443e829519ce22444438313022e08f40f243138086053c0368019003621f43468295112211c46738887078a07962c88896829f01b400e802510de25f2036c06d1242005c0a7886902aa055c6ae414f80920abc152815303d6053c06780d506a1053e4568417121d01b6021849f083501161898be502f1005e490800900860abc1528045094a16e4036897d0086024c022814f0012055c0a98bdf01a603540e885df0a8a14b400b89710092179c03584bf03ca17aa2f3c0090e15177e2528c7712f916e60218045094a106e646897c808b106c049897d0086321c004890b122a0114377441b812625f4021814f190e062c00b8009008a22b420bc0470316037c1a8c06b0bce063e294885c829f00240028037027f25141a0895a8127010c251897d0bda263a036c1ef0335010e033897d0dd2010c19d826506a225e2032c0350029010e4bc86e900ce25f40ab8043002e007c00e813e8087024c374804300ca053c0c6803712890196020806500d9010e0498043031e0104036c05f124201b4487418f8086053e48780471242125c66f806d915a037c6fb86968087024c0c7841701aa01940a78689190201b45ef8042882f01942dc892107ff037c456418f81260634374803510fe0194033897d000217a45f68c0d07fe053c2dc802519fe307a0a7c98119362482021c0431159024e374806712fa105c0a78017003e007400d818f0716024a0c7c157015a070447688bb090e099419583c306d504fe43c80ad038204fa0a7c06712fa055c0c7814f01aa02a405383ff03620704327841b027d053e0c7808f12fa055c4ad804900d617a45f68c0d07fe02b40d88c1f029e21ea1ffc3770d1d063e4be84cd0012177c0c7837701420ffc5f6868f8d1e21e22efc035006e002404781b1013e0ffc5f68c0d183e053c47643ff87fe17a403643ff82ae054c02480470086242c45481e70191063e01a8033006e023c05580d5031e17a4000418f92fa30341ff88c1031e23b4296846f02f6)))) (q (q (ReplayFast.packedGroup 6 0xea615c83a8992b10ec2eb818c93470b9c0b048a5850a268a445c11511491bee63286fa8b7300742dc42df85be325242ec10d11151576211885c870f10ac1c3421f843e1572711c2af000e135c14e81ca9a5f0b846974dc580c63712698c2db1a612f060aa8bc09c430904329823e9c3f37ac3c24e1d858616aa70dc29704d91f4669287d09c33003c00480ac9c2f021415a4e1588421cf2709c48b065538461e08242935b272406e8a3881b7154406f80db1359383e17a82b49c1b003c00480a69b7700dc193469787161a5a508cdbb1421382e16682669c1308f4221487f8596071c43f81ca9c0f0fd41b54e0585b63092701c91b18c5380604482b49bff108c3cc410f801a085c08789388adf08642b74dfd869a2ca2312c1530c49240627e89508daf1b5c3da47ad857a240236bc7ad0dad37ee67483908f270fbc3c9476187de1d82258c4b109d5371e6e38cad19c137e61f7873a9bef06d40d989f69be30eac43e4def88fe120c1204de389020ca267fc421083e1e6a2b9c2cd0ae6099a53ecc3d19fe29f26f0c43507190eb610b83ac8cf7117433d43ad855a08641d64ddf814200526dec4891a2136ee53e80df136516ee21184210f4115be2b785ba8d971e1c0b986ca9b730b2c1214da58ade0f2a6cec73902e21c626c4c423083e1e92433c03310cd361e59c8b53068e27026bdc78902e21c9a6aec48706451a5e243869693a30aec15e875881af284406b89d09a1304ec09a8caa81af035c4d94d0380b2336a0aecde302b908c6017888c845b08c41164cff93a203944d94cf785520a6c1234cf1842e042c0824cef80b601744664cb389ee1b240b886bc8f5b08043d64ca9995232ca65ec05901e929ee0eb81d314f532ce3f68cbd0fc132a66598ca899d7118422c857699c712f41954cdf8dae1ed40fd87ae99870b6422185fd02bd32f60fb86e299770b646f2487d921621f2654cca90dbd32ce10081fb0fb932a60fa86dc91332e6c5d081a505de226264cc0110012045a64ac11d02c12ebe16d8baf0b8131ae238818318560e42511cc3f093e288a629cbcd0b590e5e0788c53072d00866358020991b163c5b24c3d987a26b407389b8990300ac631491580162452639c00b0012032a635c0130022032260ec0b5183901860cc868f00c2050a584c58516111e363c6816d0e5531865d78d2498b314546a142dd83460b720f9c1f30441313e17085c4986b138461a4c3b857a16b261bc4ad0aad21ae206886a986b159c2d44c1d8a36358a607c4611929300e5ed84cd18d1139e5e884e6831b0b3c0c64bfd859e0ad25fcc013002203325f5c321007d2f961678bdf8a0a25ac0c8455d875615725e0c5a1043e0ad25ddc013001a02a25d6cba1173622625d4c2b915552e761fd8d3a95ef00ac0544ab5843609b2557c2c706112aae16d83a894ff13ec19b41f397a607ca31ac29b12a506861708279042605446cc8d470c6a1ad405881a10c5a35ec0f44a7989461192521c29904d928161768254875309f417e43a787520e9c11042dd85ba145c69749a3824e33124d0c2e118d63492313c4850c4d230e6f38127118607024cec19303d1264e10d82b4931f06945e3898b838e00d42614985805e061a4c0c47f098211842bc497d890607224bcc2d505f9226617388988c2f0b7c30b497588b215e24b8c03d197925b623f857892d7072c0e38967806a33624b1c9030bad257e01a8033047d256e175825492af0b6c5d341bb857606ea4a9c1ef03d6017462e4951859a15d42198266929f24e4017823e929b15dc4a4c461098125161628b229283120c23f8244927f0c645fc4939847e242c0c245258b461492494c45f0a11248648c806103d11bbe2d086ee923700cc01a8244923307bc0f489178956067248ac009019915464dc8a1901ae275a264c551099215da334c66907b10bfe15d82fe921f242c681823e921708fc24682428c4b08543124909858634e2482c6b90b891a261738688920710d427d826692030b6c17f41dd85ca145c0ee48fd874a0f9c08e83da91f30bb45ca48c3918609b247bc415080e0f2247ac5d717dd23be25d854691db014c02b81e891d304a46d248e785ba2ea2472c32b19ea00dc0e248e3859605f445d430785da0c1a46ac0b31a8d234e19f89be916f0b9c45b48cd842a09a2465ca79141e076453f48c598e6058a461c4af00ba066a1d6c3ad0839226e1738d25023a226a460c2e50b8104263168108917700ac0e248b7834a07a45eb80b10a2622dc0af48b983de07a42558057033914be57c8af50a5e2bda45bcb9d1b8508461088246916b0bcc5dd417f89f205fa459c21701f608fa456c2bd0b5522a663888e4914f13fc0e448a58aea1a0a0edc18b0162076a2dbc4fb0b6d228e01b83c89143014c02d8144913b04e40b3463f8c7e1aea44dcb9d02b922666e18bad02bd225e05881ee912b238c472820e912310046c341cf824a073a446c05300fd222e0908d7291130cbc1cf48878abe135c2d44883829a051c02a807e9103055410b8bba90d3031c434487f82fa318a43ec57704851a36218868c90f70c641c84879848a11c41e64877899a071a435c3730dd121a6062801490cf042c00a485d88521e7242dc217002917a621883190bd20f1a385c1eb0e1607ba411c1ab03e51fae01b836c8f6f06b415a470b80ba) (q (ReplayFast.packedGroup 6 0xecc52545df89fa177a46ec5cf0611234e2e4867c91a32ee46fa48c785b6231a40ec2c51039231e15c8dd7155522c61508314915f0a84182489f80fa053240ec2150502090a407c6770d4e3532404cc23087d1fae1098d668e230a8c182447585d631220bcc47502f11b8617981688da30d3446945378d2a14da340c2f302cd0c5e1dc831684bb00ac3f5425784ba095a285c45908be142a335c33b08fa2f52327c5751abd18be16184e1084616b22f7cd4b0b090ed625b87ba87670ed452483b314990ed61db83b51509158e1e48d770795137660880a308e112e6215844a88d736743a0431586160c1416485ce852b13346348506833f00a418a401f885e1c4200dc01b12ee007c66d8971052a24bc11c89870b1a067a14ac593033f2634250897a8037006c0cf897a8037006c00f8971053e0ab41ae82951c21067e00d892f1c92269c00f401b803e336c00d84af1319006e4c6801f12e208e400f8cdb094e1284256801b124625744c3891112f6260c235819e893326542c98934891f0d5453b448d894225ba1bcc0471899007e00f895d036f39344c640398b460ac415385210a4e12ac0f4401f928e00e4241837908e6007c01381070da2006c2468e4b075e23dc18a864f0bde06dc4368363178a2632246c1070b461684203859f082a0f3c4c38563077219ac40a84df08ca12ec409403986f2007c08386d10036101c2cf8415007212341e7897b092a261c1dc8815101e137c556403992f612541bc801f003616842cf89230a6a00e21bcc01f0da2006c2d185a10b3e25fc24485070a5a123c4bd849500732ab41d783b90aee261a00fc8c719f6105420384dd078e0ebc01c86d10036261c23b849912f6120c67384c30d0225fc25c8379111e248c09e886d0092007c650864f0bde01ac06a80df1c0622ba25cc5a30b42167c40483f108ca264425d85ce8933231c67d8415080e13741e386d112460ebc24c897f092a33ec4c38477003614d425c868717da328409e886c89bb231c67d86d1065a006c2cf89870c5e137444786e106ce35fa370ccfb130e167c34086e112fd1a0624185a30b3e123c28344dd99f6261c23b86d1003621bc4bf892309ba120c67385630b4616844c88999097611922b1c59f1afd1376196859f12f60d9c24a85351016203440484b90ac61374340462f8c5e231a370c3790cd720442b2880e8c5f04ec67d8987125e04f42c88976893333ec4c385a30b3e122428380b9125e123c2c7897a891f15144c8446992321a3a1ccc3990cd50ace2d084af08d102e601c8ce480370cec05c801b182220744368341128d006e24780b905660cec3688cdb19d2129424f8499078621b446389111306248c46c801b01d218ba368c419080e0e3c437838c89332574436834512ed123e4bd82b301720606436834712b902e605c8971005e130c159816b929625ea05cc18100e60acc05c894b186e0a9c0c0805300ae103c02a816b0b420a7c2cf82ad091e050409e8483060a090c2bb83f318e21b444b986e1113d02e60c080571222014c457881d0302336c039830f054e014c02b840f00aa0ab4467839b1306127c247849901712076159895c8dc3168c2d088dd0906119424f839b11bd12660b58275049a09a437080b30f6502e614f82ad0172050409e892b1906090a05cc2b30676101c20a8943125a33a42ee80b8891f0a9c15881e9081e05ac4588927122623440e9848f050e23740ad8cde891f234448982a7055a20744994181853e0ab40c08c91091e25c20c0c33b005e01fc4aa801305660a7c1568c37027a050424c8d8f121e060224cc02f06760acc20c82b100fe255461b8141027a04dc4a580d50b46168414f82a7080e167c156808d071e02f44cb8dc7129e242c0d881cb08ca141c296897b12462444723849f0932260a4aac02f055a105400a895519230cec017807f05660ac414f8c3708e230446a884c712ee25741a1897a986f251c4bb833d12b9265e158829f0302061c24481ca92ab04dc09e8104891f320c72842b3932e255420784070b461064159848f186e26324aac5a1192225524cbc997069a0cec53b886c9ca304f40a08242932f25ec2418a788b0f168425685869277265c49d858d1261393e2d089d49c9b1684648c4ad0b01012e491804b1922260c4ae8d07115d29e62d185a114f1265e2c9858f132d392e2d0859f0aed39262c78986934f123c2d0859f134d38467088ce8934f0f042bb4999853e0a9c2cf8961860a174246dc8db12ed24b64988343125924f649e858f134d236e1a489468da332cc3c686d08e2f1c5c4cc48d791ae0d0c46d494b92ba0cfc4a3494392860cfc1a1894a928725841a489429c8f2444028895c9c8b16842c04e3388b2160266dc5a30b42123c23247178b2624f2388c2c91c6505e60da81788e1f015c66d44e58e221c5c272870e8e23138c2708710989b125c626490585ca30bc28d86031209390e16d842304a5390628b8c2492f309ec4bc4e3f886e0bb40b349678472259a58bc025162e29561158a549c7b0b6c6eb87ac9c770a5c14c8261191209a271cc4431c6f308c6cc42379c1a08da71ac0a303911fa627187e89c67172c2334e3184060bfa6afc2150506357a717c2c709a119e634a86789c5b0b242e485b69c5710ec2eb4e299a662302713c27d175d3896280857104cd) (ReplayFast.packedGroup 6 0x28c45345df8b3e2ff22d1c3f318f1161e10989a08aa3146c553454f87ee319a272c8cb09c914a61fb84508a1f09ec5d74509859e177a272ca0d1426075450744db87e610ac63344cf884605c4266c2bd04fa23445ee44cb897210ac69144b1884622b20c0c3ed0301129e3538dce83b3108c22041d783b2075c56344998a3602dc6da44978196035a249c42d1ac109a614b8268891b128c65140db8aa2036c4d880e5139d11ee27286f10dea137c37b4473800e135c417446f90d207ba236c00f001202a2158c00f00120ac2234c2150506090a20cc32f1a55105621b816a880f0bcc3504197832e07b21f1c2f30186058a1d7c2b91c4d0de60fa869c8567023c6a042b1886e073c05f8164854f1794344429387c60a4a14ac1a517f607a45e3854f0389094e1668466849b2e84617422985b6094a105c07b00ee00520e8c08300662e920dbc4711b7a0e420d9c4a717de1334613419f80be0cca0ccc4cd095211920c0c41f088105ae216844e81e3048c0948c4c810f00dc34b832b0087122c1334039899e021c1ba4029805203c401c80430e7605ac339816b054e0ab41348587131905ae1568181096a05ac64182a7026e09a42c2893c8087066402180290072067c15382ad00ae04dc023419f81e232240c0404381e232240218181033300a42cf880d132200e414f82a7060a31c440082db07e6202c6c6818e80872644014803901e21cec25a8c8902d600c44cc829f054e0c14638804303ce151c1f98d8280870a9c1568043026e393c136404b80620c92023ccad04da066201cc03901e200a42d089d50e2d00e6078804b007203c4014801b0096167c4c8829f054e0ab438b893b033e011c4b0419f8ca608fc51040478a5a011c2c98976808f1c5c00d893111d624744328907125611bc1bc8497008e005c23981d1126e132c24c404b81e200a439d81b30096235c13088e0809700a407881b3025e0a9c14f8305033e012c49782f90b262492025c01b055a0a7c11f82a7080e167c20a87f90fe609ac0bd804a833f0a7c00d82ad005208fc1538305036e067c3f941b784f624ba0d9c2a7053e0c1420782ad04d2059c46c81b3125e244412688ce8367103c20387f90f6605c422587fc833f012c2d084070b3e10542bc851109160f220bdc51114420f22078c97b0052264400d85a10b3e05ec4b689990a8a03c4012892f044e261a078c01b05620a7c0e380f10fbd05ee2d185a1053e0ab46f78a7908ca12943f7848c8097006c02588eb11fe08a445e404b9192089c11588be8087015c15882a708d100e6436834f12ed00a649189910b42103c15384070b3e10540148043006200e42438d830276050422583cb0af22e5463840398052010c025805900ae244415882a700a607a401c80f10fba24340e988aa809700a402180310832101c1568415026a04ec03f81050282012c62683928097101c20a8ab8808700a401c81b70086012c4bd81810fc5012e00d80f104ca00940d9888e808726440db80290086012c078c9a712fd012e196801b12f60094436801d183e182c29482b3008e012a021c0390036168c2d0859f090e0994284850f0a5a1504258897b004a21b44478983122203940ea820a8073006c158829f038a09944a14029836e25ec47889910036168c2cf8025128e00a423d80391306124c299804301e2326c236868706ee2fb4606850f033e05ec24283af10ae261a078c8db128d010e00d8025128e00a40d88c1f181a1a1c46d8c9a8073251c00d80250b3e150401c886d069a010c0d8850d18060ddc0e884db0c8e14a40784043869a150400d80250052167c0218c1f06ee182c14a852903a203c607882b2807300e400d82b108320a7c203859f071e17da01cc8fb007200ac15684150106342247dc053007123c64a3897f11f623c424b82b3931a0acc48848fb836e25ea478c8f111b7236c1a6814110d923c600d802508e714d42398029036a33220dbc1b7056626320dbc1b7132223c43f7c01b05620a7c15384c70a8615140f581c71246244448688fb03aa0cbc3f748fb803623ec0da899a921b0cbc3f148f1921a006c47882b1053e0a9c263891f0a8615140f58969038e25940ea81b50fb9257e17781a5042a083c44081571c46257c00a8cef1339314e154829b047d082e0d9820a989b026c6ef454f8912153a036c06d000909660a6825902891e766bd879c98930a3417e4c378506335a611c20105fd2f86178812705063382332c0c31bcd0e666118d4885270e9420f843f0cea2e6c33285c10b7e0f641498398978b159421386ae97730bcc68f48cb8162232a58dc3e9087d2bce0ff82e51ab50a06174828095d70b947204aad85d62f5a53dc3ed1bd5232e53d88ca95572024692428185023382542cc231b6129362118a4b97ba0fa46aa4a43948613420dcc1b903662baa524c2e50a3602d469d49a7803600940da892292870ac44a14997850a1a8a4cac0a3071d25ce00d81c492df2c6c17c8af283c30b1c0f0495d850a16d24aac2a1172911b6236802917c11b8606186e09297314c6e147fb85b238c2011c0230ff5250e00d81c690e72cd45a2833f16c9078623a81e10b691fee43987fa926b006c158829f038d24ce15e85e6925b085449c4927868e26f2489c32f0739242e03e80f491ef10fc69e867686b30b3c27e835891bf))) (q (ReplayFast.packedGroup 6 0x2fa6061892107c52f8e2898a16979f20245d5cd2511821d723e3c8c10f8d2e96460875e83b30af416d87fd03b10b861b782e111ad2e8e6c7891e959f14d45b44a7f85de316a537c0bd01820052032c01b00c918de15e872e86fb364c31b837c92cf10846a943598b920b241ac84fd0396259c0e34a379a66349250cc3ef087d285e40485be930b138c5374961854609520ebc96103ae28640ea8a1692c32bb456781d3146d206601d8a7e854f05bc153458b85ca258217ec17105f9009e013858a8103206406a8080923f0b3c4c2447786aa247a18bc477062d158606a8560845b16d40d282eb1c460b1c1164657926a195a237c2f308dd257e165895e972302c44324b8d92021dc25b3c2cf09fa099a597c0b71bc92bae2108762958f10843934ab988421e2217fc2d703ea0bfa559c9570ecd250e2108942955f09ec6928b9106f30aec1bc4a218c860a42414cd8f01e5170e172851b1012170a40cc8291076081440c482983fe07dc4144081840e0204100881e93a32cfc5af833f165d20864e88a21104101960d2806495532414361487790ee14aa471c02f005a314c4714a5588422baa18fc431063e0f2243bc1a910ed089e1138a5480cb064c032806d056916c62c78b7089e316c42788d1c8ac3001c38484d70ac1019610e819500c91f6e2b487da845b08b40e2497d88fa25f2553c401179d2a0e154810517011a261b58365090230fa026c6890e31005e026801694ff299432982669317262c0e54a79834a0b1c6b68be2947f116465348bb834a23b403f802f1175237e46f8aa107722a0a44bcc6f112e2d742998b66912f14c429a8b5e8c27055430945259a36072223ac2eb058e31b423a889717a62f442928c56912f0bac0d2891918da004444b4489839612240e24a2185821e42509c34f069226f24cec99d1549191e3238442941b081c5064977887625da506c1fb0ecd15ce21a85728f2b0fbc1f687948f330fbc3cc49d592d6099a1d4cba30751273e2118790934f107c3c5499d867e2a424cdc1fb0e6526660188a64924f00c401d814490ab249c04e801490930dac1b284810655134e269808b06e9211e42a88490aca211a4c8c22108c2067211ec2db0479249e4c8801486d3130c4b88368877b15941de46d19bba1b444938b24932725c466c83c693232e04559498d9912341c5eb467f8cfe190c1d449878a0615f24c2c4fd178d260e10d85de8bf717ec554497f9a4a09e4699497b85c602dc4b048d1859213420dfc513037d229e18c83f106c921ee43d868d114e383446849798322142416784fb178e00d40528cd892ef175c54d496d8a32358a44bcbd30441057e44b815e8213042435a461b88ba186a4b4c055025922061fb8d9686f70c441bd46938b42305a30fc0b10232176a2cdc4b70b3514e628b84df03fe1a4c29c828f0516187a052c2f302a613fc16581a502fe334c3778935014a1474440846e8c83081c320492f925e3072470c8e10b55259621182a691bb0bac46e48c3842a230a203c2f3080e059c090886880cb368c03249618a36350a4a3cd811a7118061b78c2f016e146c300493d884624f24a1c51b1c09188e28a8e0485fb07f431141d98c7219d435282fd03b21644258493d97d236aa49dcd25172225e249bc1a505de083c45b86ef126a06546d147ad8cea0f12320c6410f5924c625b8b8c86370c6c22b414987ea0522033c083028a2284033492f8bc61adc460492b817e02ec00a492585e621a40b1412b817e04aa491c42317d22f7248fc05919aa322a48ec5cd08a1113621785cb089924465ff801506420f22486c5750321241e01b8b9e91ff0cc4199845900120c9a47dc42f0b8e1132478c24b11d50cde1918d5d09160cda475c585153119a633485c091c3157c2d684d70bd1197e32f83ba91b7173455748d982b60e8a46bc5151a75052603e814891a30dcc5ff48cf8d22199c35a8d988f9302d405987c89197157c70e48c983d232a2032c1a50532086c0e38065178d17f62fe8d48917f202c1fd8a488d230fe41ec453b8a761a446e148bd885e099a0dccdf7037122d62118d3f1a4922b60938de7028602ec05f8bfe90170b9428d8c248c83190432d880a915728fc233430d807a0c32444c36f1111229e3468413127d223e21a8a7e90db108c1f788f690cb0b945d5485788160f3a417c3f30971203621b8c7a8c47146405b86230ded202e21184429003063c35287fd9736367a3fdcd351b31186621a82668b7305f442d449d80c60ce2022c5af0089037e24e80df1a1e186223cc479003a16e41138d008fdf11fc23e83368fc70a142c247b382aa363c711478d92e20e422acc13d0ab2160214ac2ef034a07a40c9859f059e0a546c7815513250a56167859f05de06947118c170529197670a841f0cba1cfa0dcc1b913ad197617b865c8e2f054c45a4317804e0c5a239c08f08e5193e166864e870b10d47124039870a00e21d6c48313090b7615f82dc85570aac1d646f782e2330a37ac17119751bc615f8c3486a305c41a8422d803608b227bc4f70f1919760b886290cba1a866cd86388cbb0b64350865d032215d41d487348d4313ec4a88ba90e691a260b786879c6e352232ec7310e861fec39c462988461d12311c2d707f60e84311865d051e18a2323c24d0ce9182e16785051a9d17de13c85868bcb) (q (ReplayFast.packedGroup 6 0x19f23e1cd250fa51efe2fc8c5519de1f0c0c086751736367c6df87be99df3154680875298ab33bc39f8cfb18aa0b6420f8e0898ab33d462a89a71c713156166828718a933ee68482d919f61e8c3fe8e309a1334046df878a9a03107c71c4cfb883e0fb42bfc2bb0afe080c3a14cf599ea33ec6df81d90e9933ee3ac8cf587d236243a284410cee1a9c1ff8e1c99df17e438c4ce788461d62120c2410036335a672c5650f1517fe100873086a3185c2ff866706a1338614188ea827f0efc09f4cdb8bf2336a0cec825033a12941b54cdb809a1afa62ac5c918a9335e10a88e912e6042a0a1c11512a215d40a18245191637024b9c15712e5278e65183668a670f8c09281210cca030c17980790a6517e64758317842a049c5f0828311d2278c0ca8bb11bce102c062810b02860414492802f196a0912013c3170bf2009a5bec58516e92de671689628a03226c3bf408d835602f41b9809b0119116e22c845b0a012dde1b885208c0b181465144eb896613aa490c2f31242058a2f9c2010fcd14ce2f98918832f147c0cb452f91e21e120d6c631035a07b2254c52f095214c42998b7689532df429a8b78835b07a45e98bd1095206b266ac8090a4529c608e8a70850333ac65a82808bfb17f430b47c78cea2e6c3e34cc9883e202a53dc79b14f61df2661c0f501e601cc6264c4980f231220e8c1d10295300e051896109612f66211872e972f14ac24f854c971703cc6ac80f696df107c3944ab980f20052557c1d90f55285e20f87a2916322c41c049758876076a4a7c8091b310bc62108e0882fb0bc40be875b11f21d7a2e9c46112e90bc61788734817f01cc05f80f48ab7156c11043a1816a0e82178c17d11f20bc42c2894f0876174c55c8cc88ba7258c2e98b74929f0fa44d385c2928f07e44a346558cb619545cb843e87ff159439f417d82fa1d6c17b83ff0876175c0be87770a4e2dba1ffc17d07fe253c28d877107d2108450b494f8f1a1d2428d81f503462abc5c8876a928f145c2718bd88963028c27f8dfb0bc905f60be84b115d60bc4342cb090eb912c6178875d05ee10ec69286b90cb612c43b489631b621d92258cd250d72196c35986a708460af44a384b118061d942cdc55f09ae166c3b0843e82fb05f41ff42d783fa1d0a0e0c3e9185905f617b843b02fa175c17885850a4e146c5c5417d85e207044a78cc30596335427e890102fa1a1404c886705ae2d9a51bc27b146d33562dd8cc987d2170a661c7510e9632f62108b0987d22aaa4a7caaf0efa1886460837987d2108440441c19976070416684fb1206253c4a882d78abe23041f48e290d7209ec32d8db10efd070616b82f70876174c46086b70d7618843218cbd03ea068c1bc8b0904ea070265ec7311977028c16584ff02f9070610a81c11bcd1ff63fe863887ff0ffc3618173047a352245fc4230ef10ffe45f86be83b710d428283fe8383076c0e048bf82e622fa656c02b144d258e166857512c619f23c6c0a309fe1e342f24cab85c635ba488c4311221329e078821b1899328603c813b195530ae6158182956b048c55a4c9b94262702648c3671c0e317a605c2991815322e00680090259284e5098c2498f7270c6c38343137d217e005885e8d0b027c3424a838b3e0a5410780c10f6507366ae81cc8477052c11d814482fb07240e5817d0546069c0e7816702c6102c05f810b15052e8e14a80c117461ecc4c14c718252048c6c74c6d88b22f443854c3b85ce30ea4eac43313a9258603e80f686b31724185896106b1219e0e784030802059c0b282a1017e24ac4338104989f146c32c4c298b9236b24a7c2151bce049c09582830176042c47ac94f0285230e15f81a318d90e462198390914738640568bff1145187605e8dec84d30a64134421b843604346b9439189f631341c845e983ea2eba2cdc3f50bd10ffe16688f483070ffc0c183948ae70fd418c845687270fac2cd439187220e4c19083730029140628085728377068c17f861d03750bc614182f11185244e47e8c2905bd19666278659122531be03e89c898db146c6974c6997fe0512630c1f5075d30360fe85d518192e465c88de697d306945f4494b8a2a252a146cd67051a316e16d8c6098af02c462c4b058a2e07f45824c539bd2306a5f4c66505e62fa2624c073002925b605b896c8217042c088801497cf369c5f38d388ff7159c16087fa9113222407b43a387ae0e8a473c4291295222670c808301a50ef61d283bc8c3f02c4444429182fa0052147c1511b2109462c28b0283bb09ec47386bb0c861adc31086b50c5a0a44147828d03ba187c128437b884a0dbc1bd4c3b8a2e0dbc61d4a21857209f4510491386de244a61dc0b71a75288651086ba986b10ac1e54c279b1e072249bc2cb126d15b616c827b1a8e367c05886b50d7607b431686430316312412744e98ada13a260ecc1d066118fe31f8d9e93ab0b3c4ea41cd99ea0732281c2cf0a0611fc1334c2596562d4c1a589c284930cd41248cbc983b067c60e49d592a2275260fc1a512d5260e0d282ef130530762548c8903d9305e1b684a306c930362938517160907860f08c6c9807108c61d4bfd8a2a285a2f9c1ab0029020604085f294ff117c3854973835629fa38bc2cb034a25cc38b4bfb85520a6c1214bcb97961e3a5f6c2ed034a2fa23e3cd250f8d) (ReplayFast.packedGroup 6 0x31c062840b081a062400680a7182a16bc64741898aaa244415a87b707ea078c0ef819f098e12ca0c1c0c3007e092c47580bb0abe04ac39a821305da10ec08c831504ea26820b1c121024a0b24205891102720c1c2d78aa6825705dc692827907d234ca05dc59f007e092c4758585052610c40a980c3025605f405d816905da0b245de886b02c60e141338bf9144e062427781af056a08842308ca30306068c0e0ca6d16b60f545a141a388620f0c1c7418394c200941158b7082d302041d7824c817704ac0be859f049616140a9811901760bb4164838502c606240e7818308160e9c7008168830710c40c18133025e04c41e383190ce627245ad802516e22c6423c8b42830701bc09c8025044e2dc20b1c4310016044c19088570dd104ae21882f30256059c0b1840b018e03145ff8683079e0c84513888d187a1afa095c2f30b3e092c0a9843b0232049409080bb059204ac43481cf03560ad44c881f282570bcc0898321079a04e418a40bb8bee05da01fc183034605f401f829302560e045d280bb1755068e33281a3030600fc3a581c10ef9068e0c18247116a05f20c1c1d3030600fc149824703ca379c05d80b10e9a068c3af41e58eba1e143a5877d0ef60b944a38a050f05074e01f812b85b604ac0be81d3084207561f488090b81074e3a88c610ec504ae16d83e302320fa42e081e5101102ee6f3812b024e0a1405d821b157222b20c1c2470e8a00fc0c181d302fa092c2c28a050a4e0b7439941d3849610f43c44183807e030c16a8d250d6a1adc31685e3030605f41098277049e08343a382b918b607540e98d630ea1083669286bb0c860bdc125820d087b10841c8c3e9179d060e1f181190ce232f43b8403f8526030c1c88183007e05f421e8381118110f6160842317561acc35c86a70cb616b42cd85aa872310c45d88de70256049c20680bb194e086c615801517fe01e45f541838e8a060c149843d0b0a2814061803f02fa0e443bd874d1312230a1c8c293087a030c01f817d07220ae413e85e90e950e461c88292887b030c149803f0a4e05f42c2873705bb1d0c28b899f05ba1cc21c8c3e9146e02fc2af839112060a6442e41838526030c399803f88621b841f18533011a10f420681250242073c0998c4d0642060c01f443d8dc20f8c046840b024a04844884381894e1aca1a8c173118d0c5e28d85150df90a4e149873e85ff0a1452142e39a4a1dea126c6c90e9a37543af42298daa37543b441a38346146c2c58b9103ea1e22106c2bf0ec61e243be81f504ee1a720fcc3e917f905de36281730ed90526142831482871ccc0fa873081df230455940c3841a108420f84230292088c21d80c30d7e05bc077873302fa1c9c397872912a22de426b8af30e5903be0a4820d01861afc0b78421083e108c0778cb30e4e1cbc394828708b615d432781150286344412240ef8292083406186bf02e6108417980ef172a1e22077c0ef1b7e052410680c30d7e05cc11440ef82920bcc10680c30d7e05cc5ca89a68187052410684210446030c67f85bb01de05f41268d7a81df10f42108dbf0f1235ec1f1811903c9030e11180c302fa0524106841f084603bc0fc8229058a0a1c5ca84d1054205da126c28712aa0e02114c43b045107e6111817d0e660524106843d083e0fe46c48b6f134e1d4c61481a31182285c35a81f90a2e199c6ec886481df10ec17b817101dd030e0a4820d1b7e030c20f8423087603bc0b889a70453258c4e740ef8e5e258c39440c38a660f8c061812502423134077420d844608340be8229048f030c29980f4841b05241068d9c8223044403d814c84530524111820d196605f418b83e90292083455582118ef605cc363410982123492106c8f902be1c620ddc08d198603046268da1002905de08a88f5191624e20afc3e9129d057628a853a8293088c0a4817d02be05745ec822882bf057c210824712a2135c0ae8223029205f4399843b0e361c9c4458b790e4a1cb425b81f91a9219e429e415f87d2088c0a4817d02ba091c32787c7088105761f4815f02ba05dc0a48733139e0934673415f82920d420aec3e902ee05742118cf302bd057614382c5048e052439982e3022a057408c88af11e905de12384d912a2135c3278575059a052439982e302a20454677856d03460bfc0fa82bb037618e41068177042115b62fe874a89b3091c21d88d3050e22c2123c223029205f4123873319921ca2126c2ff049a18e21a8c73305c62cba123ce39083e1cfa114c14910161cca0a4c1490f7e17e4114871b0576091c0ec872e848f193c49d8720845305242fc8dbf0e4505263df8cf5029207643278744829333d41a8814903b20aec49d878482bf17f43c2414999ea0d4415d81490f7e36fc08a843b059a15d433e895112c615040af83e1045210842fe877c82bf0b6443c83cd04ea11c46fa8cf7048e18e41508ba102bd0d4667a81490f7e0d440ec875886a319f44a8864f0a8215b43a541498f7e0d4432786290f7e0d441418cdb022a33d416c864f0e6233ec31c8ba109b204640a4863b0d4e15fc1f08799119621e21a8ccf505b21f4c1a88cfb0c7218ec5d086a70c2e31521a8c35119e91f4e3df8dbf0fa533ee718874286a30d443a54cf58f7e36fc67a864f139e38e267acdbf19df17f43bd4c558f0a18bc3c147d39c56))))) (q (q (q (ReplayFast.packedGroup 6 0xde44ab400182b2000c06a80ef0f1205d430485eb007e2fa43af878f0a320dbc21080d50a4e23042e186b70d72178c1ce83d3065e19b43c3807d000221c2077c003007e2fa40ae812b0ece1e7c1b780ef0a36162c21086b50d6e02c42e1862d0bc6379c1ce878307aa19c2095c03f17d2000c0958177048e24ca0bbc03f17d205740f180ee825705dc2108b1b007e2fa40dc867480070ddc0bb8003084604ac1f481ce825710ec1bb81770b4a175400181710e5a0b6c5d386b30d4e04ac2938b050e3904ae15e84230b5a135c01f80a319a62f74095400386ee000a16ec3e71a610b061418cd6839b33e40e642bf884e0ef2139c3e11425093e3c68c6a836305544c141038206156a04bc59f09e102562d088aa800700fc5f48159014605dc2d280d5036210ec2ea8527049e1e3c0ba875f0c0e14642f88a07012e000c04a424f82ee00fc0ae8be90582108c2b385ab048f1a940dccb9b01dd05de01f843b02ee04ac0dc879d0f121e7c5f487630423148c0f1c03f17d228843b141b9807e060c3c881710e5e2fa40d0c7690f561e4421d8c0c8307325401f412b82ba04aa0bbc03f044605746bd89750f2205c4397415d97d205f201fc15d007e06840c181e302ee1d6410884430cee1a9c5ee83508307060c0d0827302ba030c123807d07ea242c07b8e1905ba020c1428bff028a04640dc87de848f05dc39d815d01861d24436875884230c5438d41e388421d420bbc1770d0e05dc0c1815d03421d441b780c30e920b244bd874712b613443ab874b048e056c2fb41a182ba030c3a481e30eb2248c139815d03c61d6401f871b01861d2418a81a110da1d3a0f1c15d0306084436081e31c5a1d5c01f80d10e3508460f1815d030609cc7168757007e1c6c0d0874f07de183c22241e382ba060c1398e2d0eae0b2401f871b062a06843a783ef02ba060c01f871b01861d246c985150d7219540ad84d1037317dc3a541a1870a242a0aec177007e030c1d381a102ba06e4127893d0d9906e621187fb05e10576139815d03420b0c1fa842311c21a945cd8d9902ed06861d38177007e0ed418381b903060e9c0bb80c3078606844ad821103c506862e482c90d8a2aa415f82eb0342345436343c382de256c366897b0d850ed61d381b902ee060c01f8e2d060f0c1c34343a7837209cc0ae83f502ee060c01f807d121603dc0588083070a0b54056895b022600dc2dd83cd028a1d142af81191c3a09dc352438580fa0fd418c82ff86ca12341b641b9837205dc3a1862f1b2a1a920dcc745070a05dc01f81b905fe1a1a0dcc38502ee06e406886be870b060c139815d070a1d0c0bb815d00fa1cf4271838f85ce31641be80b11bb50e161648384837305bc35f4189837200920aec73b07de05740c48745084623da0aec18302ba09cc06182c90b9210cc26884670abe1cd41f7897f0e6d05760ae817701861cd415f87430c521d14270894a82bb060c0bb827301860b242198daf098e0e3c3a18df90e7612dc28a8d9302ba2b0c35b81b50a6d0e3e1f0873b02be0cbc467438580fa0fd41c28319182e13041b643819ba235321a8c0c30e910c865e68522862b05bc36043078e5e05bc36a42ff8e5a05bc36942f18e3e05bc36241d183a2053216ec07d03a2227a16ac07d1112242a0cec05d03390a4e1618dab1a72213213cc7731ba234e213bcba1134509ce0bb873f150a366212acc910a8d093e0b789648303203c0c0424d852e18d2125c64d04e5091e17388d68437048c10d42298b161c72110c07d0ae5084621082a6841b0b9c17841f39c6e28620f2c9050ebd078e482876283b307643d041af835e110a0efc3ef0edd0756210861083a7133c3d5418383061ce20e7c8090175060e0c188c7031106be16c867e8313030c39a4183807e36720bbc03f0e3105a61da872482571db40b8871e81771e3c6c98722807f05a409580bb007e030c3a886c10e9210840bb82ed04aa292c3ac417781861d241a8874c82d304ac05d80c302ee0bb40b482550b76292c3a2416982fa1dc44ad83e9185a1de2095c169025602ec061874906a21d34716875919ce292a0b4c177052602ec01f80c302d2293471683e9030616143c28aab031237fc1fa8b5a830738b41768431024e2ec4142821b081608a417f8925030633120c4c3e91a4a062455541a38cce0cbc1ec41699c5a0bb4218817d0ef2108c1f48aab0ed6049c5d888a50436249420582ff032a05a20bbc03f0256030c0bb81a3118e1ce20d1c12b02e61ce20c4c6b50cce0cbc34841778eda05dc16d87fd184505a6089832102d1060e0898321095e05a665a83ce82c70fd443d414985b6075205dc12b017600fc055829302921e7c2108c0707d22aac21f89f30f0619d41fa8de70c96187c3cb414982921d441f4842117f90526102873d0122275a095c03f0d7d02ee05d8977025602ee17680bb0876052439b412b81760a4c01f80c3087605dc2eb8211024e2ec46f3821b081605a406380c5124a2444190812b07ea1b2c0cf8b750cd621ca095c321154d02ee05d824b0876173c5be40bb807e092c475829302a6030c2cf80bb0abe04ac17682c9030621ac18485af182a3834462812102c6155470b81ce82c70bb4005832102c61ba20c1c0c3007e092c47580bb0abe04ac16482ed052615c42b5859f0b0a054c0c18bbd02ce) (q (ReplayFast.packedGroup 6 0x53c000889b015e13fc49a81750f0a1b1c48681d50a0102be0c082e70186088c0578e08837f0604061814f1b7e10ec0df872f0e46076c16d8ac71c1106fe0c080c3029e36fc21d889b037e076c2ea88950f0906fe44d81bf041a1df20dfc1810186053c0c18d9b0f5a1e820c1c59f0362074a0c0c001007e077c0c081bf0eda0b6c0c188bf1c11060e0c0876d05b600fc0a78e09083e02bc0c18772837f07940df81810d8a1ddc320876c837f06043bc83e9037e111433a8b9b03023494114876a837f06043b68777007e32543b884210c4506061f48181037e248c29741bf8452060446389230f2106060c088ea83070b3c21981be8303053c01f895d007e0b3c0c08433029e060c0dfc1f31929060e463803f0f120f1433a8b9b037e2f2a0c0c181118e053c109823903b200fc3c5818312f207543914239859200fc0d28bde8427084c0c0c73f03021d12109c8c719fe110433a8b9b1a4a053c109823912b61dea11cccff0882084c33a8b9b007e06fe0a782ef034a06c448f8509006a06fc2df421391d6084c114c14f12ba00fa109ccff088219d4108cb9b179501960d282ef0d2614740d282ef0d262f5c0ca80651b46071a0f9c4fd183e2d9a0f2c03f03bf0b1c0ef41e38a2a20ea0efc4d111d5076600086c883ab107c15341d385960a0c4b982c1042a32bc4748290839f1b6c05a87ca834f02cc0d341b987ae17620d7c0b70d85069e05b86fe834307fc10287dc831b37a463e418b8532386a0bbc455121505c61fe839c82bf1414668415d814614141678bc6829f1ccc1cc88c08257069417782950bbe02f40608bff04b10496051896081df10cc1e58819078d02be21085bb171a33fa000c001007e02bc03e80f701461cf2000c0ef024a108409580011b7e057c391400181de00fc00080af0e72242c03e80f7013e069405182c71c5e34b40a7851f0a8615040e3897113c5053e17581a5155a1c2c41284bb04a904ae057890b0162162c39940ef824a1084057890b016204ac07782f7007e10ec37b814f161205da077c223007e0004057890b0162049409584210dee2c243908ba307d203ba095c4210dee08a2092c0af007e242c5f48421016204940958e2f072105261fa8c688257162c3af412588420522077c6f50e5e1c7c5ee89670d5902be39d803f0002000c07780af02ba1e4c39381250f1238bc4ad877d0b762aaa092c1a502e207645d181250255057601f8001000603bc0ae8421007e0fbc555818b084207ca0c5c7231c5e1c820aec0af084200fc0d2800102ba247c5d18125011e1e5421f86770ca20dec555877e82bb0fbc210843f0cea00a401f8aab02ba05dc0b888991c86387a0bbc7210e3e05d6141895e82bb21b43a2412589fa2752057c0af0ec61e4c39382e50b86146c05b8b9c815f00fc21080af0c421d7c3b08e2f15561d72057c73305ee108405740ef8e7600fc000800301de1cf401f8be9084218843af8e2f0d0903be39e8421047a2862001c4ff0bca093c60180a30006305465d80f301ee0dcc6b240af887611ac3238718800713fc2f2824f0146334a000c03f000238bc057878300061eac21d85cf061622d41438776815f02bc001803f000238bc07781250eba1e141908dce824b03bc45a80030e8903be00180010876173c18580bb850e1cd2057c43b007e000416388dd000700fc0008e2f01de000c4788782800703bc0578003041a02ea057c0ef007e000471781a50b6a0bac05781250c1609d41738bad116e19d40c583c50efa3494109869e81df03bc3a140bb807e000405d873c81df0574399803f000202ec0778e2f18761ccc24c877c8177028c0c885051c6a02ec11c8cb882bb00040778125007e069430581591c5e10ec0ba815d0e7905d60d2860b05d635ac6df8e2f13aa135c00385df08ea040c05e8439012d0576173815d0efe2a145d3415d85ce17dc0ad8c58824b00fc0d2860b1b7e38bc3b5877108422aac0ef83ed00fa1dcc4ea84d7071d03be3a18003807e00040018223015e02ec39e8719084200fc0008e2f0d0a162c0588bbd01e604940908d8e8177028c0c884350a0a063471a860b12c2149c65c8301034e177466c830d098e03b4004839501a6103444e83e9095102be7178bed0e31000605780bb0e461e3c00080ef03ca00fc0d2860b03aa1e22077c9cf0c2102ee057803f17d21d7c3c7800114aa148c3c486b90306196c4e78442815f02bc05d80ef0e5a074c05d80ef0e5a02bc000803f059e06bc210879f014614145e3876705b20ea461740ef81de02ec01f8be90ece000421d85d50a4e1542077c0bb0002060c3cf803f17d2250c3b340bb800202bc05d865d035d02ee00080bb01de108c0d080ef0842000405780bb03061c9c1088aea81df000431140bb807e06945f48623158e182c5ec40af8176000405782d9155e1ddc01f80ef0f3e0574300873282bb00fc541889b0f0503be16580a30a0a24345e38733142e0fa459740bb8176000431486228177000405780bb0002075205dc03f01de1dc405d803f1506226c3be412b99fe29ea077c2cf014614145e380bb85fa1cca057c03f0007057438c4001800203bc39182e702a2000c6bd878f084200fc05d81cf0d660dbc62c8c3b0ca21764058875f034a03cc04780af06fa0ec426b84df0f1627543c840ef800205c40018d7b0e5a) (ReplayFast.packedGroup 6 0x135c0aa8157055e0a740588583002a017c08e81c7144e1c2436e889308e6221208ec285050e09d40aa81570416054c1b483f7023a07d200dc2ad003608fa111c481090e15320eccceb18f9047608e8d7903b1084e09a8ca0841b37c467841fd86c2310a000c0010e2907e6000870c83eb000439541f380021bca0f2c1150aea0f2a0b8c515065e0fac0b841e3810603ac57b41718b8a1ad435b86670bc605c41ec41df8e62024439e41db852e32da0ecc0010f01030e00087a8816f00043d340af814a076405b80af09b6348463082dd0ec902be0ec8d4b0b0a348415880b7018614b40ef81db085e153c19980ae83b734840ed85d10829077e0ec8d4b0b0a0ac41f9842b0a9e0ccc0ef40c39a42352c15d84db03c620340f280c3100207d441941e38576210c0f1883483b70b6c15d81db03cb20dc42281e383ea143a0edcd8d0525076605b810904060ebc39a41098e6a04243a182dd03b20fcc39f41d99ae21d12084c5a50e6a042438c82d90ace09f42e08db70d661ad41f083eb0d4e178439d8c390b2e01f448584d7096a151c1b5815d80be3102095c07d098d037e2168994816f037c05b812b04fa0ae429682db075e170416e86b30d6a1a9c2f0815d00021e942d187a882bb159c2d485350b2d04ae000877501be02dc29687791002168c3b940b781be02dc08e82db0b821acc35380010eaa00043d487a717ba1e342ae411d80021dd205bc0df023a1ddc16d85c10d661adc35c86a70bc6180c09587790e921c7c15e878d02a209e43b883f3085620bc214840b0b56157c1b783cb0bb2044c08680b70eb629bc414807301e902de655851b016e0e8a095c437105e1de44008772823b037c08e827d05720b6c2e082dd0d661a9c09587530e361d6441787fb0ace10342148db70b521d441f584d70d1a1d3a095c437105e1d4a08ec10905b6170435986a70f1a0ae43a28d750e79042616e85a30f45037e0ed81d9000204ac3a0842f02ba0fcc0f280010eee1d040ae83f30a7e0b6c2e086b70bc607cc0f185850e3e1dc43b5851506de316413d811d051a19641ce81090ede037c63741f385b6170435b85e30eb61c7c4b6877083cb0ac46a5854f066616140efc4190edd05760008741085e07943bb82db03be05743b9871f051e1dc20efc00105b6170435b86950bc61d043ad871f12da24c43b881df0edd07961588d4b17d2153c1998585015f149c16d85c10d6a199c0f28515169a0cbc41f80af106107964278d271095078e000874107e6086c0f241df87ee14fa095c1df000209f43a081e307e614fc16d83af0b821ad42f081f303fa0e4c39d807d0af6114407a80f708161044058809f025631643b1412b80021d041f9842f14de04ac08685850796157c2d78acf0b2d07ce00083af04fa1d041f9872d0fd61e0c10d82d70ece079614a8a6f018201e43d9812a83c7000413e82db059e1d0421785c105ba1ad42f087a307261cec1fb807d0a7e03d407b808705fd077e0008741085e2fa42a781df04fa0b6c1d785c105ba1ad42f087a3072607f441e41df8002136c3a041d98e92076c0f181d900021d0421783f30972319c228840b081a077c18c868d0b5e0f1a0efc2db0b821ad42f0827d03be1cec1c987c483c700040ed8741085e078c690854f1a960b6c13e85c1075e1ad42f081e503fa0e4c40d41e5905a20ac4138c4f103d078e0ed82db03b207943e285c104fa1ad42f081e307261f020f2c1d903be078e000874107e610bc225840b00fa03d407b80831145077e13e8d990e761ad43ab85e10725076e00087411aae35c41f981da83bb13ec4478aa7120e22420edc74903b30b743a941d583aa1f342b287ce83ab159c3ed41d383a62c745c241d38abe2c745bd8591163d06fe64d82731bfa309200bcad116d62d845358b31002e2bba0bfc17f102a159c3fa417f8aca15a43fb417d89aa11920b9c17315aa164457a41738b1e1634569416f82da22da0a7c57909f225aa037ccc700dd049e21b8406818f0f9c2ce40c585ce36da061c2bd10022ebc13d8840815f07f40ee40a580021d02026c427099900fe4d68a98806b34347074001815e00040b9814e800300d4211803f000201346df895d149a2c243b5404d800200d40268a4d02f9013601f82c7084602bc0a7816f09a22c243904001800200d401f8423015e10ec0df86c909ee013406180a514961db2061c001006a06fc36480af009a00fc0d2843b09ee0bcc27984230f120dbc0e9876d059605fc37781270a3a0b8c0f786b3018a031c43f86510566030a0e9ca4d0069013601a800108461b24057843b009a13da0dfc035084607e43c7404d949605f201ac745009a00fc1ac814f01aa00fc02680af087613dc1f481bf0ebe247c4bc8509034a2eec3c4803508de10845f141bf87d2053c52483fb0b8501363a2814f037e0354057803f009a074c4ae81a51b7e16145f2892115e2039c07489fd190227220e9c7430e660fa4291851719aa1adc1fd85e3074106fe3c7803f03f2108464a87888303146c0f1414f80021afa061c1a505961c5c2dc81c4815f0604061814f034a02bc17988eb024f0b2c312812705062f8472788cc815f02bc0df88f10e4102be05784231c7106fe0c080c3029e36fc21d88a902e902be0c080c3029e36fc0df80af0e5e1c8c48082db16de3822057c1810186))) (q (ReplayFast.packedGroup 6 0x6c403a80a51aae01f426381e714ee03bc167815f00861cec0c3827d05b605c213ec527030227420d8c075014a355c03e84c703ce29dc07782cf02be010c39d807300f209f40d88585055909f66c78a6f01e5061e0528d570e8503be0af807503ce0294167882f00fa0fcc03c80730816114413e80ef03ca0f242b885af030e0434613415f80ea029429f828f02bd09ee04580f284cf0d8426341d1854e06fa03ac1d103ce01d40df8503014a355c13384a30981099e03a81d1014a355c1b282f083a303d403a80a51aae0fdc0cf8097898e0a72043c0130022034a03ac075012e0f04043407580ea03d204cc0a50b960c2a043c0f703ce0b3c051808680eb01d40e880f680eb03dc0f3807503220b3c043809f012e029407a8293052a02640868a6e813301d416780970322027c0f380a505260a540438c67003e355c08a80af04f5025e0f382cf04ce135c00384670322029422380f70132021c1df809680eb079c1678075078235f404380f680eb079c16780f70146021c03a857505ee0514638828885ef02942e58450837f06fc1b6873a85e31cec26381be816f02dc42942e586c6131a13eca6504fa0c9a171c73b133a2a1a16ec32f0e750b5e16b8332818301f448583f712c2030416e84570d2e00dc671854685bb150c62082ae85b30f5453a42d7988223bc19c42c9910202920ccc19915310ae637386eb10021b8a15bc5c70b6d0abe1b582ae8567088c19442a980c6310214ec3670da21cea110c3110e75084e48a888c83c31b140488770838f02443cd41ad87aa2a3a0d5cce91c410676163898f190e11f40d64199939203a457841958b9a14a2092c1950eed040e17b80ae81ff1cc42868188817302e417580c3034a09dc2e68c6d058e03b46df83f712c201f4092809f01ea23945378187033a0d945e081c7033207aa05cc1a501860bac6df80b9044222e205cc277005236fc17580c3034a173463685b5058e03b469080f5000a030415a8103035602e40a280ff025902e630980b919fa07120d5c0bd034a111c22480f7083a028c2698a7f06e903b61f9827701da06942e682eb035609dc2e68213067603b42638dbf005220bc14e841103c2088603c80eb14f1084e07681a504ee173417580c307e631b40d5873b00fa381c34481ad8cde2ab20d5c605035903b617580ed05360c140d582a9085609dc2e683f3052608840398212844306ac07a80f70182228c1108c1d0563131c157c29d0e7503b6076842b04ee17341758dcb018636fc1f9829307960f242e9848b0af22f4c38540ed81da0abc04682eb11da2ffa157c0ed01ea03040468bfe82272da45b6853115e103b617582af0226030447680ec82270bac061810d022629bc48c42af85d6030c0198e19015a02f448c427785d611441f98dcb05d637242888745188e2dca135c45d1c65030e05282850d46030c3a142638ba632d20fac7bb10260e0440b41958ace15a442c40c38a5a02941758dcb0186065413186a9155a07d4250811d112d07d629681f4832b0bac0528305053616d42968dcb01861aa40f5819503eb160422e861b0982225a0f8c3f712c201f40f980f483cf10bc05240c3850a030a078c5d318f9030e67982ef01e20c2c59185b505320a6c164826d177234a408c80b10e62030c0f381f103e9079e2e6826b04ee079c38f42778de21a9413b871884d71cb40f8c9a30c061ae46cc40c3818617343d587bd03cf07c46c940f186160bbc591829904d609b40f382af011a03c455a8c4901d90abe59182c705920adc28980a50b9a0abc011c02305621fa440842b189c2137c3f242af9a420abc3cf881711ce1eea157cd210e32370c35986a70e8a179c39e40438646357402142ad96862d8c19f8b32812b119c5f78095130d02460488730854f130460b84c6853b31ec6c3834f068a2cea14ac3cb18be22f2149c403198d0a466c18492851f320c0c8428d87aa29ca104c20900c6115a13ec48b117909ee40188070f6a30ec3f642799b060c945cf861884e702bc4234259885a05ac448840d1b09068e2028aba823f35a432f40b7816e1e8c39680a5086e0bdc08f879707ee091a08fc2db065e04261f383a50cd1013e16d85c10d6a199c6d383e7074a0f6402785e10d6619843578db70776165413d811f092a0cfc2fd40b7816e068c16c815905ee1e8c08483a507ce170435a866711fa369c1ec878302320cbc141814b00fa1e5a0d1c3e1016e0b643d183f7074a17043cb81a30d69095616d863e84a710bc129424f836a1cc2114c2290149091e2288a030895090625b873a847f115c11ec03701ed08e621b857a8453348429685271a9614542c28b6c83f308541208d8a83e703ac0e841578d1a10342bd411d88b224a2038cc0516ed008e3ab89850f3d000623d841b03f207cc2718000800b029408e82af05d61cec03880051a0e07aa002c11d0e7608a414e811b098e0a1414384110812008c002844b00120a741f98c9d0652360c45e86ed02fe2692002c229023a0a7408d84c70e76008c0aa8157002a00dc00240238c56050401140718452047414e811b098e0a140aa815700ba209400a8005006e01c208dc5cd1a5901b6002806d055e0a7400384d7038e046a114c2eb053a0c1208ec29d05d60c140aa811d14de0304002803702aa055c105845702a70fdc052411d800e) (q (ReplayFast.packedGroup 6 0x19211bc12701aa019405283f3042614440bf8a968427029406a821303fe355c6544213824e0354109823717861bea109c0d5059e22ec17788ea82f705ec3c4420581aa08ba0fbc2dd1511049e10281f7014a049c06a8291097e06541094291824e266c39c4205814a352c2c2819881cb08144da80e513a5081607480e7135d07de09381f703ff0354506834083ef02946a5812711f238fc08c81ff040a07dc39842058522081439842918eee17dc41c41a183421fc40fb87e683ff029471f811905da23e46a58127058e0c1413a873303fe1ddc2c387fe84bf097c10282070fc1097e2f9880684b702ac53e425584aa08143a14255898e1f9c12082dd151908d63f18a98824f02946a5812711d5083600b8144824f029407380e91a96049c2c289fd00562722105c739040e1d0a0f5c9b9061a2b820eac009065106b60a081370419061e53b819f01e905ee393816d0d9905a62388c1910de2fca09ac52d098e0b741208b3a81770b0c39840178176029400b81351c7e0a1413a87190fd61cda05dc0bb002d03460688017014a04d471f828502821f8c0b4801702821f8c53b80d1098e04d40c34169863605a41208a710ffd04ee12086d281a3005c05281411239005e11a82f3020a034400b80a5028204ec29485c7052605ec61981ad05061ca410584c9153106b6288820b0e5105ee0a080a5020a0a4c29485c700f60bcc0688017026a04ec1aa8a9904d61614229828302f630d40d64105814a04d40a0813b03d607542ed8105067e22320eac1eb03aa034400b814102d20c6c54e420b8766237a0f5c017153202942f7858504be285403e80d1002e029409a814102760a4c03b820b0d520954067808903d509564118cdf04aa283a0eac017153209ac32641ad83aa2a840d68a6284af2a041908a9284ab139405a86de81a3034411ac017028229dc18d82dd1515034600b80a504ea01f406885290b8e08d412a88f10f0a231c141877884ab0af412a423591aa1b22068c07d002e1afc0688742802f0bcc00b8064845f1e2c394816d0d9d01960328718845700c40e78324811b02340b6815b99ca1e42046c6cf0aca1b5200bc01705e6029409a8141027601f403c808d0206056c1498a77039e09cc025851104232d0459882f116b1073e215856283230bf4598415b853e131c03388070f6a200c0ad82e718ad056e3da831b147503161208806811b0a0c2c2807d028229dc18d833a802f0bcc0528135028204ec216801700fa01e40398d970816114453b815b0e46040c1418cf1018a16146248c4d011a23cc06c868f0a8215142b784ea82b702940a08d970822103c205807300f201f421681350276056c14f800300ee3124626808d11e6036426b83cb01e6157c0448191050602bc41087911ba216a20c8c28905ea08bc11a82b482b702940a0807300f201f409a813b018903661488abc818b365c2058c7900de313403bccf1157e0a22037c4511b2e102c2168abd092616bc1e58d82802f019400b406784821d0a032c6bf02da1ce200bc01702820294179813b00ca220422881cf081a124c5f9848706c2019c2e384ff0dae19145fa8af080cf124c63c85050b5e1b5c322406585e605045e18065002e29dc16e831b13de0364517406585e61af200bc2f3002e1af40a080a5002e0bcc01581350276019c53b831b05ba01940ad8a6880cf01dc0e78c5d0d9e0e941f38d990d6a199c1ed815b1465005e0158141014a04ec13a801702da02cc03281cf0f16244c1f380c50ef615a4141876c80cb223453b831b05ba28ba00bc141002e0a0c032858516b5019617980a502760c6c1f381cf0e51005e1798141014a005c13a84510b8e019403381910abe36dc2cc82db04221a6a033c6d715cd0196052813b00ca073c18d4065828204ec052801708a2171c0d182f300ca16bc6f48ced1bc2324c29088970f7501960c88c6b0dae00945778a5104560edc3e64017851200ac0a080a505e604d409d83451b2e102c2078411157e019c0328077039e082c42a81d50a220214168825b04ae2d6416c8b5107a211dc620801680cb365c208840b005601fc11b8b8f14ee003c27f8aa700de01940ea851103fa2d440c3830716b101961448c0b063e019466f87b1075e1ed2037c42d04d6098c0378328868b05041a1cc7901490bce0a080a5026a176c21b816705e604ec082833f111a0d1421b888106850d1609a80a50276050408286be86871cf449787328683201c37181ff0fd90cfe09d8141026a0294082843702ce0bcc48a85da820b10dc0b382a10bb601e4495829302090cee16e8b4880d70cec035433d86961cea197c34d0e750c861a4873a86370fac39d431587ca1cea188c3470e750c361a2873a860f0d0c39d42ff86821cea17ec33f0e750bc619e873a857f0d3c39d4187830e2d2a0afc3e702bd000626b800082130b6c084417186ba05c20fcc28303f1079621981e4855b03ac65642a7894a341214fcd710149006e14f801a83fb12040fe425384a6029214ac1e71c150a3e004831a851b04dc2ac428b94ee327c0df41cf87e20a4c49f41a7834e073a13eca95146a03744e141b195fa0f545334187851a2dea0b8c3f3184102d605980b50f5d057e5e282bf0aca109c14586630d5503be2a388970da501d62c281d28087029403a80430b9602640a084508087) (ReplayFast.packedGroup 6 0x8ac1be80f301a6005c03c8099128a216c08583430493010c16689388133040c39c807300fa0ccc00b80990a2205fc108406f97fe01bc1a141f980fa0954178836d03ce0f5c00b8249095a07e219acc7f03f20cd2178c3d104ab0bc412a83c9002e01f41eb836d04ae079c1f18b11074e095c57383e305f2056a1f1cb2916720bf45a9415b83b2056c10843e19646030c48b820a814b265c052431f863e02921eecbf1014908ae11580a485870b0c052416982d202920cac1950149073e0e780a487b730cc052420f841e0292060c0c1014905c60b880a480df01bc05243d99832029206cc0d9014902e605c80a481db03b405241f183e2029213bc2770149055e0ab80a484b309640524293852602920d1c1a3014908e611c80a4848f091c05243d7905e02921eac5290149037e06f80a487a7236c05243cf91f602921e6c44d01490f266cb80a4878b124c05243c38a9e02921e0c4cb014905ae0b580a4877f38fc052401f803e02921decdcb01490ede25f80a4870f0e1c05243b590c602921d9c41b01490ec66ab80a4875f352c05243a98bb602921d3ca4f01490e8e35180a48743114c052439d98ce02921ccc57b01490e565f980a48727111c052439187e602921c7c42b01490e062e380a486fb10dc052437b8b9a02921bcc5cb01490dd622880a486e3113c052436d889602921b5c44901490da621680a485e301f418d42559526029412a8d9700fa0294417825715120bc4540425587a202946cb807d105e095c12a420d841a051a1b3c50b008628fa1aec52d098d04fe09f8d8286b703dc07a82af037e017c1c58c41112d0d66052842b13250cbe59989c9065e2d8a1aac31113910d4607286be869f229c052434d85d22e64268434b947e31da1a4cb970a910b3e2a6854b01ea03dc0ae82cf055e0d1e34b83f504c90d16685890a847b378c0fac0310479038654c81b101c207d21a0c31b05ba146c48282e70b8a1ad435b86670bc60f641ee83fd11b103be06d80ee867f2bfc57d859315ad060e0c186d284f300c413c433d8e0a0884383433b83921cc218ac6a11751047e1d28315023d07a60d2898d03d10c9616d8b931b3d0006000850d16d10c862b286da836306c4572431f885a23ca035c01d00d50bfe5968b5d05fa2cf2111c22316690bd65718add05e22be2034c01d00d205e2179c2f3165226f41868b2485e70bcc19e82ff16710bce4df82f113810b664d982ff15110b3e2a5815d05390b0e1fb848d06c907be14d8297117207bc3458ab4857b19cc0a242bb9682271c17f8b30856f16bc68c42a59282091467584c48457012c5ff822a809f1ce43a2873f07fe109c027429185761cc204ac0951365097e251824884af33e402580f684ab095c54a423796262c2c17e8b0e846b2a2454082fd1529088e4e582ff1689084e16e8b3a841f13fc2e680a3112205aa105c297199505f66d1817c840f089452f411b823623aa0faca3114820f5450541758f1608843c44127844636ea08dc05d052103a60fa877681cb17fc39c405d81ca017400d88a1024e03546258c5d14fa005c096814680bb049c06a805d01d2317408d8dcd14f9046e06a8127014a01740748c5d11d6039c53e8017005a033c6258c010236251461881168237005c18585cb032a317406785b50a1a008c4fb40e991d6038407489b1023623ac070801b002e287c51985931469046e47580e10036035408d802d025e0d6c5198a2d07aa282208dc17511d5017602e80e591d6038415e405d91d6039c07480a50036049c06a805300b6017c02e80e513520f544d5405d80be01740298009144e0b1c0678aad02362f4461f82ae8403291c2c88a2883ff07fc4ff89f105e227aa0ffc1ff13d20bf44f741ff860e0c844f241f999d6074a0d5cbd10651006e0a980a503562a6400d81f90d4606ac2c284d1058e38ec12a41f9835608d400d41ab81ce038400d81ab02821a8c26380d502820c2c2e583f303f207fc51a8a77145a28e417e826b188a28aa0ffc02b111907e663289dd13ea014c0fc89ed05fa279c4fe826b188907e619a8ceb0b1e27ea0d5c0e101d2006c09381ab0b9a035453e89b110c2020c6b58874835703a426380671385060e3c7816d0e5905d607080e9136104ce5998b4305fe272204aca95065e2a02026c4e904a5006e148804d19c2013406a801b041e049c53e8a111236289c16588eb03f2033a026c0a507e6049c02687f50fe6025440087f6809b1ce42ff820b1aae1cfc38c804d0e8902563f9820704021ddc6ab87de8037029406a83f3041e049c00d825f195223ac04a813319d632d454c4133842a0a0c47480d50b3e0b344b982c1121e125a04acde90a2231f42e38331012a16cc2a640958b8e10bc15b83370539006e1f9801b0a2210bc6ab82cf03fe06945f2896b11d615842d782ef0129006e1f9820f003607fc6ab8ceb11d60a0c1658215035631f4198829c80370fcc0c18ceb042604e4099801b02ea23aa0c1c18311d5084e47581751c8a30da107c0d5027a04dc0a080a507e608dc00d829104260b0c6418ceb18fa0b6447182cb00fe223437d846d05e622ec152820e85e710b40ff84ff192e0dc4295420f841e23aa16cc0d5195223ac65a8c36858703541228bfb04621c3c161829705962322161cd8b11d50a460938290857b161451c429181aa)))) (q (q (ReplayFast.packedGroup 6 0x5e2121c243048a0b2c6894051874614b406a824f0922127c2508b37164e2b2c0288ccf15bd093e2628c7d0906093c4a0825484c307d41944255908e29645588b0d044b08943f9424f83ce0e043f741038722054c0fa8d83173e33a409e8245020601ac3c741ab81ea0a741678d07000e151a05bc0b710a2244c3ea417987a21c4c2a5406b82a601ac127889701ea341c14e8153049e225c29681f5035501ae0bc806b02a6093c17f89b7112d093e2968153098d01ae035817983fa225c0a98031065214b45e8406b82a601ac288835d02f214d4118c17f16c105e644b89b7032101ae1d980bc803b00740bc860d00d5080e1018730843f054c0a2421984320b7459e42199a8a2da20eac391076a0ccc22c81d480970d7c02541eb82a6051a0f4cb6306aa2d0a0dacb63057e27220c8c19115d1059626380e7968a272c1888b6480df000c037409986f60dd2037c37501ee061c15780990a5a150c07389c100de120413280d515ce2d545ab8cdd159a126c0da84dd0049039e07b806f03ea061c1578bc9014609940f580e7004a0594186824f138905961278b3c81cf01bc26e80f68133061c158406f859a000c12f82f2801732240f44007808a001c04c8391026e357413d83911aba04dc13f800a808b15140038099072204dc6ae8039853a002e130832e800f02641c9836b008a0dec2a2838101ce0e4401c8219000e04f40a0839100162bdc03785f51a06091415c817f00362c1a037c235027601bc118824502fd01be0b286fb00dd001e26b8007090a15dc2a9800b1b65086602280990072039c1c0854506f60a741c882b914fa024e23683328073061c04c8391008a039c2a083810a8a0dec14e8141027a01e401c813b043e211c122809308d2090c2c2821904a9087e039813d0282135c003838107260dac10f858504d609a42c0828d08c619ec62488290116155a134c4af04d211a4081421f827a05041c88541070215141c9836b043e040c12ac07900e609146de80931b4621f423484b3054216e430e8060843f01cc33d821f189220a4081808b055636e201cc39109ae001c1c0839306d612142bb80390aa508ae12a8a5c84271bec36140e781ce02620c8cae105fa2b6a09dcb6103222d02022c28b01320114263829d01cf0e446ae40458456078c4cc828b008a131c11a821302760bf457080e713d904ee4f38adb01cf039c09d42b796862d8c17e8b3284570a2c04c822b056e26642638234856f2a2416c89b315020c440b88a948457026414583911aba08ac13dc29d08fa2f54099422b81320a2c022839302ca131c113837909ce05040e78b3b146a0e6c5af42278482084a022c099044e0a2c115829d027a011201cc03904f636ca022c22705160264115829d008a14341bc85af00f205046e08245017901161138099072201140218067006a2d82145cd4511fe29dc64f832e81330a2c26382b701310a2e15b854501330a2c04c42cd830e026215bcc11090e09944cc82d1059a0adc1bc83030a4a143215bc999059a35741c7834305260ada166c54505990b4668b8999029909061208182859b0844157425594b60bf452b422b83ea2992113c545098d086e16e831b1671084647f828a83f307e416e8b4e840f378c0fe803b029908065d98cea83f314540c141f38f921b4a0e7c0650746019a03fc227040d002e005800f00fd06be01181df13b1056e0d786bc81e3080452040d98a8a28fc2f6406f811a0c84117403587fe1d12001c07d002e000c01a81f300e60ccc18d8b39073628ca001c37500e601f4199801700de1ac406c800305ea0c6c58882f9153d000e06c8375006a01bc03e801702561ac40f98417194a000c0f6814315d90366037837503f2103403e812b0a8a0a7c35880730666102c03c80d907b22b0418d8b7e81b3005c5e480f1074e056a037c07300fa0ccc1088017006a07cc1ba807300fa0ccc03c806f0702149c5e886a9059a0bbc55a8cc3064e0262037c017006a07cc1ba807300de149c1f085d080df01f4037807900e60ccc04c832904d6005c5cf81d280df0dd41bd803503f2102c03e807900de026c0e78115017b040c39c406f802e086c624403586ea01cc03e81f9066601e4079806f011202f406c822b053e00d4168825504210b461ba840b0a8a22445e480f1839e0f0408a80f0806b0dec1be8411081e102c00b8c0f0d3215043458891039e04bc08a826f06b200d40e482d084ab0954079806f017a0dd4115837b00fa0b9c1a0875e85cf03cc1ba822b06f60b9c06c80b1015e0454106811902c2180c35c85c084ab07e4079806f017a0df428d871c845703cc03780bd00e601f419985270256084418d8b53048234da108cb5f16ae0c1c59f40d9842201f403c80d904ae01cc19984c7013101d60228074842301f403c80d904ae01cc1998099053e0dd41bd807d00f2036412b80f300de022403983330a8a07641088273176e3334076c1890e6101be079837500e601f40fc833306fa102c00b807901a601bc1bd829f01da1514448822b04aa076410882730216334c15289411a2103b60fc8073189201f4199840b002e01e407680d90437086c166c585182503b6115809986360f8a037c1f900e60df407980d300fa01e404c80d901da01ba04cc1f9081601f403c8073013209565ff81ce813301cc03e81f90816) (q (ReplayFast.packedGroup 6 0xee0a98003068a217c0698087022e228201ac00902a60dd40d1829312c2000c1a2890b032a0e3c1c288a3006a12f425d854302fa02f41c781151b4900d61c7800902a6000c1a2890b070a258414982391146023c058829f037e381c187832d0c62017c0ae814917fe034c16b811907962f5c26b855f05a6170435986b50d72194435386670c060f7c4d183fd07f2169c1bf87d8803b0e041ea40098076007401a83750012034417982af0a8a0f14608804c8013327c53b8c89003a01bc04c8035037e08441b483c5073a067c19983310b7a19cc0cb80db001205146c1811500ca0112026c189067500ee00e837505260e0401d804d00ae051c1ed805500b20f4419a4059803a086a02bc06f1b9a016410d404d85e606fc604814a807700740238653007631d400e81a306ea00d41038bc90a8a3052023c06f029a00c44414035803a00d410d404589ca1b2436c83150df100d601a806f1c1a0cca01ac0350b7a327c64b403580de024a013c1df0d7d007e0558033068a02b200ec027006a007406580a4803b009c0a98391003a037c134829c803b0114013803502a60e440b88c9f008e0dec1d18287031a007c00e80ab187a1c0415d4047806a01140a98c9f02e2009c1c880470b0a0ebc0bd822f05ba0884592404782a604ca022c095004f01140a083a3027a00d40a98391004e17d42c2826b075e31145fa8bb50099009e023804502820e4458c8027190607f4039402782a605041c88ab7026e29b409e8a6101f22c641bb8b33056e009c0ec8b70808f00d40a083a3008e015a039c5b116c5015e1c8804b02822a64028c15307222c645998af100360be419e40478722012c022803502820e8c09e81530bea161413583af17ea011c026c235045608dc09d822f0b1e0ee4595404782a62ed2022c03502820e8c0a9839103ce0e041d88371156e0df40ee8337008a0134129855f008e05ec117836f05ba10941108959023d011e11a84a106a22bc2022c38103ce054c1c8837103ba0cdc55b8141074604dc01a8045008e2ed42a6854b00e616cc0d940478702079c137818b00ae2fbc23384f51bd215f410e826d05de066a022c585008a25bc54c40458b0a1b2400d8af0806b054c1c880a1028204f403c83a3008e00d402280bd02f2095c124804d042a161415b83a302f2095c252873d11d625bc0288221100901160a980a1006a05e41c8804704ae050404d804500e708dc646813a808b2ed45ba403582a60e440238257014205041d1813d070200d403983a3030e0112039c3ad176a009458c8af114c22a6417c8224808b144411a8191046e04ec17c8846806b0284022804702a60e041c88257028201cc09e809b015e061c01a813a815f09141218d13042e363a04dc1530722035a022c04702a601141c0839104ae02840a083a300f204f404d80af01af33ac0ec8271196a0ada057c24517f62edc0c28ccd04d6061c15b409b82a60e4412b8511015e09cc0ba8b30808f02840a083a300f201cc09e813702a60e4425880d70702011c0db80bd00f204f409b814102a60e441228b9f072a104c1b98cf11891011e09e8153030e01e4039813702820e44075809b189a02f442d8cf1035a104c1d5829702d207bc02388cd048a0a942c28907056d035e0a9839102d6096420581dd189a2afc67885850a2209cc5b840a182a6061c07b80d70142054c1c880e7047a099419440e782a6093c14e40d782a60e4412b81ab02a6097c12740a581ae02540a9839101be1afc0cc8585014a0ebc11782dd02122d0404685650fad037e0a981d504a902560a981f702a6075464f809481af054c065839119d632d419881d903d1032e0a9839106d20e040ee8370809b01341ee407f80fe2c5a045c98118360a1c1004083807e010618b870117110076163830b06120a8c6d6898b002e11f41ba815302e20d5c1114019800a02e407a80f30032120c437801d06ea0d8c17284c508be0d2200ec37b0255006600280f501e6028c00b82c707460c14189847d01ad001600c8005019e022c42f808301d6034c020805f003a032c0734019800a033c045885f0106006407580d30082017c00e80a308b2127c06f8127098e054c0a281d1022a0caa093c37b0a91037e051836701970a1c1d1401d8146010c16384c301be118400e898b06ce02641bd814f09760e44093817f0575007606f84a1058e032c06a82a3037a0f4c2638b69022634dc5628b03003a273206fc0a301be0a8c1e980e7898e13040a98cbe81bf037c02182c7131611f4283809902a6131206fc2c70352262c2768c768197127c43b400581160b1c05c82eb000a06944a980cb190e263a065c1a505d62514643865681170b1c04580b9034a31cc0e2822d0985022e16380cf171625f407b808b0112072c06580d7013205041d140d786ce1302065c20f04ce037a01cc16501ce0dac1c98261025204e41d78029072200e409b827b0196035c01b8383065237cc22e863281af0ebc06b86be819731cc62e80cb1b060c7a13dc391007219cc09b82698646099613581e881cf19cc09b80e681af035c0e7827c84c300e409b81d50b0a07a20b2c039026e0e4407b8037065211746288cf904c203d4014805b1be60e241c9803705660592130cbbf08b2098201cc1370071095664f8d45065d093e5da81328407080c3a1417980b2) (ReplayFast.packedGroup 6 0x46609826318e9003e0008003002e2eec05581e3058e0edc268858500ba25a40d883d115b1001600280010006005c1858009001e01ec017802d098e001c0e48147004e000400b801903fe0ba426882991b89003e000801706160de4004800f000e32e4008831b00462802008c0010006005c1858379003a02ec1eb81c702be16245f3400f87ae003c00880190002005c1858379001233cc28889df0c9a19bc1a640198b0a01744ed40118002000c00b830b06f2002400882c71972134406c8074802300740e380bb02be2f9c083811903d5003e0008003002e09ac007805d13b6009c16387110911003e0008017061609ac1bc800300120ba42688cf3156a0b1c2888117190a14345e8802500fe1ddc0f089f8800b000400b8031082e0db41eb83a11c2609ac0e9400180020f240208011000200f400283d700de0d144b080f503ea00ec05c80ac800b01040028019007e23ac2c28001079a002435f805d00ae003c5648a53160226ec57e87bb0f721ef41cb80dd0a71010601f803d0b0a0efc1db81210082066435f404183ea24aa00cc0050c620aba008c28700a9000600282af007e010401e828712e21614002800906ea0bdc1818059028a249c00c801100be03d408b8001183a16f4023806080030c6418e800108da1492030c585036a2d5a00cc03d00b2249c0a2804106ea0c0c18082f7007e20941438411081e001400483390666310423084590ba6343415a8019002a2e041a28089010a0474077401985ee00f40208287007e16141be8009021a006202cc2f7007e0104412803d050e16141be8401081600240988c8b00c619cc154812d067211642e983cb00330cac00c8585189607b4041404186fa00fc002814d029603ec0968063055d00fe002828502960abc5fb8631069900f600281be806f174c0e9402188ba2522002c00900c201b400282e9050a234455a8035029a1344679834d058e0a9c2638021015603fa010c34f051e045a007ca991376038c06e89db143a00cc631400580c201b41ba83790012131c0398c3f00422e5400782c9069e0df40e88005003325841c58058800b2e5400484c705920df42608c3f06ea0de40458005023a0162002c009033a0014020804700ba02d450d400f80e60024263806100da0dd41bc834b001e0e3c42481d103ea00dc01e81c90001003e030806d06ea0024263807306da0df40e8800f007e258400c81f5015900fe0008005007e1afa007c00f002604b40e0402185d60c04010814a80e700240308cc080db1284004826b098101862518061093a052a030c04f0412013c1a9800905ee022c1e084a3050e083464c833880b3044c074400184b6000202bc7370e7a1d0c05982e080ab2514026c009008e33cc0048527009a0174576404d80120a1c01a88f9019e0c2c1bc8cf30a4e011402684c902b628945228591147901365ca82a1050e0c2c1bc80090a4e0b140228b7f1642164c2c88b83171237bc4a640478a2a34da022c0450722011c143811117660b1408a820d071e0e74026892d021e25a2026c045008e0a1c1c8811506ea08342da8e2f0b0a0082023c39100120dd402a85d0808b011408a839100ae013400b804680af0e4402ac29303c9013608a8391029a0a1c02680090ba101360278391022a00241c38055050e005c15e804c80ab0e441c3804f00122ecc53b830b009b01345518aa5060e2a42027c009098d0136037824105ba0c6c5a340458722045414983da806b07c4037402186f20dec0a981f1006a00841be82ed07920c1416380ab0a1a000402e81ae80030de41bd8000806b01340a983b7008a053407d812d00c60dec0a98365090205341db81f106f2022c260804f063228fc01a8a38809f041c07881a702be00fc373404d83e2054c1bd8527009a0c5c5b6404d80ba2b62022c1f102a6068c02a89690026032409780610202322c1bc837b06c2288c1ed8045072a0f6405381c310de31dc4598ceb008201740bf8aee808b02a40eb8212806b149c08981f2803b1b5404887a0801301140048195003a1c8c026801d0012065401a81530f120dd41c08d990f221acc35b86b90852178c301878902a202cc1b7839f0372268a026c01d008a00240ca804d0e4600240a983750702068c0ca803501aa01141b4801d1b321e4435986610d4e013c27f8157071a0814046830f074a109c1f383ba809f00240a9829306d2065401a80d50e6202ec484878b0632058c44383c6809b00740228009032a1c8c46a8034803b002400e8035009a013c0b68e3d0e89013e02680450012065401a863701aa0194192404d808a1c640228009032a00d406a8065023603940fd8733118e0bbc0b78735032601b449b404580120654296815306fa0f3c1cc8159009d00d60048153032a1afc14f81f104ea00d40228283009a0f0c02c869b0d4a015c3948073031e1cba039cda90f21015e004819502a60a7c0f88035008a0a0c48580b100ae1ae4301858505262584001834505be268c08c821f19e200cc0858a6f00be06c44248c0302861fe202ccb9b00af366439487c310021f42026c00902a61afc001890b03e200d40228375052625841a2819506d2030402682d5013e212402f8015021601dc35f8035008a00240a9836903e20a0c1ba80c102ee01364b0815300060d1405f823f10cd011600481950179))) (q (ReplayFast.packedGroup 5 0x2c1c88007188a29dc0fe80090002005a005c0090002000c0a0807d098e040c0c382350012131c0c38191046e0be409a80010012201a003c0010012001c001807d0452050426381870f1e040c0c8823505f208da003c3a900a60df40b382970d02002c0008009000e0b2400682ad00260e442e882790c920e52009c37d0d020004004800d0102001c16483af14ee16140d8400d8012001c1be83a900a6059c34080010016033404e81db0a0a1742003c37d0d020ea40b383af00160034004800703c600042c281db01022bc2006c37d000200240a982468017002c006837d0d0100361ba8153072200040068009156e004c0fe8c45002f089c1358a9880230004008401386ea2adc0a980010012131c008c0650469003603e800c8017002c001807d028200242638a9b12de000406281810a4e2d7a006c009098e019c5b2400b86ea002c00080090722054c263800d0bea18541358c4503f2054c171400d8012054c2638067170d002e1be8371075e0e1c0008009020a0da40008375009616140288a9a8003004c008800d001600040a9839100121854263826b17ea011c5af8b150b1e2daa009c00b0012149c0238b6c80230de4185800d8fc600040a98009098e034406f81e880170bac1de800d002200040a983910072002c14085108017003414283af0002054c014800b00220e4400982c505822072009c23102fe073c54b40118002054c027400d80020e440068dbf0a2100362c28dbf16e200041c8800b0e02006c2c28af08017002c00081530722002406182771b7e06ec01483930a2205540068c1d002201ac09f84c702fe04ea008c5110b0a04945b8400b85d600040a983910012004416385b5034a073400580d1012d0046004800102a614340118218801f0024010898108fe01142bb4005875e1612000c001000a000c35f4005800a0da41b68009001e149c00882c709a2017402382508023000400b830b001e01341bc801104c6000c1be80cf0026128405a89e08027000400b830b0022003c026837904c600242c08021034205cc19f40118002005c185800306fa003c06786fb0056029c009804d06f200444b4834d0e06129401b40118002005c185800306fa003c06786fb0056029c0098e0d009a0de40a380e1022e123c19c85d30781003e17580050002005c18285b5128a0c2c1be836900060de40048011055a093410586a909562f445e980710af2003a008c2eb000a000400b8305053616d44a2830b081a0de40048395078a121c5ed86270c3604746e98581001f32940e940058002000c00b830b06f20024007800506fa1bec06789450b6a143400883ad01d9) (q (ReplayFast.packedGroup 4 0x24123800106fa1c6400186bf11aa000c1be8064800700140008009068600140378961000e097400183450012010c056835b0e85001e002800300de0d1414980f512c200040048007071e0e141a180431145001e002800300de0d1407a803512c200040048007041a00cc005823b021608cc02f836510921a5c30c8342801700140378961001e000c07a800d0015003e002800100120df4123400b800a001c106800300de2584019811701fa326401a800101ea0d140d1800b003e0f64069848105120024177866f0495002e002800300de001c1068961006603d4051848d1091001e002806f000603d408c84b506ea02c401a82750012001c2af800f0b5e1b946588c5303ce010c14183c300160b6c148801104060bea008c2db0c7218f45d085e102c2031c394400b800a000c07a80b10002002408980b6800f001400180f500de2584003800b052a003634b82c28017001400080090685001e002800301ea016c01a806f068a00041448123002a07d416140058012054c26381530012019c0a980051a8a2d8a002cb63000e054c54a80050015001e59d815307220354574800713860a7407b804919d20d1c01280690431001e09b8006801700040048227156e0004004818301be04d2003c00b000e00240a98a77001a131c008400d82a6) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22661 : (runProg 6 (evenMask 217) (s22661,get4 s22661 0) p22661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84) u103 103)
  have u43 := (R (R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84) u107 107)
  have u47 := (R u45 (R u43 (R u39 Z2393 39) 43) 45)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s22661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5363 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1215,Z7017,Z1215,Z1215⟩,(R u109 Z2313 109),Z3464⟩,⟨⟨(R u1 Z195 1),(R Z6042 u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1440,(R (R (R Z7445 u40 40) u80 80) u104 104),Z1440,Z1440⟩,(R u113 Z2551 113),Z3765⟩,⟨⟨(R u65 Z447 65),(R Z6394 u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1639,(R (R Z7676 u59 59) u88 88),Z1639,Z1639⟩,Z2777,Z4831⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6614 u40 40) u104 104),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1956,(R Z7830 u59 59),Z1956,Z1956⟩,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z5133 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1304 u81 81),Z7121,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 Z2331 45),Z3540⟩,⟨⟨Z286,Z6114,Z286,Z286⟩,⟨(R u93 Z1489 93),(R Z7471 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2603 113),Z3866⟩,⟨⟨(R u76 Z539 76),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1756,(R Z7728 u59 59),Z1756,Z1756⟩,(R (R Z2834 u103 103) u127 127),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z6694 u59 59),Z1042,Z1042⟩,(R (R (R u39 Z2001 39) u40 40) u47 47),(R u109 (R u93 Z3150 93) 109),(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5591,Z88,Z88⟩,⟨Z1355,(R Z7156 u59 59),Z1355,Z1355⟩,(R (R Z2458 u47 47) u64 64),Z3618⟩,⟨⟨Z332,Z6194,Z332,Z332⟩,⟨(R u29 Z1507 29),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R u76 Z611 76),Z6534,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1822,(R (R Z7773 u40 40) u104 104),Z1822,Z1822⟩,Z2868,(R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1140,(R (R Z6856 u40 40) u104 104),Z1140,Z1140⟩,Z2176,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z5212⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5982 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R (R Z7270 u40 40) u59 59) u104 104),Z1394,Z1394⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨Z361,(R (R Z6344 u59 59) u80 80),Z361,Z361⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2749,(R (R Z4787 u20 20) u84 84)⟩,⟨⟨(R Z750 u47 47),Z6576,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1860,(R (R Z7805 u40 40) u104 104),Z1860,Z1860⟩,(R u60 Z2950 60),(R (R Z5105 u14 14) u78 78)⟩,⟨⟨Z1187,Z6986,Z1187,Z1187⟩,Z2242,Z3333,(R (R Z5316 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5373 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1222 u20 20),(R (R Z7060 u40 40) u104 104),(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u109 Z2317 109),Z3471⟩,⟨⟨(R u65 Z232 65),Z6062,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z7453 u40 40) u80 80) u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2555 113),Z3799⟩,⟨⟨(R Z483 u12 12),Z6410,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7687 u59 59) u64 64) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2782,Z4854⟩,⟨⟨(R Z934 u81 81),(R (R (R Z6621 u40 40) u59 59) u104 104),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1968,(R Z7849 u59 59),Z1968,Z1968⟩,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1323,(R Z7126 u59 59),Z1323,Z1323⟩,(R u45 Z2337 45),Z3547⟩,⟨⟨(R Z295 u78 78),Z6134,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z7493 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2613 113),Z3875⟩,⟨⟨(R u76 Z546 76),Z6494,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1762 u97 97),(R (R Z7741 u40 40) u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6715,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2116 109),(R (R Z3180 u61 61) u64 64),(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5606,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1359,(R Z7192 u80 80),Z1359,Z1359⟩,Z2473,Z3633⟩,⟨⟨Z347,Z6224,Z347,Z347⟩,⟨(R u93 Z1530 93),(R (R Z7576 u59 59) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u76 Z615 76),Z6542,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1832,(R Z7780 u59 59),Z1832,Z1832⟩,(R (R Z2890 u88 88) u104 104),(R (R Z5089 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z6861 u40 40) u59 59) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2184,Z3305,Z5231⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5994,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1407,Z7363,Z1407,Z1407⟩,(R u49 Z2523 49),Z3722⟩,⟨⟨Z370,(R Z6354 u88 88),Z370,Z370⟩,⟨(R u93 Z1580 93),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2762,(R (R Z4795 u20 20) u84 84)⟩,⟨⟨(R Z774 u80 80),Z6588,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1868,(R (R (R Z7810 u40 40) u59 59) u104 104),Z1868,Z1868⟩,(R u60 Z2962 60),(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),Z6994,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u60 (R u43 Z2248 43) 60),Z3352,(R (R Z5325 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5388 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1254,Z1254⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨Z263,Z6074,Z263,Z263⟩,⟨(R u29 Z1473 29),(R (R Z7460 u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2575,Z3826⟩,⟨⟨(R u76 Z499 76),(R (R Z6420 u40 40) u104 104),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1723,(R (R Z7705 u40 40) u104 104),Z1723,Z1723⟩,Z2786,Z4874⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R Z1973 u104 104),(R u60 Z3068 60),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5511,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1344,(R Z7143 u59 59),Z1344,Z1344⟩,(R u109 Z2360 109),Z3586⟩,⟨⟨Z300,Z6148,Z300,Z300⟩,⟨(R u93 Z1497 93),Z7528,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2617 113),Z3881⟩,⟨⟨(R u76 Z594 76),Z6508,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R Z7745 u40 40) u104 104),(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,Z2844,(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1095,(R (R Z6740 u40 40) u104 104),Z1095,Z1095⟩,Z2138,Z3198,(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5659,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1383 u59 59),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R (R Z2486 u80 80) u104 104),Z3672⟩,⟨⟨(R Z351 u103 103),Z6272,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1552 u78 78),(R (R Z7609 u40 40) u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2714 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6558,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1846,(R Z7794 u59 59),Z1846,Z1846⟩,(R u113 Z2921 113),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1148,(R (R (R Z6938 u40 40) u80 80) u104 104),Z1148,Z1148⟩,Z2188,(R (R Z3312 u124 124) u127 127),Z5247⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z6013,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1411,(R Z7381 u59 59),Z1411,Z1411⟩,(R u49 Z2527 49),Z3739⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6368,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z7665 u40 40) u59 59) u88 88) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2769,Z4804⟩,⟨⟨Z787,(R Z6598 u64 64),Z787,Z787⟩,⟨(R u109 Z1905 109),(R (R (R Z7815 u40 40) u59 59) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2989,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨(R Z1199 u88 88),Z7003,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2279,Z3373,(R (R Z5336 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2325 109),Z3505⟩,⟨⟨Z276,(R Z6094 u59 59),Z276,Z276⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7466 u40 40) u59 59) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2587 49),Z3854⟩,⟨⟨Z512,(R Z6442 u59 59),Z512,Z512⟩,⟨Z1749,(R (R (R Z7710 u40 40) u59 59) u104 104),Z1749,Z1749⟩,(R u39 Z2797 39),(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6648 u59 59),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u39 Z1989 39),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1348,(R (R (R Z7150 u40 40) u59 59) u104 104),Z1348,Z1348⟩,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3614⟩,⟨⟨Z321,(R Z6162 u59 59),Z321,Z321⟩,⟨(R u29 Z1501 29),(R (R Z7541 u40 40) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2651 u20 20),Z3885⟩,⟨⟨(R u76 Z601 76),Z6522,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R Z7769 u40 40) u104 104),(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,(R (R Z2864 u40 40) u64 64),(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1114,(R (R (R Z6821 u40 40) u88 88) u104 104),Z1114,Z1114⟩,Z2156,Z3207,(R (R Z5199 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1389,Z7254,Z1389,Z1389⟩,(R u113 Z2506 113),Z3684⟩,⟨⟨Z355,(R (R (R Z6320 u40 40) u80 80) u104 104),Z355,Z355⟩,⟨(R u29 Z1556 29),(R (R Z7641 u59 59) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2737,Z4770⟩,⟨⟨Z724,(R (R Z6569 u40 40) u104 104),Z724,Z724⟩,⟨Z1853,(R (R Z7800 u40 40) u104 104),Z1853,Z1853⟩,(R u113 Z2934 113),(R (R Z5100 u14 14) u78 78)⟩,⟨⟨Z1167,(R Z6977 u88 88),Z1167,Z1167⟩,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3317,Z5283⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6026 u64 64),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u60 Z1417 60),(R (R Z7411 u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2531 49),Z3761⟩,⟨⟨(R u1 Z408 1),Z6386,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1623,(R Z7669 u88 88),Z1623,Z1623⟩,Z2773,Z4813⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z6606 u40 40) u104 104),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1943,Z7819,Z1943,Z1943⟩,(R Z2994 u124 124),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨Z1205,(R (R Z7012 u40 40) u104 104),Z1205,Z1205⟩,(R u45 Z2298 45),Z3417,(R (R Z5352 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5364 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1216,Z7019,Z1216,Z1216⟩,(R u109 Z2314 109),Z3465⟩,⟨⟨(R u65 Z221 65),Z6046,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1442 76),(R Z7446 u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2552 113),Z3767⟩,⟨⟨(R u65 Z452 65),(R Z6398 u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1645,(R (R Z7683 u59 59) u88 88),Z1645,Z1645⟩,Z2778,Z4836⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6616 u40 40) u104 104),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1957,(R Z7838 u59 59),Z1957,Z1957⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z7122,Z1307,Z1307⟩,(R u45 Z2332 45),Z3543⟩,⟨⟨Z289,Z6118,Z289,Z289⟩,⟨(R u93 Z1490 93),(R (R Z7473 u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2604 113),Z3868⟩,⟨⟨(R u76 Z541 76),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1759 u97 97),(R Z7730 u59 59),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2835 u127 127),(R (R Z5062 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z6698 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u39 Z2003 39) u47 47),(R u109 (R u93 Z3151 93) 109),(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5594,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,Z7160,Z1356,Z1356⟩,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3619⟩,⟨⟨Z334,Z6198,Z334,Z334⟩,⟨(R u29 Z1509 29),Z7546,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2677 u84 84),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6536,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1826,(R (R (R Z7774 u40 40) u59 59) u104 104),Z1826,Z1826⟩,Z2871,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1141,(R (R Z6857 u40 40) u104 104),Z1141,Z1141⟩,Z2177,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z5215⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,(R Z7304 u80 80),Z1395,Z1395⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨Z364,(R (R Z6346 u64 64) u80 80),Z364,Z364⟩,⟨(R u29 Z1567 29),(R Z7656 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2750,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨(R Z771 u80 80),Z6578,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1864,(R (R (R Z7806 u40 40) u59 59) u104 104),Z1864,Z1864⟩,Z2952,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨Z1190,Z6989,Z1190,Z1190⟩,(R u43 Z2243 43),Z3335,(R (R Z5317 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5375 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1224 u20 20),(R Z7066 u59 59),(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u109 Z2318 109),Z3488⟩,⟨⟨(R u65 Z233 65),Z6066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),(R Z7454 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2556 113),Z3800⟩,⟨⟨(R u76 Z488 76),Z6414,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7689 u40 40) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2783,Z4855⟩,⟨⟨Z936,(R (R (R Z6622 u40 40) u59 59) u104 104),Z936,Z936⟩,⟨Z1969,(R (R Z7851 u59 59) u64 64),Z1969,Z1969⟩,(R (R Z3051 u107 107) u127 127),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1327,(R (R Z7129 u40 40) u104 104),Z1327,Z1327⟩,(R u109 Z2356 109),Z3550⟩,⟨⟨(R Z297 u78 78),Z6136,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1494 93),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2614 113),Z3876⟩,⟨⟨Z555,Z6496,Z555,Z555⟩,⟨(R Z1763 u97 97),(R (R Z7742 u40 40) u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5068 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z6722,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2128 109),(R (R Z3181 u61 61) u64 64),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,(R Z7195 u80 80),Z1360,Z1360⟩,(R (R Z2483 u80 80) u104 104),Z3637⟩,⟨⟨(R Z348 u103 103),Z6254,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1531 93),(R Z7595 u59 59),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2682 49),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z6544,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1833,(R Z7785 u59 59),Z1833,Z1833⟩,(R (R Z2891 u88 88) u104 104),(R (R Z5090 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z6862 u40 40) u64 64) u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2185,Z3306,Z5233⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5998 u40 40) u104 104),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1408,(R (R Z7374 u40 40) u104 104),Z1408,Z1408⟩,(R u49 Z2524 49),Z3733⟩,⟨⟨Z380,Z6360,Z380,Z380⟩,⟨(R u93 Z1581 93),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2763,(R (R Z4797 u20 20) u84 84)⟩,⟨⟨Z776,Z6590,Z776,Z776⟩,⟨(R Z1869 u104 104),(R (R Z7812 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2978,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),Z6995,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u60 (R u43 Z2250 43) 60),Z3353,(R (R Z5328 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5399 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z7078 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨Z270,Z6082,Z270,Z270⟩,⟨(R u29 Z1475 29),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2576 49),Z3827⟩,⟨⟨(R u76 Z500 76),Z6428,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1735 u33 33),(R (R Z7706 u40 40) u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2787,Z4887⟩,⟨⟨Z979,Z6630,Z979,Z979⟩,(R Z1974 u104 104),(R u60 Z3072 60),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1345,(R (R Z7145 u40 40) u104 104),Z1345,Z1345⟩,(R u109 Z2361 109),Z3589⟩,⟨⟨(R u39 Z309 39),Z6154,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1498 93),(R (R Z7531 u40 40) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2626,Z3882⟩,⟨⟨(R u76 Z595 76),Z6512,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z7746 u40 40) u59 59) u104 104),(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z1813 u97 97) u103 103) u107 107)⟩,Z2847,(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1107,(R (R (R Z6785 u40 40) u80 80) u104 104),Z1107,Z1107⟩,Z2150,Z3202,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5734,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1384 u59 59),(R (R Z7236 u59 59) u88 88),(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R (R Z2487 u80 80) u104 104),Z3675⟩,⟨⟨(R Z352 u103 103),(R Z6286 u59 59),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1553,(R Z7636 u88 88),Z1553,Z1553⟩,(R u113 Z2719 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6562 u59 59),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1847,(R (R Z7797 u40 40) u104 104),Z1847,Z1847⟩,(R u113 Z2927 113),(R (R Z5095 u14 14) u78 78)⟩,⟨⟨Z1154,(R Z6939 u80 80),Z1154,Z1154⟩,(R u43 Z2191 43),(R (R Z3313 u124 124) u127 127),Z5256⟩⟩,⟨⟨⟨(R u76 Z172 76),Z6014,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1412,(R Z7386 u59 59),Z1412,Z1412⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z6370 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2770,Z4808⟩,⟨⟨Z797,(R Z6600 u64 64),Z797,Z797⟩,⟨(R u109 Z1906 109),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2990,(R (R Z5120 u14 14) u78 78)⟩,⟨⟨Z1200,(R (R Z7009 u40 40) u104 104),Z1200,Z1200⟩,(R u76 Z2281 76),Z3375,(R (R Z5341 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5421,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R Z7114 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2326 109),Z3506⟩,⟨⟨Z277,(R Z6098 u64 64),Z277,Z277⟩,⟨(R u93 Z1486 93),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2588 49),Z3858⟩,⟨⟨Z524,(R Z6446 u64 64),Z524,Z524⟩,⟨Z1751,(R (R (R Z7711 u40 40) u64 64) u104 104),Z1751,Z1751⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6676,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u39 Z1996 39),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5538,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,Z7152,Z1349,Z1349⟩,Z2435,Z3615⟩,⟨⟨Z328,Z6178,Z328,Z328⟩,⟨(R u29 Z1502 29),(R (R Z7542 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2660,Z3886⟩,⟨⟨(R u76 Z605 76),Z6524,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1818,(R (R Z7770 u40 40) u104 104),Z1818,Z1818⟩,(R (R Z2865 u40 40) u64 64),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1117,(R (R Z6827 u59 59) u88 88),Z1117,Z1117⟩,Z2157,Z3208,(R (R Z5204 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5954,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1390,(R (R Z7257 u40 40) u104 104),Z1390,Z1390⟩,(R u113 Z2507 113),Z3686⟩,⟨⟨Z356,(R Z6324 u80 80),Z356,Z356⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2738,Z4782⟩,⟨⟨Z729,(R (R Z6570 u40 40) u104 104),Z729,Z729⟩,⟨Z1854,(R (R (R Z7801 u40 40) u59 59) u104 104),Z1854,Z1854⟩,(R u113 Z2939 113),(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1169,(R (R Z6980 u59 59) u88 88),Z1169,Z1169⟩,(R (R (R u43 Z2212 43) u47 47) u59 59),Z3319,Z5296⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6030,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u60 Z1420 60),(R Z7419 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2532 49),Z3762⟩,⟨⟨(R u65 Z434 65),Z6388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1628 u64 64),(R Z7670 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2774,Z4815⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z6608 u40 40) u104 104),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1946 u40 40),(R Z7821 u59 59),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z2995 u124 124),(R (R Z5127 u14 14) u78 78)⟩,⟨⟨Z1209,(R (R Z7013 u40 40) u104 104),Z1209,Z1209⟩,(R u45 Z2299 45),Z3422,(R (R Z5353 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5366 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1217,Z7024,Z1217,Z1217⟩,(R u109 Z2315 109),Z3467⟩,⟨⟨(R u65 Z226 65),(R Z6054 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u76 Z1445 76),(R Z7450 u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2553 113),Z3793⟩,⟨⟨Z455,(R Z6402 u88 88),Z455,Z455⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7684 u64 64) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2780,Z4850⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6618 u40 40) u104 104),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1960,(R Z7840 u59 59),Z1960,Z1960⟩,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5441,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z7124,Z1321,Z1321⟩,(R u45 Z2334 45),Z3545⟩,⟨⟨Z292,(R Z6122 u88 88),Z292,Z292⟩,⟨(R u93 Z1491 93),(R (R Z7478 u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2605 113),Z3873⟩,⟨⟨(R u76 Z543 76),(R Z6468 u88 88),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1760 u97 97),(R (R Z7733 u40 40) u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2836 u103 103),(R (R Z5063 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z6702 u59 59),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 (R u43 Z2084 43) 45),Z3158,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1357,Z7167,Z1357,Z1357⟩,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3620⟩,⟨⟨Z340,(R (R Z6202 u40 40) u104 104),Z340,Z340⟩,⟨(R u93 Z1527 93),(R Z7562 u59 59),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z6538 u40 40) u104 104),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1827,(R (R (R Z7775 u40 40) u64 64) u104 104),Z1827,Z1827⟩,Z2877,(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R Z1142 u88 88),(R (R Z6858 u40 40) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2182,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),Z5218⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5988,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,(R (R Z7312 u40 40) u104 104),Z1396,Z1396⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3716⟩,⟨⟨Z365,(R (R Z6348 u64 64) u80 80),Z365,Z365⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7658 u59 59) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2754,(R (R Z4789 u20 20) u84 84)⟩,⟨⟨(R Z772 u80 80),Z6584,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1866 u104 104),(R (R (R Z7807 u40 40) u64 64) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z2958 60),(R (R Z5108 u14 14) u78 78)⟩,⟨⟨Z1192,Z6992,Z1192,Z1192⟩,(R u43 Z2244 43),Z3339,(R (R Z5318 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5380 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1225,(R Z7069 u80 80),Z1225,Z1225⟩,(R u109 Z2319 109),Z3489⟩,⟨⟨Z244,(R (R Z6070 u40 40) u104 104),Z244,Z244⟩,⟨(R u29 Z1469 29),(R Z7455 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2557 113),Z3811⟩,⟨⟨(R u76 Z489 76),Z6416,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7694,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2784,Z4871⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R Z6624 u40 40) u59 59) u104 104),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R Z1971 u104 104),(R u60 Z3066 60),(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5477,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1335,(R (R Z7137 u40 40) u104 104),Z1335,Z1335⟩,(R u109 Z2357 109),Z3575⟩,⟨⟨(R Z298 u78 78),(R (R Z6138 u40 40) u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z7514 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2615 113),Z3878⟩,⟨⟨(R Z564 u107 107),Z6500,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1765,(R (R Z7743 u40 40) u104 104),Z1765,Z1765⟩,Z2840,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6723 u40 40) u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2133 u97 97) u107 107),(R (R Z3182 u61 61) u64 64),(R (R Z5193 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1368,(R Z7199 u80 80),Z1368,Z1368⟩,(R Z2484 u80 80),Z3639⟩,⟨⟨(R Z349 u103 103),(R (R Z6262 u40 40) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1533 93),(R (R Z7605 u40 40) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2708 113),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z6546,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1834,(R Z7792 u59 59),Z1834,Z1834⟩,(R (R Z2892 u88 88) u104 104),(R (R Z5091 u14 14) u78 78)⟩,⟨⟨Z1146,(R Z6879 u59 59),Z1146,Z1146⟩,Z2186,Z3310,Z5240⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z6000 u40 40) u104 104),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1409,(R (R (R Z7375 u40 40) u59 59) u104 104),Z1409,Z1409⟩,(R u49 Z2525 49),Z3735⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6362,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1582 93),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2764,Z4799⟩,⟨⟨Z785,(R Z6594 u59 59),Z785,Z785⟩,⟨(R Z1870 u104 104),(R (R (R Z7813 u40 40) u59 59) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2979,(R (R Z5116 u14 14) u78 78)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7001 u40 40) u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u60 Z2254 60),Z3357,(R (R Z5329 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5401 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1281 93),(R (R Z7087 u40 40) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨(R Z271 u14 14),Z6086,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7462 u40 40) u80 80) u104 104),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2578 49),Z3829⟩,⟨⟨(R u76 Z501 76),Z6434,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1736 u33 33),(R (R Z7708 u40 40) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u63 (R u39 Z2795 39) 63),Z4894⟩,⟨⟨Z980,Z6636,Z980,Z980⟩,Z1975,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1346,(R (R Z7146 u40 40) u104 104),Z1346,Z1346⟩,(R u109 Z2363 109),Z3596⟩,⟨⟨(R u39 Z310 39),Z6156,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1499 93),(R (R Z7539 u40 40) u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2628,Z3883⟩,⟨⟨(R u76 Z599 76),Z6516,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z7747 u40 40) u64 64) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2853,(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1108,(R Z6786 u80 80),Z1108,Z1108⟩,Z2151,Z3205,(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5736,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1385 u59 59),(R (R Z7240 u40 40) u104 104),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u49 Z2490 49),Z3677⟩,⟨⟨Z353,(R (R Z6302 u80 80) u88 88),Z353,Z353⟩,⟨(R u29 Z1554 29),(R Z7637 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2731,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6564 u59 59),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1848,(R (R Z7798 u40 40) u104 104),Z1848,Z1848⟩,(R u113 Z2928 113),(R (R Z5097 u14 14) u78 78)⟩,⟨⟨Z1155,(R (R Z6951 u40 40) u104 104),Z1155,Z1155⟩,(R u43 Z2198 43),(R Z3314 u127 127),Z5264⟩⟩,⟨⟨⟨Z174,Z6018,Z174,Z174⟩,⟨Z1413,(R Z7395 u59 59),Z1413,Z1413⟩,(R u49 Z2529 49),Z3758⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z6378,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1604 u127 127),(R Z7667 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2771,Z4809⟩,⟨⟨(R (R Z798 u12 12) u14 14),(R (R Z6602 u40 40) u104 104),(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R (R Z7817 u40 40) u59 59) u64 64) u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2991,(R (R Z5122 u14 14) u78 78)⟩,⟨⟨Z1203,(R (R Z7010 u40 40) u104 104),Z1203,Z1203⟩,(R u76 Z2283 76),Z3382,(R (R Z5345 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R (R Z7116 u59 59) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2328 109),Z3531⟩,⟨⟨Z283,(R Z6110 u80 80),Z283,Z283⟩,⟨(R u93 Z1487 93),(R Z7468 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2591 49),Z3860⟩,⟨⟨(R u43 Z531 43),(R Z6452 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1752,(R Z7716 u59 59),Z1752,Z1752⟩,Z2817,(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6690,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R u60 Z3078 60) u64 64),(R (R Z5160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5544,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z7154,Z1353,Z1353⟩,Z2448,Z3616⟩,⟨⟨Z329,Z6180,Z329,Z329⟩,⟨(R u29 Z1504 29),(R (R Z7543 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2666,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u76 Z606 76),(R Z6528 u59 59),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1820,(R (R Z7771 u40 40) u104 104),Z1820,Z1820⟩,(R (R Z2866 u40 40) u64 64),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1131,(R (R Z6840 u40 40) u104 104),Z1131,Z1131⟩,Z2159,Z3209,(R (R Z5206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5970 u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,(R (R Z7266 u40 40) u104 104),Z1391,Z1391⟩,(R u113 Z2508 113),Z3688⟩,⟨⟨Z358,(R Z6328 u80 80),Z358,Z358⟩,⟨(R u29 Z1564 29),(R Z7648 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2742,(R (R Z4784 u20 20) u84 84)⟩,⟨⟨(R Z747 u47 47),(R (R Z6572 u40 40) u104 104),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1858,(R (R Z7803 u40 40) u104 104),Z1858,Z1858⟩,Z2942,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1172,(R (R Z6984 u40 40) u104 104),Z1172,Z1172⟩,(R (R (R u43 Z2214 43) u47 47) u59 59),Z3320,(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6034,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u60 Z1426 60),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2549 113),Z3763⟩,⟨⟨(R u65 Z440 65),Z6390,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1629 u64 64),(R (R Z7671 u59 59) u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2775,Z4822⟩,⟨⟨Z926,(R (R Z6610 u40 40) u104 104),Z926,Z926⟩,⟨(R Z1948 u40 40),Z7823,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2996 u124 124),(R (R Z5129 u14 14) u78 78)⟩,⟨⟨Z1210,(R (R (R Z7014 u40 40) u59 59) u104 104),Z1210,Z1210⟩,(R u45 Z2306 45),Z3460,(R (R Z5358 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5369 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1221,(R Z7033 u64 64),Z1221,Z1221⟩,(R u109 Z2316 109),Z3470⟩,⟨⟨(R u65 Z227 65),Z6058,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1451 76),(R (R Z7452 u64 64) u80 80),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2554 113),Z3794⟩,⟨⟨Z459,Z6408,Z459,Z459⟩,⟨(R Z1655 u80 80),(R (R Z7685 u59 59) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2781,Z4852⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z6620 u40 40) u104 104),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1967,(R (R Z7842 u59 59) u64 64),Z1967,Z1967⟩,(R (R Z3049 u107 107) u124 124),(R (R Z5138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,Z7125,Z1322,Z1322⟩,(R u45 Z2335 45),Z3546⟩,⟨⟨(R Z294 u78 78),Z6130,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z7485 u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2612 113),Z3874⟩,⟨⟨(R u76 Z544 76),(R Z6472 u88 88),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1761 u97 97),(R Z7739 u59 59),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z6704 u59 59),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2115 109),(R (R Z3179 u61 61) u64 64),(R (R Z5183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5601,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,(R Z7170 u59 59),Z1358,Z1358⟩,Z2467,Z3632⟩,⟨⟨Z343,(R (R Z6204 u40 40) u104 104),Z343,Z343⟩,⟨(R u93 Z1528 93),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2679 u84 84) u124 124),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z6540 u40 40) u104 104),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1828,Z7776,Z1828,Z1828⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5088 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6860 u40 40) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2183,Z3304,Z5223⟩⟩,⟨⟨⟨Z141,Z5990,Z141,Z141⟩,⟨Z1406,(R (R Z7341 u59 59) u88 88),Z1406,Z1406⟩,Z2522,Z3719⟩,⟨⟨Z367,Z6350,Z367,Z367⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2757,(R (R Z4792 u20 20) u84 84)⟩,⟨⟨(R Z773 u80 80),Z6586,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1867 u104 104),(R (R Z7808 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z2959 60),(R (R Z5111 u14 14) u78 78)⟩,⟨⟨Z1193,(R (R Z6993 u40 40) u104 104),Z1193,Z1193⟩,(R u60 (R u43 Z2245 43) 60),Z3351,(R (R Z5323 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5383 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1226 u20 20),(R (R Z7070 u80 80) u88 88),(R Z1226 u20 20),(R Z1226 u20 20)⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨Z247,(R (R Z6072 u40 40) u104 104),Z247,Z247⟩,⟨(R u29 Z1470 29),(R Z7458 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨Z495,(R (R Z6418 u40 40) u104 104),Z495,Z495⟩,⟨Z1712,(R (R Z7697 u40 40) u104 104),Z1712,Z1712⟩,Z2785,Z4872⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R Z6626 u40 40) u64 64) u104 104),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z1972 u104 104),(R u60 Z3067 60),(R (R Z5144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5479,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1337,Z7138,Z1337,Z1337⟩,(R u109 Z2358 109),Z3581⟩,⟨⟨(R Z299 u78 78),(R (R Z6140 u40 40) u104 104),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z7523 u40 40) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2616 113),Z3880⟩,⟨⟨(R u76 Z593 76),(R (R Z6504 u40 40) u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u43 (R u39 Z1770 39) 43),(R (R Z7744 u40 40) u104 104),(R u43 (R u39 Z1770 39) 43),(R u43 (R u39 Z1770 39) 43)⟩,Z2841,(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R Z1091 u81 81),Z6724,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2136,Z3195,(R (R Z5194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5634,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1382 u59 59),(R (R Z7207 u40 40) u104 104),(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R (R Z2485 u80 80) u104 104),Z3641⟩,⟨⟨(R Z350 u103 103),(R (R Z6264 u40 40) u104 104),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1535 93),(R (R Z7608 u40 40) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2713 113),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z618,Z6554,Z618,Z618⟩,⟨Z1838,(R Z7793 u64 64),Z1838,Z1838⟩,Z2893,(R (R Z5092 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6893 u40 40) u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2187,(R (R Z3311 u124 124) u127 127),Z5245⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6006,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1410,Z7377,Z1410,Z1410⟩,(R u49 Z2526 49),Z3738⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6366,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1590 93),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2768,Z4802⟩,⟨⟨Z786,(R Z6596 u59 59),Z786,Z786⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2982,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R Z1198 u88 88),Z7002,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u60 Z2259 60),Z3359,(R (R Z5330 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5413 u20 20) u84 84),Z35,Z35⟩,⟨(R u93 Z1286 93),(R (R Z7099 u40 40) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨(R Z273 u14 14),Z6090,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1484 93),(R (R (R Z7465 u40 40) u80 80) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R Z510 u78 78),Z6438,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1737 u33 33),(R (R Z7709 u40 40) u104 104),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u63 Z2796 63),Z4899⟩,⟨⟨Z981,Z6644,Z981,Z981⟩,(R Z1976 u104 104),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1347,(R (R Z7148 u40 40) u104 104),Z1347,Z1347⟩,(R u109 Z2412 109),Z3613⟩,⟨⟨(R u39 Z320 39),Z6158,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1500,(R (R Z7540 u40 40) u104 104),Z1500,Z1500⟩,(R u60 Z2645 60),Z3884⟩,⟨⟨(R u76 Z600 76),Z6520,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1815 u97 97) u107 107),(R Z7764 u59 59),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,(R (R Z2861 u40 40) u64 64),(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1111,(R (R Z6798 u40 40) u104 104),Z1111,Z1111⟩,Z2152,Z3206,(R (R Z5198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5772,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1388,(R (R Z7249 u40 40) u104 104),Z1388,Z1388⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3680⟩,⟨⟨Z354,(R Z6316 u80 80),Z354,Z354⟩,⟨(R u29 Z1555 29),(R Z7640 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1852,(R (R Z7799 u40 40) u104 104),Z1852,Z1852⟩,(R u113 Z2933 113),(R (R Z5098 u14 14) u78 78)⟩,⟨⟨Z1158,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1158,Z1158⟩,(R u43 Z2204 43),(R (R Z3315 u124 124) u127 127),Z5266⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6022 u59 59),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1414,(R (R (R Z7403 u40 40) u80 80) u104 104),Z1414,Z1414⟩,(R u49 Z2530 49),Z3759⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6382,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1606,(R Z7668 u88 88),Z1606,Z1606⟩,Z2772,Z4811⟩,⟨⟨Z883,(R (R Z6604 u40 40) u104 104),Z883,Z883⟩,⟨Z1924,Z7818,Z1924,Z1924⟩,(R Z2993 u124 124),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨Z1204,(R (R Z7011 u40 40) u104 104),Z1204,Z1204⟩,(R u76 Z2286 76),Z3413,(R (R Z5350 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1299 93),(R (R Z7120 u40 40) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2330 45),Z3536⟩,⟨⟨Z285,(R Z6112 u80 80),Z285,Z285⟩,⟨(R u93 Z1488 93),(R Z7470 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2602 113),Z3861⟩,⟨⟨(R Z533 u12 12),(R Z6460 u88 88),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1755,(R Z7721 u59 59),Z1755,Z1755⟩,Z2820,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),(R Z6693 u59 59),(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R (R u39 Z1999 39) u40 40) u47 47),(R u109 (R u93 Z3141 93) 109),(R (R Z5161 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5588,Z87,Z87⟩,⟨Z1354,Z7155,Z1354,Z1354⟩,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3617⟩,⟨⟨Z331,Z6192,Z331,Z331⟩,⟨(R u29 Z1505 29),(R (R (R Z7544 u40 40) u59 59) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2675 u124 124),(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u76 Z607 76),(R Z6530 u64 64),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1821,(R (R Z7772 u40 40) u104 104),Z1821,Z1821⟩,Z2867,(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1139,(R (R Z6848 u40 40) u104 104),Z1139,Z1139⟩,Z2164,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z5211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5974,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R (R Z7269 u40 40) u104 104),Z1393,Z1393⟩,(R u113 Z2511 113),Z3707⟩,⟨⟨Z359,(R Z6336 u80 80),Z359,Z359⟩,⟨(R u29 Z1565 29),(R (R Z7650 u59 59) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2748,(R (R Z4785 u20 20) u84 84)⟩,⟨⟨(R Z748 u47 47),Z6574,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1859,(R (R Z7804 u40 40) u104 104),Z1859,Z1859⟩,Z2946,(R (R Z5104 u14 14) u78 78)⟩,⟨⟨Z1186,Z6985,Z1186,Z1186⟩,(R (R (R u43 Z2215 43) u47 47) u59 59),Z3328,(R (R Z5314 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6038,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z7430 u80 80) u88 88),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u113 Z2550 113),Z3764⟩,⟨⟨(R u65 Z446 65),Z6392,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u64 64),(R Z7675 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2776,Z4824⟩,⟨⟨Z927,(R (R Z6612 u40 40) u104 104),Z927,Z927⟩,⟨Z1949,(R Z7828 u59 59),Z1949,Z1949⟩,(R Z2998 u124 124),(R (R Z5131 u14 14) u78 78)⟩,⟨⟨Z1211,Z7016,Z1211,Z1211⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3463,(R (R Z5359 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22661 ok22661)
