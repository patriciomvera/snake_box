import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 1144046257687216240) (lf 125355399856260) (lf 125355399856260)) (node (lf 12819226783) (lf 9371864819434403758126) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 9731907719) (lf 3178881) (lf 9731907719) (lf 9731907719)) (node (lf 130304007577741) (lf 123154966773776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 91268994875406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 963857187447791646) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 8265105198911463276568) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798002144061571270) (lf 1071941932861472780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 134151425392676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759301653) (lf 131952334995508) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 7895990184446622285868) (lf 3825655861) (lf 3825655861)) (node (lf 123709958095056) (lf 792723704772952100) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440913) (lf 792723702961012772) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 3825606695) (lf 711647909451644944) (lf 3825606695) (lf 3825606695)) (node (lf 106115624304816) (lf 1080963973643681844) (lf 106115624304816) (lf 106115624304816)) (node (lf 1941613) (lf 792708309798223880) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 8855401037858544992332) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107185) (lf 91269397528596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422740499) (lf 864785697394393132) (lf 3422740499) (lf 3422740499)) (node (lf 7717953587) (lf 7084333437505344225310) (lf 7717953587) (lf 7717953587)) (node (lf 14564384921) (lf 1107970730014720014) (lf 14564384921) (lf 14564384921)) (node (lf 135255501242552) (lf 130853695766576) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 119307280507017) (lf 1080971125167358006) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1098969577134391334) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786848186376) (lf 9371720687753653223440) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 13758931077) (lf 17046683700) (lf 13758931077) (lf 13758931077)) (node (lf 15906676909) (lf 91268860657676) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 89620398637080) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 8264925054926368129048) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 698136016694919176) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 9002749779680795328532) (lf 16443662547) (lf 16443662547))) (node (node (lf 10000416900) (lf 864786796906020910) (lf 10000416900) (lf 10000416900)) (node (lf 93091568025198314593222676) (lf 7527091324072197799966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728667) (lf 10403102742) (lf 1728667) (lf 1728667)) (node (lf 140204243271902) (lf 118760544075846) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 19059408916) (lf 1144019869408149568) (lf 19059408916) (lf 19059408916)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 972878684984377400) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 9076770976141740277840) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764917767) (lf 3228023) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 7084369458605781860368) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637995657) (lf 8855355989767643299894) (lf 15637995657) (lf 15637995657)) (node (lf 140203907735727) (lf 747674512547692556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622097) (lf 8855256894083166552088) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852466197) (lf 85221279006728) (lf 7852466197) (lf 7852466197)) (node (lf 13798732086116386390102) (lf 108861718052886) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985504407) (lf 105557411659811) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 9371864810638310735902) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587351) (lf 11812429872) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 130857453863016) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 1071975468972752984) (lf 7047274535) (lf 7047274535)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3539277) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 6346364587667236257808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 70922862534705) (lf 139649654702126) (lf 70922862534705) (lf 70922862534705)) (node (lf 1908967) (lf 135249057988616) (lf 1908967) (lf 1908967))) (node (node (lf 10268844169) (lf 734173610343907344) (lf 10268844169) (lf 10268844169)) (node (lf 6936768500368374268044) (lf 9372026932528314974224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 70926084186217) (lf 118756785979406) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 97316510998665) (lf 1080953531370700830) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607917) (lf 9372026936926361485336) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 10403037198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896665) (lf 101166210285606) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759285257) (lf 139646432993332) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 819749693805723692) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 972867689868099620) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 1044925282094219300) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 86871082516496) (lf 7046897703) (lf 7046897703)) (node (lf 581699) (lf 963875879145439284) (lf 581699) (lf 581699)) (node (lf 13429734148749316948012) (lf 78074720927756) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 7527046284777389129752) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 114359142055956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177395601554) (lf 8264925058224903012382) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778323) (lf 9933119508) (lf 778323) (lf 778323)) (node (lf 16376496348) (lf 114361557975096) (lf 16376496348) (lf 16376496348))) (node (node (lf 119309428007049) (lf 918839888039215168) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007679) (lf 105564659515436) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 882802294390292528) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 828759097049808944) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 7527055287578597376016) (lf 7181017131) (lf 7181017131)) (node (lf 1468229558381068294) (lf 1080987063388209204) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 69826572574827) (lf 108861046964236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961448974183116652550) (lf 878307490654584856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 864774695634239512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079633) (lf 738675560167014408) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 792714906867990548) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 11677491246) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 8855256897381701435422) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843421) (lf 792718756635082774) (lf 1843421) (lf 1843421)) (node (lf 1148553160883421374) (lf 13288603718) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1288063580368977934) (lf 13691805772) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 101165472677944) (lf 16443580645) (lf 16443580645)) (node (lf 3473717) (lf 1062963869859545168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 8855256889685120040976) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564237449) (lf 131953610063926) (lf 14564237449) (lf 14564237449)) (node (lf 9372026984762366017710) (lf 7969786150348663422988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898509) (lf 89620801290270) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 7896071238244798824472) (lf 3288702993) (lf 3288702993)) (node (lf 1531287650886631444) (lf 698140415009931276) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 13798732086115580952630) (lf 135249997512726) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118208171532435) (lf 112155286732835) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 139648580960286) (lf 135802102669463) (lf 135802102669463)) (node (lf 70925010329689) (lf 13288824902) (lf 70925010329689) (lf 70925010329689)) (node (lf 3178761) (lf 15838740588) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 17046986878) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 8855256906177794457646) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 7084234350616960499728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806492703664705601584) (lf 8855446057362144362542) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925227) (lf 7969732104954111623176) (lf 1925227) (lf 1925227))) (node (node (lf 5033287691) (lf 878296495001272336) (lf 5033287691) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 8855446067257749012544) (lf 59928820162629) (lf 59928820162629)) (node (lf 70926084186161) (lf 135249460641806) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 792713258540826760) (lf 1144001175226966046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564880044) (lf 7084324430306089467934) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5973401625) (lf 828747553117241358) (lf 5973401625) (lf 5973401625)) (node (lf 16577667257) (lf 127554489745446) (lf 16577667257) (lf 16577667257))) (node (node (lf 10330428896601853558792) (lf 12215148598) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 963864884029063212) (lf 4362543129) (lf 4362543129)) (node (lf 942183) (lf 1107975678689460260) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 7969786164642314584102) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 7046832165) (lf 6420241635954756255760) (lf 7046832165) (lf 7046832165)) (node (lf 1630403) (lf 13690830900) (lf 1630403) (lf 1630403)) (node (lf 15906726093) (lf 6789068428839538032652) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787525) (lf 1080971122617221136) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 8855211858086892765208) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 131956428636256) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 130851816718356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 204821) (lf 1008900885470511148) (lf 204821) (lf 204821)) (node (lf 64324987412517) (lf 864777994169122846) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 792718756500865044) (lf 1827037) (lf 1827037)) (node (lf 134156258083004) (lf 12349079608) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751533025017898) (lf 9371810775139363586092) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990851) (lf 1044931880975925296) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 972874285125926960) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 9371729694952907980816) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503521126143666995246) (lf 129751768203276) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96216999387271) (lf 10201096216) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 1008889885857579032) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 882790748243132424) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007283) (lf 8560262109091584475156) (lf 2007283) (lf 2007283))) (node (node (lf 47830836371475) (lf 1008913530592428078) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 7896071241543333707806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523620447) (lf 972862741730230294) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 134154378182736) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10551960982613777367054) (lf 1144026466477916236) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 864786790262145070) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 107762542444612) (lf 15906676901) (lf 15906676901)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 8265006115321614434320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077577) (lf 9371909859828724056118) (lf 15638077577) (lf 15638077577)) (node (lf 1144045712696983726) (lf 828739305840508940) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 26939175837705) (lf 819741998096760862) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 112160387203096) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 747682759690207244) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 101166076067876) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 426019) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 8855446048566051340318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 15838961772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 16375611508) (lf 3195149) (lf 3195149))) (node (node (lf 3557138469) (lf 1008923977362178134) (lf 3557138469) (lf 3557138469)) (node (lf 8523341855) (lf 7896071250339426730030) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 8855121781696298680336) (lf 3288653861) (lf 3288653861)) (node (lf 106115557171377) (lf 918834384642424884) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726059) (lf 747672313524437000) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 7895918115857467949080) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 123158993305676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 70926083956785) (lf 82473304375316) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 936845489248256136) (lf 94562496708652) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1080969475564863632) (lf 8264916051025648255006) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272279) (lf 972862741193359374) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 107763951239216) (lf 15638143161) (lf 15638143161))) (node (node (lf 10330573028832560971784) (lf 1008906383028650038) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 7084369473998944649260) (lf 12953526425) (lf 12953526425)) (node (lf 942147) (lf 828753601303609382) (lf 942147) (lf 942147)) (node (lf 3473693) (lf 7674674288259443916838) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 3825606665) (lf 7527046280379342618640) (lf 3825606665) (lf 3825606665)) (node (lf 55530505150469) (lf 1144026463994478644) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175177933) (lf 666609719254876172) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 774708756306296856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 7084333434206809341976) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 9371954913417183887446) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085497268139327664) (lf 6493992585651732906004) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83572884127876) (lf 1144008871808360492) (lf 83572884127876) (lf 83572884127876)) (node (lf 93089501971846011145191444) (lf 1008893184392462366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 972862741596012564) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747966) (lf 130855037943876) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269907) (lf 963877535526600768) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 8855355984270085161004) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 96767426166832) (lf 7315726437) (lf 7315726437)) (node (lf 3522861) (lf 1044936277210497080) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 9664102416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077639) (lf 9371810780636921724982) (lf 15638077639) (lf 15638077639)) (node (lf 140203907735787) (lf 6493992581253686394892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 711647915559436422) (lf 1080947480969371672) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695688749) (lf 7527091320773662916632) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771729391762) (lf 1044920334828765192) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826975260727) (lf 972858891963138068) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84023517546404981246148614) (lf 1144021519413788718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 112160789856286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523603999) (lf 1107970730551590934) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 1008901980485484590) (lf 1581245) (lf 1581245)) (node (lf 9003074085041038983332) (lf 1107994370387132486) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473723))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 8265060158517142978576) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476048404616) (lf 112163071557696) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129856946257) (lf 972854493916626956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035244958226898321416) (lf 918823944785068062) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 117657945423896) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 891797947766325260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 118758262374436) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 117653516083252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179345) (lf 1269888) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 747687706687225892) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565637) (lf 1144031966183538774) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 112161863598126) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 90169080578056) (lf 16577781959) (lf 16577781959)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1144046255204073539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 117659421818926) (lf 17114325167) (lf 17114325167)) (node (lf 1621357445551800420) (lf 118756383326216) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 84122371432581) (lf 3244417) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 131951059927056) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 117660629778496) (lf 5167996939) (lf 5167996939)) (node (lf 70926084202577) (lf 96766553096206) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 97316511015053) (lf 963877533244899358) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607919) (lf 8855401009271242670104) (lf 132504104607919) (lf 132504104607919)) (node (lf 8191327264458147414166) (lf 1107970729880502284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 135250937036836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 131948912074804) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 8264925065921484406828) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709958062288) (lf 828752501791981604) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457297) (lf 828752499980042276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 6715326490739862650896) (lf 3288653833) (lf 3288653833)) (node (lf 106115624272048) (lf 1144014369366392884) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129722662989) (lf 7969822176946659196936) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3020005381) (lf 10939924496) (lf 3020005381) (lf 3020005381)) (node (lf 61026049777679) (lf 774702702281457688) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 9371909871923351961676) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074449) (lf 96766955749396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 7527055295275178770462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843417) (lf 85221681659918) (lf 1843417) (lf 1843417)) (node (lf 134155989614776) (lf 135251742343216) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 119309428007063) (lf 1144014371850010678) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007677) (lf 8855256905078282829868) (lf 1007677) (lf 1007677)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 7231952435987167510576) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 783705503489703952) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 1008923970718318644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 96766418878476) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603766799) (lf 83567380430872) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 8855220865286147522584) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 698139315229851656) (lf 16174948557) (lf 16174948557)) (node (lf 16443662515) (lf 9076536755975767752724) (lf 16443662515) (lf 16443662515))) (node (node (lf 10201768068) (lf 918829992434565166) (lf 10201768068) (lf 10201768068)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 10067337238) (lf 1663131) (lf 1663131)) (node (lf 140204243271870) (lf 127556637229126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 19059408908) (lf 1144019866924638272) (lf 19059408908) (lf 19059408908)) (node (lf 1466523) (lf 139649520484396) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 8707908152260916215888) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 7527091316375616405520) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077637) (lf 9371864823832450269238) (lf 15638077637) (lf 15638077637)) (node (lf 140203773485231) (lf 6789194529629104635916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 783715955963707422) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 9371765728147973521432) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852302357) (lf 698136016963354636) (lf 7852302357) (lf 7852302357)) (node (lf 13798732086116386390070) (lf 118757322850326) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171548823) (lf 105564055535668) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038111) (lf 11812167728) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 135255500439656) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 100067235512366) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 1108004265991782488) (lf 7986864231) (lf 7986864231)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 6420151563962208682000) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 8265105211006091182126) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145189) (lf 9127854088) (lf 16175145189) (lf 16175145189))) (node (node (lf 684626317392527492) (lf 878288798419763216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 6346391613663047041048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 127552879132686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697043081) (lf 1080950779504255006) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030833297) (lf 6420241643651337650206) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896633) (lf 107763280150566) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945329673) (lf 139651063988276) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543157) (lf 864785690750517292) (lf 4362543157) (lf 4362543157)) (node (lf 827459) (lf 1044925283906158628) (lf 827459) (lf 827459)) (node (lf 3326231) (lf 9003074047650059616292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 8264852992934283558928) (lf 7046750217) (lf 7046750217)) (node (lf 614467) (lf 1008911876090232884) (lf 614467) (lf 614467)) (node (lf 13429734148748914294828) (lf 81373255860236) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 95117487743115) (lf 1008895936393117712) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 94568200896536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 123159664394326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 118757188632596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 8855220868584682405918) (lf 31339638579237) (lf 31339638579237)) (node (lf 778315) (lf 738675560972320788) (lf 778315) (lf 778315)) (node (lf 16376496316) (lf 118759604551736) (lf 16376496316) (lf 16376496316))) (node (node (lf 828746454143238280) (lf 918841539252813888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 8560226095687728234544) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 3154468875) (lf 95667175669776) (lf 3154468875) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 1144037459110920244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574823) (lf 114358605185036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 87420906365067) (lf 918817891968114712) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 918817891967991832) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206673) (lf 747682759421771784) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 7969822183543728963604) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258023) (lf 9371765731446508404766) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810637) (lf 828747553654112278) (lf 1810637) (lf 1810637)) (node (lf 70927023743073) (lf 118761215164496) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1288081172555022350) (lf 963882476215304259) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 9371765723749927010320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15637979273) (lf 139650191573046) (lf 15637979273) (lf 15637979273)) (node (lf 1080995317913796782) (lf 8560081960708442816524) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854089) (lf 86865915314206) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703085) (lf 8265006119719660945432) (lf 7583703085) (lf 7583703085)) (node (lf 1531287650483863572) (lf 10403020812) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 113039213249465437307715638) (lf 10067378198) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100615985488007) (lf 112161125400628) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 8265105202209998159902) (lf 135801968418967) (lf 135801968418967)) (node (lf 70925010329681) (lf 13959913552) (lf 70925010329681) (lf 70925010329681)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 7526956208386795044880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664705568816) (lf 9371954891426951331886) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449976939) (lf 738665114269679624) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 783705503086960656) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 7084261376612771282968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926084153425) (lf 9530507278) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 936828446616682632) (lf 1144021518340046878) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080961229026328720) (lf 7527046288075924013086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348761) (lf 882790748645785614) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580633) (lf 130853024677926) (lf 16443580633) (lf 16443580633))) (node (node (lf 10330573011789929414664) (lf 12214362166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 1008900880973856812) (lf 106115288719513) (lf 106115288719513)) (node (lf 843843) (lf 90170356400164) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 8560081975002093977638) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 774698304234946576) (lf 3825508361) (lf 3825508361)) (node (lf 1663171) (lf 963882476215304244) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 7674512144379207122956) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552868493) (lf 1143993478645571600) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221931) (lf 9371720692151699734552) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192781) (lf 139653010145376) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 134150351650836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3556974613) (lf 1080958479508570156) (lf 3556974613) (lf 3556974613)) (node (lf 31339638464533) (lf 918821190502875166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 828747553519894548) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850667656) (lf 13087801408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 1071953478740197424) (lf 1990819) (lf 1990819)) (node (lf 3440941) (lf 1044931879163985968) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 819734300642934800) (lf 15772000427) (lf 15772000427)) (node (lf 14027382981) (lf 7896071254737473241142) (lf 14027382981) (lf 14027382981)) (node (lf 13503584177088541573166) (lf 130851279847436) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719405) (lf 1080947480969248792) (lf 3288719405) (lf 3288719405)) (node (lf 712787) (lf 891797947497889800) (lf 712787) (lf 712787)) (node (lf 2007269) (lf 8707836061681529323540) (lf 2007269) (lf 2007269))) (node (node (lf 30238650327047) (lf 1080959579020197934) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338079) (lf 1044920335768289302) (lf 6510338079) (lf 6510338079)) (node (lf 1729453183866896480) (lf 135253889826896) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 105014031999119) (lf 1144026463994478659) (lf 105014031999119) (lf 105014031999119)) (node (lf 499765) (lf 918829986595897390) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 972886381565771846) (lf 16443547845) (lf 16443547845)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 8855301925681393827856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143113) (lf 8855446061760190873654) (lf 15638143113) (lf 15638143113)) (node (lf 1974385) (lf 8560226075896518934540) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 878301993499017246) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 7896125281440327368728) (lf 4362477585) (lf 4362477585)) (node (lf 65426915254295) (lf 792718755963994124) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 107763145932836) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 1335348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 9371954882630858309662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922200) (lf 15973179502) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301))) (node (node (lf 3557072901) (lf 1080981565829988419) (lf 3557072901) (lf 3557072901)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 78074452492296) (lf 16577847527) (lf 16577847527)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 9371630615761105649680) (lf 3825524773) (lf 3825524773)) (node (lf 869299194305118384) (lf 12214255668) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943819) (lf 6789194527430081380360) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005387) (lf 864770297789153296) (lf 3020005387) (lf 3020005387)) (node (lf 61026184060967) (lf 8264852997332330070040) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 131955086458956) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 111225344864161882050265136) (lf 6124994653782087483412) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936845489248239752) (lf 107213926858796) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1044920335231418382) (lf 15101272279) (lf 15101272279)) (node (lf 135256306680024) (lf 114361021104176) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 7527091331768779194412) (lf 105565532897432) (lf 105565532897432)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 828753599491670054) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 7046897713) (lf 94567664025616) (lf 7046897713) (lf 7046897713)) (node (lf 6778560517) (lf 14362001460) (lf 6778560517) (lf 6778560517)) (node (lf 16175177901) (lf 82472767504396) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401546) (lf 774702703288090648) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221903) (lf 7527055291976643887128) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791060496) (lf 9372026971011221946454) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986913395) (lf 6789140490831622602772) (lf 7986913395) (lf 7986913395))) (node (node (lf 83572884127876) (lf 95668450787374) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 1080950779504132126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 134153572876356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1269899) (lf 1008911880586788928) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 882806692436803640) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 936856483223175236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 1008885487811067920) (lf 1417261) (lf 1417261)) (node (lf 14027382921) (lf 112162400469046) (lf 14027382921) (lf 14027382921)) (node (lf 132507192090799) (lf 8707601870102859120652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783705509597364358) (lf 1080971123154092056) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477615) (lf 100065759117336) (lf 4362477615) (lf 4362477615)) (node (lf 7852466259) (lf 1071941932593037320) (lf 7852466259) (lf 7852466259)) (node (lf 69826975162455) (lf 90170020102166) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 87421443301523) (lf 100066497314868) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 7896125284738862252062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321431) (lf 85222218530838) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 134154915053656) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548461) (lf 1080959575597154350) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 108862054072390) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 1677795333) (lf 3473791) (lf 1677795333) (lf 1677795333)) (node (lf 103915728511141) (lf 8855355968876922372112) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874094915720) (lf 7896125303430559924288) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129856946225) (lf 1044912087954685964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605750796) (lf 10940039198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783085) (lf 123155503644696) (lf 106114751783085) (lf 106114751783085)) (node (lf 103366625961301253300994070) (lf 936833944040112140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 127554355527716) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 117660831105076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7084333445201925619756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764496) (lf 1048699) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 6789194542823244169252) (lf 3326223) (lf 3326223))) (node (node (lf 94569074278532) (lf 1080987066810892384) (lf 94569074278532) (lf 94569074278532)) (node (lf 12819292335) (lf 7896125293534955274286) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (lf 3260743))))) (node (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 123156980039726) (lf 17114325151) (lf 17114325151)) (node (lf 16175145191) (lf 127552476479496) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731907717) (lf 684626312694005776) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884133) (lf 139647641436176) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328511995280900106) (lf 123158187999296) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 70926084202545) (lf 101164599672846) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 97316511015049) (lf 1008895937332641822) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849681) (lf 9371909843336049639448) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571222) (lf 85221547442188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 11006902308) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346057) (lf 131954482479156) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 8855220876281263800364) (lf 4362543159) (lf 4362543159)) (node (lf 123709823844560) (lf 882795697320525860) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490065) (lf 8560181053094384680996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 7084261372214724771856) (lf 7046832167) (lf 7046832167)) (node (lf 106115490054320) (lf 918839882200645684) (lf 106115490054320) (lf 106115490054320)) (node (lf 62129722466349) (lf 8560262102494514708488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167489029) (lf 9664225296) (lf 5167489029) (lf 5167489029)) (node (lf 91276186993368266130636814) (lf 6715389545532692463640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 8855446073854818779212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 101165002326036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 918828887084392492) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 698140415546802196) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 11812208688) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 1144014369366499382) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 9371765739143089799212) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 1107976778201088038) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 7969822198936891752496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 6715398548333900709904) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1080981565829988404) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 101164465455116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 107212584681496) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 9371729699350954491928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 698140414741495816) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 738671711339446292) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 11677319203) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 7896026205547059920926) (lf 65424767508531) (lf 65424767508531)) (node (lf 999920077649821850) (lf 738675561106538518) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 140204243140798) (lf 134153707094086) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 156134677839884) (lf 13691543628) (lf 156134677839884) (lf 156134677839884)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 107598678076773038304034852) (lf 1071957876786708536) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 8781695128555888640080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 100065222246416) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027366537) (lf 117659958689846) (lf 14027366537) (lf 14027366537)) (node (lf 140203773452463) (lf 7231916387398939181068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 783713201077731358) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 7527136356769936703512) (lf 62125695688721) (lf 62125695688721)) (node (lf 1531287650886631492) (lf 698139315498287116) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 13798732086116386258998) (lf 127553416003606) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100615582834823) (lf 105557613084724) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587295) (lf 12349300792) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 15570305128) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 7896026214343152943150) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 118755846742104) (lf 7449927751) (lf 7449927751)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 684626311687372816) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 8855401021365870575662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908965) (lf 6493992579054663139336) (lf 1908965) (lf 1908965))) (node (node (lf 1138699) (lf 774708755769425936) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 6420178589958019465240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695729) (lf 129751902421006) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559501) (lf 1080971123556745246) (lf 114910844559501) (lf 114910844559501)) (node (lf 132504104607889) (lf 774706000816341022) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 747682759824424974) (lf 1777753) (lf 1777753)) (node (lf 16577798361) (lf 114360350015526) (lf 16577798361) (lf 16577798361))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 918828887084269612) (lf 35737953542169) (lf 35737953542169)) (node (lf 827427) (lf 1071946881670430756) (lf 827427) (lf 827427)) (node (lf 3375385) (lf 1098968477622763556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 3825606693) (lf 8855148803294062952464) (lf 3825606693) (lf 3825606693)) (node (lf 680003) (lf 1080969471201902644) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 6051198665889813790732) (lf 16175177963) (lf 16175177963))) (node (node (lf 112709673787531) (lf 1080953530431176720) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 7895981166252251250712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 131955757547606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 127553281785876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 172051) (lf 963877534184423468) (lf 172051) (lf 172051)) (node (lf 31339638579221) (lf 9371729702649489375262) (lf 31339638579221) (lf 31339638579221)) (node (lf 680011) (lf 738671711003901972) (lf 680011) (lf 680011)) (node (lf 16376365244) (lf 127555697705016) (lf 16376365244) (lf 16376365244))) (node (node (lf 972861642219094152) (lf 12885426211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1007667) (lf 8265006130714777223212) (lf 1007667) (lf 1007667)) (node (lf 1925315) (lf 936845489918836784) (lf 1925315) (lf 1925315)) (node (lf 3424553) (lf 936845488106897456) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 8264925050528321617936) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 1144046255204073524) (lf 15503909063) (lf 15503909063)) (node (lf 69826572574767) (lf 118756651761676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 918841536568459288) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 10200973336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 792718755695558664) (lf 16174948497) (lf 16174948497)) (node (lf 7852564533) (lf 8560117993903508357140) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447000599) (lf 1008901980485435427) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 7527136360068471586846) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 882790749182656534) (lf 1826911) (lf 1826911)) (node (lf 70927023743041) (lf 127557308317776) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1288081174635470870) (lf 1080976071694614604) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575917) (lf 9371954890327439704108) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 7527136352371890192400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143185) (lf 8265105215404137693238) (lf 15638143185) (lf 15638143185)) (node (lf 1144046262788374702) (lf 8707655913298387664908) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 44531361898505) (lf 107212987334686) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 8855301930079440338968) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 9396248588) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 91270471270436) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 112155286855732) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322647) (lf 8855401012569777553438) (lf 135802505322647) (lf 135802505322647)) (node (lf 70925010280529) (lf 14496784472) (lf 70925010280529) (lf 70925010280529)) (node (lf 3260681) (lf 15972958318) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 134150821511284) (lf 16040927463) (lf 16040927463)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806492703664571351088) (lf 9372026949020989390894) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315742795) (lf 6494001586253917896712) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7526983234382605828120) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9372026958916594040896) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084153393) (lf 6125057700878335901710) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7674638247921714299016) (lf 783720904101576748) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8855301943827497320592) (lf 94568603549726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288921) (lf 891797947900542990) (lf 6510288921) (lf 6510288921)) (node (lf 16443580601) (lf 135251071254566) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330573028832560988180) (lf 13087719478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 1080958476085526572) (lf 12953526455) (lf 12953526455)) (node (lf 843811) (lf 90168544419876) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 8781442903887011250214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 7046897701) (lf 6715389541134645952528) (lf 7046897701) (lf 7046897701)) (node (lf 1728707) (lf 1008918473160097844) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 7969660049559096819724) (lf 16175177957) (lf 16175177957))) (node (node (lf 774698310208405636) (lf 1144021517400522768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155303) (lf 783709901536215064) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 139654083887216) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919390896) (lf 135249863294996) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 172037) (lf 1080971124496269356) (lf 172037) (lf 172037)) (node (lf 64325255864357) (lf 10603626526) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 70927023792239) (lf 118760409858116) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 972878684850651272) (lf 963875884313002048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 7896125292435443646508) (lf 1548467) (lf 1548467)) (node (lf 1597603) (lf 1098975076504469552) (lf 1597603) (lf 1597603)) (node (lf 3457325) (lf 1098975074692530224) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 864770297587728400) (lf 11745452171) (lf 11745452171)) (node (lf 15637995717) (lf 8265006136212335362102) (lf 15637995717) (lf 15637995717)) (node (lf 13503584177088541540398) (lf 135249326424076) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 96217938911367) (lf 963853888912908312) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 1143997876691959832) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 936833943771676680) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 8781623037976501747732) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371463) (lf 1080971124630487086) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 8855301933377975222302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 1071941933532561430) (lf 8523604055) (lf 8523604055)) (node (lf 1729453183866896448) (lf 13959692368) (lf 1729453183866896448) (lf 1729453183866896448))) (node (node (lf 855771350710796430) (lf 1144026468625399884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499757) (lf 11677368366) (lf 499757) (lf 499757)) (node (lf 16443547813) (lf 1044943975603830854) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 9371810759746200797200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874766020804) (lf 9371954895824997842998) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 62129856946281) (lf 8707800028486463782924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398541) (lf 864780749256523806) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583834161) (lf 8855355973274968883224) (lf 7583834161) (lf 7583834161)) (node (lf 65426781003799) (lf 828747552983023628) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 108862657576996) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900690) (lf 548916) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 9372026940224896368670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922192) (lf 16375832692) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383))) (node (node (lf 6778429477) (lf 1080981571400237142) (lf 6778429477) (lf 6778429477)) (node (lf 12953575599) (lf 8855301942174068244526) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 6346391609265000529936) (lf 2617548809) (lf 2617548809)) (node (lf 869299194305118384) (lf 963870381587218484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943787) (lf 7969786148149640167432) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 878307490117713936) (lf 3020038157) (lf 3020038157)) (node (lf 61026184060943) (lf 8855148807692109463576) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124497688531386380) (lf 139651667968076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192107241) (lf 6493929535256949604372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 819749701120606252) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9371720695450234617886) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 1071941932995690510) (lf 123709622509721) (lf 123709622509721)) (node (lf 135256306679992) (lf 118759067680816) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101715094462613) (lf 1080963977066709046) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 100067101294636) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8560262118987189125158) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 8264916043329066860560) (lf 7046832137) (lf 7046832137)) (node (lf 11953940561512599404548) (lf 15033172020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507057627309) (lf 6493929530858903093260) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 878296495538143256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384971431) (lf 95667712540696) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052884082704) (lf 9372026976508780085344) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7852679219) (lf 8707601874500905631764) (lf 7852679219) (lf 7852679219))) (node (node (lf 10201768082) (lf 819750800632234030) (lf 10201768082) (lf 10201768082)) (node (lf 93091568025198314593337364) (lf 1144001175226843166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186097745982) (lf 135253084520516) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 156134677839884) (lf 1080969474624847936) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 891813891691561016) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 8707836094666878156880) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 1080943082922737680) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143175) (lf 7896125297933001785398) (lf 15638143175) (lf 15638143175)) (node (lf 140203907735783) (lf 6494001588452941152268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206245908618) (lf 1143997876692082712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 7852466245) (lf 1098963530357309448) (lf 7852466245) (lf 7852466245)) (node (lf 69826975162423) (lf 91269531746326) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100615582834835) (lf 100060054863924) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 8265060166213724373022) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114603743) (lf 11007123492) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 135254426697816) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 1144009971319865390) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1044949473161969744) (lf 7449944167) (lf 7449944167)) (lf 3522875))) (node (node (node (lf 1677860873) (lf 3506559) (lf 1677860873) (lf 1677860873)) (node (lf 97318390243469) (lf 9371864802941729341456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766020744) (lf 8265060184905422045248) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 70926084202601) (lf 82472901722126) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10035389090457605750792) (lf 10603749406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524526737) (lf 131951596797976) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215151126) (lf 972862741059141644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 129753378816036) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 123156241842228) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 1013431976714764496) (lf 747687708499165220) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375377) (lf 7969786163542802956324) (lf 3375377) (lf 3375377))) (node (node (lf 125355869642914) (lf 1080987068958376032) (lf 125355869642914) (lf 125355869642914)) (node (lf 12819292319) (lf 8265060175009817395246) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 96766150443016) (lf 15503777959) (lf 15503777959)) (lf 3293511))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 5829855753602429288464) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 130851011411976) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268778629) (lf 878285499884830736) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 9371954874934276915216) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 131954281152576) (lf 15772262603) (lf 15772262603)) (node (lf 62129856716849) (lf 114358739402766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559503) (lf 1008913529518686238) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 9371954879332323426328) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 698140415144149006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896681) (lf 96768163708966) (lf 16577896681) (lf 16577896681))) (node (node (lf 48932092846103) (lf 139648916504628) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558553) (lf 9371729710346070769708) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 8560262117887677497380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 3825524745) (lf 7526983229984559317008) (lf 3825524745) (lf 3825524745)) (node (lf 565315) (lf 12885426228) (lf 565315) (lf 565315)) (node (lf 110016382146554406048989228) (lf 1044909888931430408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 13087408144) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 7084324427007554584600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 9371954907919625748556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 107762072190996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 1777817) (lf 10403086356) (lf 1777817) (lf 1777817)) (node (lf 16443613405) (lf 108863999754296) (lf 16443613405) (lf 16443613405))) (node (node (lf 119307280490633) (lf 1144021519950659638) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 7527136367765052981292) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 828759098861748272) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8707691961886615994416) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 7084333429808762830864) (lf 3020251147) (lf 3020251147)) (node (lf 1468220762288046086) (lf 1144031961552699444) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 878301993096364056) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651750) (lf 819738698689445912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 10402988040) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019665060905138) (lf 8781442893991406600212) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 17044108140563) (lf 11678277678) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638441930791) (lf 8264961087021922041886) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305037) (lf 747682760361295894) (lf 15101305037) (lf 15101305037)) (node (lf 140203706269886) (lf 135253218738246) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302559) (lf 13690830915) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 8855401020266358947884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15906709733) (lf 1107986673805738040) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 8781713142954398154832) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3309943) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 8264961079325340647440) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638143173) (lf 123157516910646) (lf 15638143173) (lf 15638143173)) (node (lf 1144046262788374758) (lf 7305703363693911605260) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 878297595452440606) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 105563317338136) (lf 4362477613) (lf 4362477613)) (node (lf 1531272257321074708) (lf 666609718919331852) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 13798700558169410289718) (lf 134150485868566) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782161559) (lf 107215269134388) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 131951999451166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 6715299469142098378768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806492703664705601592) (lf 9371909855430677545006) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1974505) (lf 6789140484234552836104) (lf 1974505) (lf 1974505))) (node (node (lf 1006739467) (lf 774698305241579536) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 711652307498156056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 9371909865326282195008) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186193) (lf 130851414065166) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114910844559497) (lf 1144003926154002462) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 6715389548831227346974) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288983) (lf 792718756098211854) (lf 6510288983) (lf 6510288983)) (node (lf 16577798329) (lf 118758396592166) (lf 16577798329) (lf 16577798329))) (node (node (lf 48932092846089) (lf 918834390481076278) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639449) (lf 11543150636) (lf 3825639449) (lf 3825639449)) (node (lf 876647) (lf 1098968479434702884) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 6789194543922755797030) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 9371657637358869921808) (lf 3288637449) (lf 3288637449)) (node (lf 1614019) (lf 1144019866924613684) (lf 1614019) (lf 1614019)) (node (lf 132507057873069) (lf 6493920523659648335884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 1080943082922860560) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 139652339056726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 129752305074196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3556974613) (lf 1008900880973791267) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 819741997224329246) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558312547588390986) (lf 747682760227078164) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 15839494332) (lf 135252279214136) (lf 15839494332) (lf 15839494332))) (node (node (lf 972878684850667668) (lf 12886237248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007659) (lf 8855301941074556616748) (lf 1007659) (lf 1007659)) (node (lf 1925283) (lf 972874286937866288) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 8560262124484747264048) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 8855220860888101011472) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 7527136373262611120182) (lf 14430036103) (lf 14430036103)) (node (lf 13503584177088541573222) (lf 127552744914956) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 963853888912785432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353681) (lf 828747552714588168) (lf 132506252353681) (lf 132506252353681)) (node (lf 1675403390463279156) (lf 828743703887020052) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 105563719991326) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 891797948437413910) (lf 6510338135) (lf 6510338135)) (node (lf 70927023611969) (lf 130855843250256) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1288081174635470862) (lf 1080976073842098252) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 532541) (lf 9372026947921477763116) (lf 532541) (lf 532541)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 105562780467216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564335753) (lf 8855401025763917086774) (lf 14564335753) (lf 14564335753)) (node (lf 1144046262788341934) (lf 792710508821479436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 44533509398543) (lf 819744752982736926) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 9371810764144247308312) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 96768029491236) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 112163272884276) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 9371909846634584522782) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450662480) (lf 15570526312) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1008923975214694486) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 105564793733166) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 5460866824533992112136) (lf 15638257863) (lf 15638257863)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7895891089861657165840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 864791188308672564) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040960235) (lf 7969741112153366380552) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 79169333919760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 86871619387416) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 792711608333107214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936845489248256140) (lf 94568939159596) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1080969475564880016) (lf 7895981169550786134046) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1549291054346977304) (lf 936833944174329870) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16443449529) (lf 11141120038) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330573028832560988168) (lf 963877534855512118) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 1144008871808237612) (lf 12416639129) (lf 12416639129)) (node (lf 876579) (lf 792724804284579878) (lf 876579) (lf 876579)) (node (lf 3440925) (lf 792724802472640550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 7084324422609508073488) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 1080976068271767604) (lf 1613893) (lf 1613893)) (node (lf 132507057823917) (lf 8559955859918876213260) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918813498284261508) (lf 878288798956634136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 6715398552731947221016) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367650955440) (lf 9933160468) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 434197) (lf 1144008874291871788) (lf 434197) (lf 434197)) (node (lf 64324987297813) (lf 963857187447668766) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587)) (node (lf 70927023792223) (lf 127556503011396) (lf 70927023792223) (lf 70927023792223))) (node (node (lf 1302683) (lf 963875879145463872) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 1107982275759226928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 8560262128882793775160) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 918813493921480720) (lf 15772016811) (lf 15772016811)) (node (lf 13356277897) (lf 8855301946572114755638) (lf 13356277897) (lf 13356277897)) (node (lf 13503584176538450182190) (lf 9396289548) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6420178585566483398790) (lf 963877532842246168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 7084369463003828371480) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 972862740790706184) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 9076770943156391444500) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447049751) (lf 1144009973803499566) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 9371810767442782191646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376054815) (lf 1098963531296833558) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139))) (node (node (lf 999886538786652302) (lf 14362632278) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 963865983540690990) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 1071965573368102982) (lf 15369543845) (lf 15369543845)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 112159850332176) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882010476680) (lf 9372026953419035902006) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 70926084202605) (lf 936825696897597452) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703057) (lf 9371864807339775852568) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 882790748511567884) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 114360215797796) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 1597492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 783720896652492844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585337444088873040) (lf 16510050422) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404677) (lf 1144031961552699459) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 6420178585559972954128) (lf 7046750245) (lf 7046750245)) (node (lf 106115624304824) (lf 1008906378532012084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1071986469458493610) (lf 8560081958509419560968) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167521805) (lf 918813493921603600) (lf 5167521805) (lf 5167521805)) (node (lf 25841409253391) (lf 9371657641756916432920) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531337228) (lf 8265105227498765598796) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192107217) (lf 90169885884436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 864785690750451747) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 6715398556030482104350) (lf 3557187603) (lf 3557187603)) (node (lf 1777879) (lf 1098963530759962638) (lf 1777879) (lf 1777879)) (node (lf 135256306548920) (lf 127555160834096) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 101715094462601) (lf 1080963973643788342) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 7896026213243641315372) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 972868789379727398) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1044926381605847078) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 8855211853688846254096) (lf 7046897673) (lf 7046897673)) (node (lf 15369609413) (lf 16107044916) (lf 15369609413) (lf 15369609413)) (node (lf 15906676941) (lf 90169349013516) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 783715955561054232) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971407) (lf 7895990173451506008088) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756624) (lf 698134917183275016) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577896691) (lf 8781388850795878055956) (lf 16577896691) (lf 16577896691))) (node (node (lf 83572884127876) (lf 819750794189783086) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 7084369466302363254814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728715) (lf 1071938083429924884) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 13154385988) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 19059081228) (lf 1080971125838446656) (lf 19059081228) (lf 19059081228)) (node (lf 1564827) (lf 123156845821996) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 936849887965347896) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 8781623070961850581072) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3211639) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 1143993478645448720) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564253833) (lf 8265060179407863906358) (lf 14564253833) (lf 14564253833)) (node (lf 132507192058031) (lf 6789149493632830849036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908614) (lf 1144021517937393688) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7583703087) (lf 8264961083723387158552) (lf 7583703087) (lf 7583703087)) (node (lf 5973254165) (lf 1107970729612066824) (lf 5973254165) (lf 5973254165)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301511) (lf 107214597963828) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 8855355976573503766558) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 14496563288) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 1044953871208480856) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 117657408552976) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766004360) (lf 8855355995265201438784) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129856913489) (lf 90169483231246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030849709) (lf 139648178307096) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 1044920335097200652) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 130852890460196) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13745439023113) (lf 123158389325876) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709958095064) (lf 747687706351681572) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408145) (lf 8560081973902582349860) (lf 3408145) (lf 3408145))) (node (node (lf 1026915284114751620) (lf 1144037461594194016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 8855355985369596788782) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 101164197019656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p33185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7521b7c07306dd42be03990ae84f307ac13c50bf80de42fa826c3ff2099404603b90108e63152c3984e9580be018c74a50eb87820ef41b942138052169c10950e982b600a2873c10901150a4e2c48650851b0a341db8292a1cb04ac0d75069820a022a3cdc06b2029114633a8602858310c422842bd8f360ec441c87da842b01a40f490690bee0af41608214a05f01a485a4215842a0d761ae83c6a03705dc00f80da90cf158481746e78dce1e2e433878a86df07a41b7901aa1c71d5c3fb436783d20d9c2fd8210855f07a410a821306ba0aba85ac1e921694386418881390e2204a86dc78508151b0621490da82531b042a2812909b1437e03b901284f3186413c50dd8bbe112210bc07303d20dbc10b500b83d2402a86dc4f10895402e1b2900aa16b17ec85a5035823e060c0ac4007800e0322436c5512069212e437884a8eeb21b43ba485390c6214a860c2670b7e125c86047d38aba16023c4c8750fa60ec23b6c78910aa1db286cc3f90841435e86282b0a1a7434c03f50d58b8e185c34e8644a1a71dbc3ef87ff088f10a422350d18b5619aa867c1e92015433637e8376a1971bf428350c98546431e22490c581921de43fc478790da1e1a861c3490dcd43063098626a17f0adc81150bd8b4e16a401450bb86be0f1a158c5e5089109e61588279012a096285cc6ed0b6d21a602c90aa90cf1f7c434483d90de20f42cd46eb8bce10a41bc84f70ffa1bac416886688a31bf422850b78c2e191285ac367042942ce30b866aa1631a742f6866a8dd31a7433546e58eca1e822c8c6e90b221b92857c5f1205142b60f48214a15710a42f384ef089542a615c9022a14f10142b281d8a14b1fbc3fb50a38502128c05c45098b5619c2283c5070a7214221bcc5e709ee112a1bbc37707760de2850c7450ce11de64318778a13f00440068170a13b00340b9509b90aa1e22805c077201542660b185630a091b862cd86e1107a21bc42f50978a6242561ff8744a12700f40458017017105e60bc8ea503163caa0bcc189031e3aaa0bac179003205d2848c6f720493dc67b890911df608cc7965091846e08fc7784f719c0a37fc11a8df8866f3dc478283371d6d423e0f3804703f542361f185532085422e8458eab1e560604771508ba1163a940c38e98a11706340c18edea1131324843c5230b0542162bf846f0b011ed642d87b48f731fac3dc42038bae080a841c093016942065498a8f06fe2a4283fc12302e540fe25c84b719313fae15587251fd5085e2fd82168b0b0fd481f45838b0a14c42c147dd87621fac3ee507d86aa21e43e8c86b0fa141ee21785d3088541e60dd80b690bb21bc42e50778126036283ac1eb04a200a2839c3f5083541c600d85b6a0df17ac224c429089141b615c866aa0d707a42fb85b6a0d317dc03482128feb1fd44368768a0cf006400f80d8a0cb093c162481590d62052831c3e1081941861e7840e887b109c21e505f90da1fd282ed05d20be3c4410c8efaa0bf08c41128eeca0bb3bbc78f821f1e0d416e29b8543094d416650b8a0f02ae281a82bc4270b7610f2360c6c10a89415682a80f501ce3a1a82ace2901de392a829c123027541460b1856303b902fe2b284050e8d02ee05d800f017d413e25a80fa8cdf0ff43375043a08615ca826c5610e061d12825c3e902920732824c60f09861ae2823c3f90dda1d12822c57520871044820c83710721f9a0ecc1b703b140fe12782fb059540f61fc8746a07713f43b0c7610f4540e62a5872e8eb31cb439786bf028717342db413d827a00440a1442583ce01042ea8200884710941d984228eaf002c3ac875689ff01d427f50378dda1d1429c86c6a06b15d439e903390e620ba7fec2fb1ff940c6419879190d61e4227fc43109fe17e4228502f88061d22816c1e9042540a60f49028a05707a42fe8212a0530d9410a5027872e1c82812c3ff0e85408e0f485f10425408619383c6841f07a41074d1d885e079c027802890a321b442847f39a3a151215ac82d0fe5025e0dd8096855f0ad415783c6903f215440f47678f5215d43b3883aa033154c5df479fa0321e7a80fc6470595407610b85f70bf61d2280dc5fb0429406643a882ea02f17e480ac43108a1404e21885fd08a140460f485fd042d403e3f8877390c61dca806c3d908412136431884c9107218c44147ef90de1fba805c5fd0429206643a8818903b1d9441847b190e21ec23b0c761103940262a584aca00f1f1c4358796a00b1fbc4378844a00706dc0dd80d8a003093c1634fff83e23bc242cc5a50b56199a3b1c76310b13ff61eb841a9ff707ac0f683c69ff3093c147473187b6190c3984ff7843e3c0a7f7c3df1fdd1e563b1878301f51e163f1876590e21e520edc7650f09035606a81da8f8b21c43e24ff5886610d42a24ff389a613f27f8c2f908213fbe18e83548cdf06dc0b081d88cdb19b42d1866e81bf030c74140dd81ba005c06f4fed90fe10343f4c7670fd13fae39e887b0f7b216c3de47bb90ea1eea7f4c1b703b53f9e0e78fe58fc23f8e43a879e9fc321f43d3c8390f4d21ce43a88729fbf0ed41b94fdd882221cc43a87e09fb70f841e782d5082202747ecc7e71faf070c7eac7650f353f4e04e81c31fa303ec20ac79510e21dfa209c415073a104a7e7c3cf03813f362a983e303993f2e1c383df0825) (ReplayFast.packedGroup 6 0x28406182d7039e413c895c7830f4941fe0cd907ea253172c893c04103fd4496400881109d504960928328a24715743a2482d80de20b2868c5a521a117562ea81fca243012c87e511f8ac63fa288ec00d0401446e1e391198d860ca288bc5d7009e080288ac04b2211444e2eb804f0885200e30e82588cab013c87e4653900e200a2c7c6530b1e19522e1c5c3087921be2e1886e890f121c30f42afa2220abc2ce8200a22309ec0fd510f80560394885510d8bca016401580f30fea1122885c05305621fd63fa807e9043205441051098baa0802883c5310a09440e02090fca203172c0ff50ff8336022a141c28303f543f62e58200a1f309f40ff50e3823e023c01990e2a1ef019c0cf808aa1c710a487186c0a1cf01040fd50a580d2022a257c37d035d12a62548535095d20b6161882c8d83018436050a38da216da08ec11d1cfd41be1c9841a9deb00dc2498ef4a0af1ed43e0500f8ae61f644184ef5897a203440587ef20be21aa432c05f05620a7486245cf84ae16da08ecef500be3bdc08e80690b9e21948178ef91e0611cc23481a90bce3bec77984490b761fdc82f87ef1086216c3018e3f0d2e209c7774f01a14a0ac2432c5cf1dea017c77b811d00d23bc477c847308d23bec77985df0b76112411d905f1dde210c41b86030cfe3bfa41fc5270115173e77a84450a1a173c21b847510ca20fc26e8f0090cb3bd4222850d0b9e10dc23a811d1dee01a48378865106e209c77f817d05621fec26f881f1d3e066c7e985170c1e3bf625c8cac907f047477a84451dee01a4286805f1de243f441f8f0306de3bf47e98edb0112061c57c483f9de21434277905702fa061c873883f1db53bf62c18a80907f20fc65545cf8b9e3bcc2358efa8b9f143477a805f1dee111408e80690c02177c23a844900861fe482f880f10864404851900f01c621940458efd094606942e7500f9dee43dc08e80691dee1a5c33f900ea147177c02f844920be210c88080432146219477e84a3220d428e851823b1de1428e2ef805f08921fe440790a30cfe43de87e84bea14701a4807ceff106e3bba7c5c5dd1016203c42888470ca216243014ef59f163bd2802c85b09263b027efd0050c053e2e08e806920250476776811d1f1611cc2358eef1de63be426e82211de23c0638a8f009f173e2c1128efa9f1704747774f859fbe216a133c5bf011e00dc13380a9201e10f2760cfdf0979047673f8eed1f0a428c2398ef91dee078402e80630ff6207c87b8ec10fee10a4230847321fe3e2c04281091c7e43e404780370eae047409d50ff90ca00f4413801900ce3b6c7e990fd0a2e060c09f8e9e9f173bdc03187f9101e43dc7608f8b0976122c24984911c7e3bf4849c28121253b062398ef900c61fec40f817d1d82066c76d84f122053b0687e851709ba137c2778ec10e0e3b0a87bc46b1de5428e7c284611de93e1685190f71dee44247768f851dea018c82f88431df63bcc2dd90ff0c0544262348ef8a1eb2d8c0a48c64a0af42ac2779056a1473bb487b850d08ea3e1487a90a31df544162a48728a147441477b91090086038c432808b1dea005c03190a320be3bf44219100a2133bdc0218f8b1dea018c3fc880f097e12ec345848b220e3bf27c5d0fd1ded3af63b28fce8b9f110c2e785d31d7a13847c551078b9e110a882c19f02fa143477b8ef51fa6018c3fd881f220743f428b51018b721a2c30150ff8d263c1287bd0f71dd943ee1af8176a1ef117c87a8ef900d63bdc87b90fb104e219477d8e3f10b6124c3f8880f097643f62b68f04a1f7069487cc4df1d3d43de22b8ef2a1eb3bec1148ef0a1e717d480a50f18fda417c03150ef880a43b62b28fe8a1cf3a7c778818d1df1216e01b885aa1830ecc1bd475b8eb60322837c0ef1ddd3e162f085eb1f0941a61fb81d4a0af1fec40f8516a03b300c0ab8be28eb71de43ad457d8a7615f27f7c069106d3f7e40787f09fa73bd477c84f11db521d62b281dc90e3361c2a2486f892610f2435c43d0b0e1122432ce7f01d238fa431cfdf0839216e249905690ab1c8c35f872090830fec1b9483f824641fc0bb83fd1073157c7f44837857220b62fb902c82533fd4094482b87aa3f4a375c0610dd520a60f4901c904f00f4873482580ca41a233dc67b21810de621483788fd70dfc7f7420983c20822225c4290895035620080d48e731c9439c473f8e4a1cfa39dc7250e751cf6392873c8f531fac3d4479d8fd61e723edc8390fb51f7e41c88368ef71f7c3bd476f8fbe1dba3afc82d0ebd1ff641687fc900f216c403478390b61e0a3e3c86b0f8d1eb643587ac8fb321c43ec475d90e21d72402c8711009200643a88008f9b21d43e6432390aa0c8a411c85510c9203e431880e8faf21bc3eb477190de1dc22e2c8410b89166e41f859a8a5f20ac2974821904a14ba401c8270a5d2006410852e8fb720a429747d9904614ba242c80309091f5e400848487631f6c1d847d58fae0ec23e0c7d907611d763ea83b086471f04191400b8eba002a3adc75b00151d7e3af800a8563017c158420383ce080a031c06320dd41460db90509ffb0fd47fe502980e640a212cc1eb04b108460f482108403079c10041fd83ce07f20ffc1e703fd110e2178442865307b419444d9886a13620fdc1e703f5075e0db81d683bb06dc0ee41d5836e)) (q (ReplayFast.packedGroup 6 0xde46c84d878472358269bc0631af9015e6b08d39246633f46cf8d3700b2015c02a8d9d1a9e42bc11c8dbc9a6f3584131802b1a7248c49198cfd1b3e01fc111823924aa36746c38dbd215e44846a7817f1a6d49566b082eb0472088c1318d39246248cc67e8d9f1a1a06e40dd84bd1016417c22485db0bca49542178d1d1afa36348058d82a4ab3584131825b246634e467e8d9f1a1a150c29b84a721aa04c46c691211a79494e8578d54a49b04b43ab4d9f99b206e40dd822f1b16347423c4cfda46635bc6cf8d0d19fa171c218861720d60f0c2a090cf0de2490e36886c6a01707a49284cfd9b3e34e429e854108aa33f48058719216a14148f84cfd8c1e358469c924308ba150c29b8455094e0ee429e83bf083a15ec67e82391b7e37146dd8dc91b82124c343856d194933f629b853d0af633ec6808cf519fa341434384090ada3242921c5431a7214dc22a84a71ac232fc66a8cdb19a21a1c249860f199e0ee41df8ce1083a102463f418f9b06063c6c44d9f9b3e332c9218d61037206ec110920b199e347489087192499492e9258cc2a4a3171c1e185410c2e16dc38a870f0d8d367e9218d61037206ec11182392416366468e91210e3234be6cd8d2f09be367a927c6d10e59490e9198d6119b2088c6d04d39a46635bc1e283b924860a2469c81bb03723474668846d19ae137466e911509be330a926ccc319a2492e26f8cd69aeb0b1c9094031805600c467b4d39837606e41dc83c524860a2468e8d611ace08e46b287150e32448469c8d74a48f491c9248a3705b229ca924c2d505c628fa923ca31248e293a921c3b90a6e490c396524785de291a69cc4e309ba34e2921d2431ac244d438a9245845e08e46c152439ac244d41dc8537199208b466792418e2a1cb291fc02f005633ba91ed1a70ccd48ee3838744a47348cc6b75237811e431a454c50f115148d60538a30a467358411e8cc6a46303dc0788cfa90cb023c0738864a45f1d14333444b80b2112a916c1b9009604ea915c61720d548a610f8d80a44f10bc218847aa44b0d940bd900b0a01488e6d4922109be34c2910c1b90275487e11b82011b0148766d7842f1b521c5426e8db4a17b06e40dd90bc8edb1db40ac521b81ea124c51c40a9811e039c054484f837606dc07082c3044633c2133c49704cd0ad642782b50879486690c804f0086332290cccd10082361284fc365213d485e0dc81b702fa06240bf8d831a8a0d940b852158aa60e826d1c04d1a5534361dc85370e5d0a6e14d829d0532368a14dc5430a7a14dc2a08d0d05361fca909c1bb036e0382908c1b9037607fc0f3859f0051483e1f1840ea41b4824235920ba41608641178ccaa41735f41118cc8a413482411882251af948266c582191b41481e0a581caa40b029c0e152038ac61bf40b785048fcb1f443f252018c3615128ffc1eb03d20b128fec16902da00a28fdc5510e4a1f628fcc6350c5a16da8fbc2e900fa03fa8fac3fd0ac605bc0ec51f38a9e154464751f188fe11dc2f79014a3df0ff40b081d4a3db158c0b181d6a3d7158c0b181d882d70ff40b581d4895b18e425651e9a3c6479e40e8572a3cb478c40e85748a7f14fc29d85048743073c13ac79f0ae509be13a83a104dd478e1ea809d038547862a8855316ad477e04c80c1022d4776269851109d1475e1e682d523ad14b6296848d09cd476e20182cd8dea15843a242c9859a0ef416451d985a6475e1228270a3ab18e425251d38cc247328e8c6d50e89473e87582c6a39b100c3a351cb8a921cba8e4c5fb0421106e1fc841aa38f108c8e2c3f5062545f61ec854922fa1cb28e1c3d9225947061ec872ea37f07c419c51bd8a6614120e8c55907e21b7c0e851bb80de083a8dcc245040e0a9a8dbc3f10ab21cf219dc7c7067546d61fc841ea3670fd4180841aa36317440ff51af8e0a1c828d6c25d06710496362812483a3055c39f8fe103a146ae04c8272a03f030480f47bf8f7e0aaa8d4c5d103f9469e37b87448f7f1e9c3df51a5840e0a928d1c3f5060610828d0c24505b209c28cfc661212146762928582a337156c2c0462f8c6e18bc2db519987ca1cea831c38b20c541be1f9906ea32f0c2486c51838a920f6c2ae83ff0e5e1d143a38633230546261ed9188815702bc055519587160bd420651938c9a1cf2055c0ab0051464629d84aaa31f0f6c2a4872ca31b15742bf518b8fa21e8a8c4c54922d9461e2fb8210a30b01bc16551838be61d628c0c8730e793e4e10e8f92902f1e7440b517f8732106a8bec3f90aba107c3858744a2f70e6420f515187ae0bec8a85179840e0d4a8bbc30922dd45d62658582a2e715248aa517180de00a28b7c399084545b631d872ea2d7012c10051698c7a459e059828ea2cb0fcc1ca841a8f830c7410387c10f7a0a9a8b1c3f3072a107a8b0c3d922a545162009144a2bf0fc439d915d9fc2073a8adc12f038145661de828aa2af14ac24e47db8fb621f28aac55b0a3615fa8a9c30122a30fd4210514f8dbe1cea8a6c3310f11452e18e8788a27f44fc24d514987a2029c8a3c137038945160698838a287034c16551418be2084289fc8070f3144f63b2878ea277012c0fd5139872a108a89bc1450daa0dd289ac5cb03f944ce5e080a7193544c61f9839507b2107a897c1fd03f61674006902ca25b0fcc1c9841ea09f) (ReplayFast.packedGroup 6 0x339665f80ed19f5338e31d830e938b330467180f31a2d228643583c5077e00ac25d82cb114201a4039807706ce04544e28a4b05b629ba4e2c53d0a82142c6a48dab1b6e13dc53f48a1878a21ac1df82cb0976228408a8d610536292a450c02b0c1e2192435c69d0d4200ac91c886580d2213e6b08d6f044a357a407c80f1b2e08f46d0480f844608ac6d847f18e2e1cb22c0c53d0a6e16023b9c01b003a17b49284771891e200234bc82f0ae117ae30b85f7077e0f0c2e3900b20d61bc41ba45db8dea140225dc02b1ac233ac07380f11a12019466342638b3e1684014402b84c6358401581e703d24822015c02b0bb6010425d87731ac1176e25d8d61037606e4014859f046208046ae44bb9ade098e0548471005502a668680a904c617dc25d85db1bba17ac85645db8056343420484bb1ac208c477b44bb8fe21dc405482630bee40b414a8d610bb603d4323802b03d20a4c10284bb1b9621ac2ef805f246d12ee0dd81b9015207a425d80291ac2098c41685db01ea150c29b802b0526129c2498117114112ee6b087710d2e3434054802b03d20a4c13185f7215a17ac2ed80f5200a12ea3f8cd610ee202a401581e9037206ec218802900821dce1188d5c8977010425d47719a1a02a42a18537005607a414984a704c617dc85685eb1ac2176c07a8dcd092606e40dd89c914ee021401445eb8bee185c29e83bf0bd5176e05482630bee343430b853d077e42b42ed8cff0bd71a7491e45db9ac202a4131882d19c603bc01581e9037206ec2ed80410052045c45345db846233ba131cd6b0056343413184098ba2010410042639ac200ac054840904c607a414983c507720a242a18537094e2ecc25d84930bd512ee6e682311b09098e12d80310bb607a414984bb04c617ae677823119fd098e07a82630926362c6c68f8524a9176e67d82631ded12ee25d8cf688130efc054802b03d214dc6b083b90842490420489b3037206ec01480410bb510266bc84091ac9176e6ae822d1ac9161e3a78d788897185c8584293837206ec2178043005102a66b08293015200ac2a1853d0a6e150490484611b3a08644384293815235841498cf1043233ba149c3bf078a112c162854305260ee405482891ad600ac6b08537241a129c2c384930bb617ac1318085243517ae07a8d7d1d2a342c2f5808f0532431a2edc1b90376271401445879b0a344c6cd826305322dfa225c0a91ac2112c9048d0d07720f14054828900564354235905a88970f141df8d748527112c1dc83c501520a2468685430a6e10bc2538d61077e484c14982c68977098c6c2444b87720f1405482891a1a150c29b842f094e35841df82c512960a6c149d0d5241107be02f8ef4815300ac6b081bb037234746b38d5f044a35bc23991211ada015e26f8d2680630104908402b9a7200ac66a8d61246633f46cf81b9037608bc11c8ef70fe236fa015c057005606e40dd923f1a3a00c2015c05719fa00ac67c8d611a7248c468692331b3e0ee429b80a90bb617942f585e71a0233c46818617109e07a408a88a70eb102a602c8449044608bc11c87ff19e233bc67a876f224242bc03f8ce502fe33a2015c0570056122c6b092331a7233f46cf8d0d092602a46e581ef21aa088c11782391b36112c6c241ef9ac248cc69c8cfd1b3e00ac24980a903de015c6e58d0d078a0ee414482930d3a088c11c8d9b089736ec89090af0ee50a4e1dc83c50512079c69c8cfd037206ec4f3802908ee012c69a8c3f0a4e04bc57e41ef9ac21a646e840a980ae358469c802b091648cc67e8d9f1a1a0f140dc83b90376347414490d50c1e44cc343822f1b19015e015848b1ac248cc69c8cfd1b3e34341e281b9077214f41df81bb036e32fc07a849319a234741448cc921aa098c66d8a3b022a33843a380e117860b1c39a8cdf045a42d4667402b9a1a35849198d3919fa367c2a181b90a6e06ec0158cbf00ae332468e84a719a202a434e8c9b0d323382054ccd3006e03d40dd81b719b61a1c2f2886524aa3304406880b01c21fbc4288295052610f202bcd61005632fc67e8cd3246634e46cf83c5077214f42a081ef04c60a24116920b199e42bc85a8cc50a16337c27b8bbc8057358469c923319fa367c0dc81bb005608bc11c8cef0fe233d2015cd61045e015c0158d611a7248c49198cfd1b3e150c1e281b9077214f429b8541037602a4144887100b208e490592451a6e07a485790b50ffe35142858d910ede13dc03f892d176a485c0148da320b502a66b08d39246633f46cf80a9037606e468e82390b0e36f2054c5431a7214dc0dd81b91a3a129c02b802b1ac248c467e805908961fdc3fc87ff0ee2203c3b780a9097601fa435cdcf10d6344a25dc1bb037234740db84bd09761a645ac84770aa614342b983a1106230c41ce876522b5112e69c80571ac248c49198cfd1b3e08e4225486b905a366a225c44b037606e43f8cd1d0b0d1dce6e78d351a9a05fc88645878e3211da225c059037606e468e802b1b76088c6cc886b0ed6203403f844b0fe21dcc0548d11105a49546e2444b82fa06ec0dc8d1d1b7606dc21e8587089648b42768d3302e605fc6a5486b8fde21aa02bcd611a7234349198cfd1b3e171c12d826300ae1da482f8d8703fa34da92ac687097934de2a1853d0a6e15044388d8300b234dc85790b51a8a))) (q (q (ReplayFast.packedGroup 6 0x8dc6b742219b8608dc6c14087847e021a0f7c1ef1b4208746c541ef845608dc6be41019996087c66440a9846a08fc664408799b208cc6c54085837606dc15b80d680cb0a0405a40578ba20a1c0ff4031810a00c403381b700ca07a41b782931ace11cc0548d6d20fe015a018c087006101960328d5e810f00fc0dc8140806300c41df83c3010a01946af81e900d217c414990ad06ea1c34131406580623594110821b00c902160188d651ade08d411d80659aba042c6b04031806206940d48065010a07a41498262810b0214230829a810b0194042900302020414015408580ca00c40cf81a9078a14f41df829b0112021c85e8d2b010a1aac38783990e8a0c5c33382ce810b34ac85e853d0a82140c1e283bf07860b14374870f01090196018819f03520194034806b03de0a6e4278d0f021635720f7c53d0a82140c1e283bf07861dcc38782cf010b0dec0428d5f03de34546ec8dd71ba60a8c1a784f317c907be6b981b703de346469084f1069e31920f7c2a3203a2c92042c53d078a0efc16785410a0635446838d471a9e35546ac84ef0546300a018c08503de00c403480671a8e352411282191aa63514890842508d634946ab84e31a9900c60f78085037206dc015803d217a00c414d8d4102e605c41b480a8853733cc8148d451a9208c46a94031850e00c20f7c10b010a06e40db8d4100ce05cc0b8836906ca35740548d0e8217010467e40a98a7a150423084730a010216054800d007a021430b85a3007e0104021829b0216150c29b84a719d6359c6b58581092635cc1dc85370e5a35e43418ca50ada1c5c6b6410b80560ee435581ef23463472042c0a9001a00f4015803f0086150c1dc8537037606dc042829b094e042c0f7830d234635ac06b89c48217150c0218537007a00fc14d84a71a610216054800d007e01040218085021617948a8902d1aba098c2398d0e8bcb003401e802b007e010c0f78317052a33ac131845f08e611bc6b48d6f200635ac03085df1a1203a491b410b810a02a401f803d0082010c00685e503de042a2f2d15104c611cc6938395041d042e054800d007a00ac0858316853711bc131cd171ad9042e054803f0082010c0068145077e0f0c304810b073608341bd410ba16a1c440854085810a02a2085cd0d1a5d02a60a28543077214dc08588650152209414d8827011642f469585e503de344c25382630c8a0bf492090bd1a3b40b46934263837206ec1314d138a7a150423584690526115c28181e91a2517960a2853d0a820c041868307205a1794698905b08d2115c68e4d31877214dc32285cd0e5934ae0dc81bb0b5a16bc01445e5877214dc920429b853602a4412810b00d221941e283bf1a4e1aac3b982cf06260a046b5806b00d2179467580e91a110a6e03580690152209443281090536349e6878d5c9a3b140c689c11d1a1f357c10f8d6e8537038c3b985e481532194085829b01520194034806b19e6343c38c81450a7a150428192211a5e086408e4d0f8ee601ac03480650e1e343a054c29b10ca042c0a2853d0a82022c05481011a2633cc23084730a064884697811d0432488c6d74d13a17a05141e281b90a7a0efc2a081bb03d242d48168029059610c42d6850b023a35841188d6f0d3a48ba14dc86502160a6c14981e91a250a6e0a283c50a7a0efc2a0806500d201ac1628cf30ee61c3c285811d1a1e086414d8d9d1a3a3692687c53d028a150428583bf078a0b146878dab1b2e36cc6db82a31a3b13dc6014cf3a41233ca689c46b241a33ce6d892291b2d219608585d119fa07fc143802b00d22194235884e914317cc3354865850e00ac03283bf078a01a416284bb114221943b9829b0102292a432c865005522862a18537094e00ac25d8dad19e622846d4410b9a26042c087802b00d20ee429b9241109d345e69384df1acd344e232808b08de11c422d805100ca01a49108d2f1a1a174467e81ff050e344c6e68d3b09be377a689c1e10bc208946878cf31b5e36ac8718d309a1b343468984df1b12087c6ef4d139b0a087c6e64d0d9a76087c6954cfd84fe46c267dc09d122933e61e283b9037602dc05d8047051533960dc81bb03d201dc0144587856e161a450c493010229da22ed0af0be214f42a08077216a405422e850490d715640e74587837606dc45041ef837606dc0f7858710d60adc450c06f01c121ae2c381ef0d5621ac08288a099c707fc77b486b83de161c355886b1143331c6b7822b1abd21ae03290028b0f07bc4358586901f3f942074587878a0efc015806f058e01940db8587023603722c3c02b00de019466386a9101d12fe26680dc83df21ac0f786ad09760efc29e8747078a0b2c26484cd14de35cc68484bf053a358225fca4d0b0e29420f7cd6b097e22844358543078a0efc29b81ef05fe0c1416781e900d20a4c25389c59a1233ac0748ce483df228467184bf10d62284339830b03de34246758d731abe0a8c4e245e59a1233ac6b48d731abe023c2f2805f219107be07181e900d233dc1498ceb1a1235a40f78d66897f044c25f4cf780ee40aa678c7e3081527165bf80a70c722fe225fc9c51142338c14a82ff10d60efc29e87470d5619cc6788cfb1a0233fc6828a6f150a1d3c7c584be99e318e46724ce99b1a08dc6f34ce59476029c53b49c5938a339407280e919a9) (ReplayFast.packedGroup 6 0x141466b8cdd19be1d1427980590d521a7466a857b19b615b439a8cb880b300c466b84f319c214f429b806500b23352032c46309ba334202ac03100a214f42a080551b0249148578d450e321c5438785051b12363c6c884f30c1e019423184dd1b0901966c48d930a7a14dc77b80598af61a642b68cb680ab08cc1178da700b201541e283bf06ce461485a4055877e14f402c87471b7236cc8578d4903be17c40f485c7078615046db845d0e2a178c39a8dab0a1636d4363842909ee1aec2e0805480b317c40f492510e32487202ac6e113f218442db4051a416365c6c0821d199901166b88055008a014419a8d5d043a357a028c04500a202a4032805908ba371411983351b1901960548051008a1b5419a808480b301440548dd700620a1c0328de10a86161c29b853d0a821fcc0228059247e36340438233030a494c6e240a98be220dc15c801d00e617ac108408780a634046f580e50fea42aa02cccfd0096021c00690a91bc234f426f8dce80a30cd42f88587008a01441b7870f00b201dc16090ce80b30a1c01885430a7a14dc2a08065020208cc685818f0339014632386ab0b0e011414380310a8614f41df85370a821d240288d891a16364402980590a0201944388cef09de03940478cad195e193486b40599b220efc29e86470e9217c42a081b7086201dc867901519ca14140b3909f031e2bfc39a8d9280a30efc29e86470e921aac2f88045050e15040db823300a210c403b90cf08b24054672850502ce427c6e38dbf138a3722028c0450466161c1438031037214f42a081b70a0201940288073215e05cc6888dbd19ea05f4887405180620a1c03285410a7a14040228233077e191c3a480510b0e040402c8dd31bb2353c6ed84f3030a1cd463883971609016614380450b0e08cc018806502021c540178051018e02a403e8058818f34846918d071a3e1cd435d86ea80b301940178059015101960dd828100ca043423b8049094602f202cc2b10ff21de43fb8059085200bc0ef8ceb011e1d5c06381471a8102a6887910b01c633ac032c28100ca02ec02484a108ed01462f88587008a0a1c1a190cf215a08440068073057233f402880850152378c6c88d211ab237640c2802f221e442c68180e300c902a61dc853701510676438910f19dd04066a58d111b7a370467a8185221d02166c68deb04661c3c6e240518b0e150c29e8343219e17c410882b9215a003467e807300a201142e38287077e14dc2a086d50e9202143f98de11b1a35546eb818510d200bc3ff876f00fe038c07280651a0102162f88343215a01cc028801d219e021439a86d91ab6178c36a83491bb610a41bc87f71b9217c40f483c30a821c543638d931bda16dc0ef85c10c2220f2042c53d0a82140c08080851ba613cc65741018a7a15042818d511a9e13bc657408589ee32ba022c5c700620f0c2a0808503d2161c2f88cc1008a1c3c857871519be33143638ce100b604041a190cf215a0844669801d0ee60a542f383790b6e336c3fc86110e6a214c32b4101806201143878cdf010a1c5466e86bb077e14f43a28ce1215e331414385410a0a335c0ce80770ee6334c66d87350dd501160428031050e335c2a1853d077e14dc2a08101198a01cc1b790a919be1d2466d819d0a0210c422a845919ca334466a84df1986011465f84a719c2124c39a8c9c833b17c480a8cd309de42a466d8caf0e6a3382080c031199e02141438cd70a7a15040a2810106860e048678cd30a0613c461d4101828a0214018828719ae14f42a08101219e334c28184f118c904060a283b9077e14dc1e1837501531c1c396408580620a1c66b8ccb010a02a46618101199e0a4c10d8cfd09be4862080ccc51986335c0c18ccb0a7a0efc1e185410e1e14141bd8cdf069e13cc0d68adc815300c40428cc519960a1c66b853d077e0f0c2a0810105261c3c282837b19be0d3c2798c64810b00c404280a9052604060258cfc815300c41438cd7033a07bc668871509ba3372042c031077214dc042808724820a4a043c04f19f902160188cd100620a1c92540559ae2213c0188cc7006204040548055001a01bc374808501c603940328cfe810b0a1c0438031020208842c080a91bbe015403b8dd500de1ba46c5802f030a442c67486a10bc9015614380870062040411085810152362c0178ddf030a015429e8541216a37a428280850e1a1da403f470da0be21a48098dd4800f001c0ac40858062040405480e3010a1ba407280ed19fe377414084a1017508860dc853d0a8206dc039836f244902a611b8d5c810f00c442780a9010e0882054cccf01523362143c84f050d0cd613f9134850f0a1c018853d077e0a4c4328cc9199e02a466c86ab0e1a1c4c2f2874919be33746708cdb0e6a0cd4620486590ca00c414382930a7a0efc65282211b7e1aac38685e51b8e1d246e489c51b8932964328031050e0a4c29e83bf0466021c77b86ab0e1a17943a48d911b2636344e2c7350d0632d2149c2931992332c10d8cce850f00c44278719050d01960dd806483df0134910410183de040466c47038e060dea143c287198d2196236829b109e00c40438221077214dc3f8484f8ba209fc0fe46e99a3608dc68545e58bee0ae485945819aa608dc6a2429b8062331a149c2930466089c6be42939b3208746c142879aba)) (q (ReplayFast.packedGroup 6 0x91470fd1e31c33346c138434b87de1eec1a54e1580da05c2709c24504d538362b181dc9bdb149c30787229bd7124401d42ab87de19341554de98ac605bc0ee4de79faa21f26f1cd1b04d534ae69583749bc319743a14ddf848a0af26eec7990f6a09ba6edc79307de37667f18cce9baf1ed413541ab836a06ac290817a9bab1e14207435989a6155c1ac4dd3882a03fa6e8d13d0331371617982f71921367601e8d9c909b21347bf8f931c3d21366e2822b046e3dca423c84d108d373e1e78dcd826207026e5c21f1e11355614280bf0aca17cc6aa4dc985e60b745f94dc79c423e5c10e8f809b8b383410f8e149b8704c48ee40498886444c02482889b83169c2d686669b7f0054013813a9b7b0fdc20f4dbb81ca39126dcc2810e5536de00b820e9b6b027c0df4db389a60d6269ec3f10ab234f48db4db18a42141a6d7ce191c420894713405780ae0a226c1c1d900da3fa2691cf071d060a8c7904d059b063862670cd2319c203946824d2b8bf634aa6d6c8770941366e1f68d9a9b5736ac11982271dd936ae6fd821b1bf136a66d48229044e38126d4cf11047e37ea6d3c7cd0f2536962908d849b4708d477644d989b248026d0d18723921d0a6cfc0692159367600b80b69b3719346678fe1236d1e363e6878c9b331bdc1424d9797fa081c62f4d939c4232947cb4d918aaa1ba26c7c5111fe5363637e816f06e9362e0a483549b1315648254d87801a083a6c2d1c92022083c03985069b07384c10f8e269b030f7c1c3840e960347d45804d7d9e2e32947054d758a7a1d126b9c0e301ba333474947bf8c9a1efa6b8c6d5094535be326866d1e4135b66668cd88c5719b47b64629a1b606f22c4c62b0b1218a20d3c1a70e4535a632386b09acf17cc38241a7834e3dc26b2c60f08f9358637b90970e59357e1c2840a9ab718f4146410d817e19640864d59896e327a6abcd15037535567fa87589aa7436c0dd4d51a3c62f2a414c4050aca20a26a7c09f1fa135361e782ed0a85352e31c90389a930f3c0dd4d478a66140a6a2c1a303b1350686785069a7b3f840e64d3b894644dc0e64d398a4e06c269bc76505da34d63f184109a6746dc80f886a9a63100c2b280bf05763fa2380c6650cc61c02697c5312321344617f8d109a5701bc8164d2784a60f1a667c559199d0d2e1a582a69a4b057c8744d21880a030487647958f2a1e9268cc7cd0f76081c1c28d189a3f0fb40e7435b854a0eac1ad4d1da3ae346e3da87989a3345e41d582a49a2f15943374d158f0a1042689cfe5082134460ce86f30cc242442018d0f849e3372686c6170515342e0bb81d8905320a403790ec9a0f01cc8164d03870a319a67fc207070a3e3a67ecf6d1eca19d47b445cf87820edc1e285ce93fb2b7c636814b168d27ee4fd89fd0b6d219e37a88668e0327842db46ff8e021bfa67ac79b001a010c80a847c99bb0b1c66e82ca99e73d3477b821f1e1933be7408e7f043e3a2a2e7cffb0b9e0f1a674c3e307be2d1a672c2e105da2e0a66fc0472201334e1f08cd299bb01bc8564cdb8f0a104a054d18b0151336673f8e8b046e087c6f98ca51d01335e82a8e431e3603a47414cd58c1e1ada669c3df17cd3346217843108e9333e06181ce999b30140618b64999707647f4806d01b533260458478998b3f942054cc38aca101414281d91fd21bd4036901a9983007c0bb40f381e6382a65fc4d11ea91e6e23f879b08e93296034820e938b0c64792487585f20bb45e54871850a228405f47498aca10143a4486f8cca16da37fc6ff0b6d21b6129861e90d310041674865808e43e2429c1570aae073241cc39108251ffe10683728df71bc437d85b68faf0aac3dd87e08ee7093c145476f814247da39cc65b0cbe16da386c3ed209d1bae392886c8dd30fbc8c946e187ee0ac2143c54f050d01962ee80648d770b8492446a987b245ea34cc557240d099e0738266895b152c25646578ab2457a308c3d322b517ae1859168806b00d443745e7824e43ea191c1e50645179621587d6890b10ac24245c387aa4812251c559094512861f584a0807700ec2e145d387b246d22e0c54923190a0e02382828b0f0fdc41c40d5836e0352042c5d3010916161ec91ca8407013c101458187ee47aa2bdc4b30ae9150e86d92048a83103c3c2920489470fc439d44a18aaa453a22ec55d212911461e682ed08150f0e2ac8fe310e607341a4873a86f31d3c2a8857286e3153c2b9436f8cc202fa1acd03b03990d2e439873906961e221abc385082503f60e7912b01f90cd62ab814b03990b06178882a85630c1c210429b8aa61c943a5857510da20bc3238fe30b0a03040e74293a0661cea143c50f1fe50a162b284050e8908860b083fd06e107be1ec83f722f5024e16382cb012645c20efc643207106ee04f81c2833b100c3308742831f1bcc85c410d880a159405f87450cba42e2080c40510e9031e2e6922a81530d641d28356810f174414281fe810b013422140658b72114202cc06d01c1015e31e80b680ab00748384045826e04c450640319ae2011414d803100aa08f41178d8b0ba2014488e802a80ab00c46d882371b021744028802b001a487a018c03100a200ac00685c7040101460238056806300c40288055199a33241168ccf215e00c41168ccf19c2331429e83bf0a6e150438c87150e1e) (q (ReplayFast.packedGroup 6 0x69e0d38c3c8ec708ac7cb41a7834e0bcc1f2869b87960e2c349d2330815069e65881a71909077e1f5903a834f069c8b782f7027a04dc75141a78d260bec1eb81df05ee1ecc1cc81ef199e36743df83d322ba04dc3c987990f2e1eec3b187c7034e0e041198227047e1a6c5f341a783be04dc6cb910f034e1b246dc8e30834f04ac1e9915d221e1e5c36487c70e560ce4140827f043a069c8a08e5e9b3b0f5c89687b2999f0bdc8ae8d970f261e647f1878301fe12dc92b8bfd199e2d7234dc64d07de0a9c15483ab01da0cfc7f0869a9b2f457404f879324ae2ff46ec8b5c9aa30fbc66747b387ae0bec0ef813d026e496c3d98df521d2402c32682071d62461c75047b381c632943d98ea11c56027c6cb49c58d92443a3d9cd9d104d1a4e071901d0d26101c18c87b3242e3c923d9c693203a1ecc071840713890ab61fd82ac979707c45e547b38d260f2c1f2901d0716102c3f187650e9a3542349c69318791eb60988eb68f03471420f46939cb64074071869306322eb487681f11cdd1a4e72d8bbf03e20f6478282418baa46a4395419187d615640a481910399076e3c0826f0f661edc3d681db04821a4c8fb47818d121a3c120878123ed48660f88eee9fc31b247f04e5b987a48fc90c8e5b22562eb462a81f1063a0f4c09b913d23c5396e5df83d103e24074071809d1cb618841378fd79fae1eda90cd01d01c644c418c8bad21da48640f8920503fa3bba72dc3d920721cac05d85d51cb61a3c945c4d11ded48fe80e8c4919222f2c0f88bcb013a31241e983d91aa204dc3cc87970f6a1f1c137826b0c420eac91f52898c9a09143e05287863a443a942c3cb06794a0e27981cca5030f2c1e68b92a4ff2f641bf8be6a4fb1b2438d4297852e0d4293dc13323b949e63d187d11b1549de1f483f118e949d612283d10eb9362e18e83831b1514262d28508a4e70e0c19e47bf87560c745a387bf17cd49c61ed81dea4df0e3466d8610a4db038c268903f1e35425684a8afaa49f0f6c9274cc586fe3312935cfe522b549a61ed83c68fcb0dfc3f252678cfa3c7a887c3d3221e4572932c4d11d0d498e010801b01ad355620281b71ff635543975261a232497e00f801901b549763728610a4b70f5c8b1435587060d526aac6331aa9452e1f3914aa00f401c308525987a604bc89e8610a4af2ff41f68b5ca4ab0f6c32191010e61494e31d91010e5542ae1f890aaa0fb0fac81d86df029a41f2928c09f193d492e2d485af0ccd49262d88027065149167f188731a6549061c183388f7f0b943df523f8e5648f6364833ea077155481d4d57879e355a91cc76522b948de0068442a4671e148ae5231871a3754308522f8a421bf4390517f87ee45fa887c137221d48b606d81dc807b00f405b5171829a45c2914c32506e948961eb8420a44718e4394522187be0f9463a51c98f321e0c8e4521f82960652905cfe310e621ac8db80c1241540160719004a43b48140c7433b86761f52256c42f08664324256521b8f421d940de52058a96481290cc0e3017621d4721521798563124909c74d189548462688e4aa41b04dc715520b8c8e0b3a904c6212381481e80381bca40b18fc900c6d30e51428e2a590390e5a18c431f90a28f7f0fb43df51d7876a0dd28e5c4d309cd415e0608de987fa37a2199c333065a415c135517b87a245ea8e4cd2101f546c6385872aa34f468468d9204a3271f1c3ea486387e61bdc4314f699ed21e5a8c8c37f18e9462e1ef845090070f1c15fc2bf100546163c987970f121f1c8d6425d84ba1e228bdc7930f321e243da832b87560cac135517187d61b7c83e84a09a5709741d84221a3de05846958220a2d30c941e3515f808e43f2737ce6f211e3e023c0c7ad0f010ab67f188731a760f0469942a9855a0e9c15450cd8dfa059c8668cf71b611f963f587e5081545761e981370381456e1ef840e9a670fc4699485387d2214a8a7c765038144f63cb87c7067144de0ab855706aa462c0e65073860641ca899c7c70f4544ae8958c1f07163152895c381070a30aa887d00706794436008801901154406147828b008e442287dc021002602da6e5cdcb1e593ca60718f28a1f31b942e150ed813a2eb2794c4d1207e3ca2874cadf1fe604c46fa50e387ea0c0c80650d787ea1aa2437c66310dd41de16582c700de41da864c023002a02d2863d02b0f250f0e1f583c30f2542f62ac83f1039942e61f883c290d70fc443550b18a4e11fa855c40f1fca362281fd03f1961427e1ef840a90eb21d45d682f1192142560a6814916d541fe32380c1059141c6102814506a1416e0f581e9058d41568c58350a09f46dc1f8855922b935962938d64a0771b7c39f502b90e640ac816c647236d40ae39283e91fc621cc435834d01821e2412182caa03f406c03982c4869b0fac2ac84a3069a073280ec2e905ee2f2a80dc2cb058a17dc8564df99c0a37ec10f8df8a027003406d500581764014721500b80fa2b02802c09d013e2eda401c09510053fce03e8ade9fc318843954f938a9640e43188d549f171d948f14f85879a10427bfc7a31ed31e440ca4d8d87fa363269dc55907e23f8c4398d3a9ecb0ffc8d34e958aaa32aa672cce51d2a2fca6d9c5570a2236ca3dfc0c30f7e333a0c8c7a30f22064274ac2e105ae2eb2713c3e5082138861ea809d05ae) (ReplayFast.packedGroup 6 0x29c5585279826e35b2149c551052549b60df9257903a15c2926c3d90e5543862a791dd21c215c2924c14907d209d291fc3991bd9489630886e5066945c618e9170a43b0bbc7c2521787b2352a90ac4030e8548263188486a3ef0f4c0e0511d8422083c2ce911c92a30f6c4a84e958aa23a52370c3d70dc10f161e280310c420ee4147429b87e20a6a82dc42724991f061f387c08127416c049454387aa150a830c3eb17bd3dde1e790609c2338447bb48e787de239a8bdc55122f615ca8e2c3e507c20f7c5f551b987aa070a8dac7651f6d084e0f48212a34f170c5cc50619baa070a7d7c5510aa6153c5b74e8b81863a2a7d2c5510aa628ba711c3e3066937ce1f190609a3f030c68f468fa02615d2078c5530f261d947f18831039e03bc2ba40eb8d1e03ac6f980f11c5138767118faf1c3a08fc7d251858aa241128c0c3d503810a4e1498574a2f74604417517985ae2ec28a3c2e105da2e1a8a0c55107ca4112712c1e71c4944de293847ca26711e4217843f0b6d43b61f286ea812b02541e34f1f9bfa3c7c1158f068a830f542a050e981323ede1e781c29c4b07ac1454e239c4608e411d8e249c47388c11e8fb6a12b14542878ae8a07f290452882d514e93e461f68bea9efb0f5417385429eef3df47c8821d1c3912962a584a49c2f18d431c84429c233ddc70b82191c213dde11782231eed225681f889505aa223281fc2ed05c2245281dc853136940be2e18b10816302c4014502987c610426e5cdcb1de1003e007800d01ad409605e8116a03b1d942e140eb81d6039c6f850138f3e073213ac55304ea07327cec0a7144d3e1e7c38f9d043e08dc70b4f9d9c2208ac7bb4f879f0e389410e8f9ca017052c771500586fa06ca7f9c2d717e10a6614e82991e253fb67f982f31fd93fce50f82db14493fb616e8b209fc3154c1f18f938aea1e7c0e74f2d87be0d4a794c80f039d3a2e1f692149d0b0f9c8bc43a18aa60f8c1d04a3185b60b9c51844f98a9e13e2660c017198134ce4398fe3049e0bf41fd8d329d034574737c6e510a5397e2e187851f090ace20282b29bbb029c3128ddd0b85396e1f283e316e538560538625234d376609b918522b90ac61fc82b09b8b0fb419a42b187ae0ac26b9c2d31ae536ee0db87ab03b936e63d8826c9b530fac17583d10e4a4a226cec2eb0c9a46e26b9c245054d35b60f882eb1d71357610191a919b3423c25443938726108a661c537241200c20c8c31d025e3364661821d0321342609b913d22b9336618e83d3025e3624899833899870fc40a48cc2999b1b243964cc3a0aa36224fec31d24e927c60f88c2a82cb059410583769337171c2e6871c90eb42544fe482387d249e202ad26300aa16da3f2c06d02e51eae0d383c68033006470a401f803e1c062028d99059a05da361d25f1b39069e1b58dd882870f7c3f2405d834e371402e814324e249b2347ce431bfa039474145e9a21208042e8872a8b971c3c82e4317801e404a0d3c05d0286069c13dc3f92449098e69388a0823b003c00680d88033007c00c80d680ab015401180d680bb038c1318317034e100c2e587450a62050c02e827b04fe1cba02ec0e304c60c5c0d384030b961d0c15c87450a6201740a183db24e21cb438a811c86f707b4012801b02e60dea2e5c0e300ba050c385870f07b649c439584d1207e09fc679826300ba069c37b839b0e221bcc814902f216a06b40d0c019001a050208ec0e309a240fc679405d834e038c131831708060a540a186c30e860ae415d86630cca1a3c0d387450a620a14166873301c60d0c1b9837703da0ed4193832500ba49c43978f2909a240fc13f811d04363c3202ec05d04fa06846d485cb0b6e082600a820083433a146dd8dfe80bb36ac7978f091d0a3bc42f4805d043a087c1048dff1e5a1eac230806710463c9c0b9859109de068479546c3834e098c0a186f70d1f44ac9388f2884c70b440a181a701c60fe417d82cd0e021b0c1ca83991b4205d44cd827f04ee098c3a2854d199a03746b98e7d1d1a3a04748834f18e62d1c5f38ff30d1e0fb407e426383ce0e541fc82cd07320df41eb80e30daa1bb437987110e1e21d413185b70402004466680dd06523424693426387ae0fe46d080e303f2175c13180dd199a3a04745822b1be5098e88683290272098c1e3499b8e021b0c1ca81a707f20b341cc817502860bec6d080e31336333406e8e7d19b23a047488719069e3a242798c6c9337050c17d86c3072a1c0438780e301ba35b24bfc329078d254632089078da61caa43ac90712fe25444cd89f107da396a380c1a702860bec0718d990d860e6466146c3834e050c1eb91b48287050c071831910ea401490281fd1dde36e45df42b3836e3fec7c94143834e0fe41ec8421177e069c07183130e020f6412083f9187a07c46ae8ffb1cbe1d0c3a282b30cca198c29883c723821cb492486c30285397e1ec8241187a07c472f809d1c7d397e0d383d907f209046ae8ffb01c6432405d90390c62487272dc31d226d1c060d383f907b210841ca81a701c60c4c1ec83f91cb640943a29097057214f48e0872d06e63fec2e686c30e01396e37b81a69bb3049c6ce4db983e230f26cec6c50651365e18e8ccf87d244da3dfc3d3228d1ece7f684a0866745ec19981c4834f069c65941db83e20bdc03e838f03b5))))) (q (q (q (ReplayFast.packedGroup 6 0x3e844764e7d8b5a169c37b9091072a459483683768bb7037c4f387f30bb5340692b915c8bb7149c2ed8e7d13721d4417a900b0eca1f8c41883571152265c6cc8d00a01745744bd4e7d9366143c29387511ebd0ee67fa83bf07721d14384872c8fe70fe4354471181be279a380d0ef0fe602fa06fc0df0bb6276c06f87010a4e005401184ad016e229c4e4850f013e393206fc70101be48b480588ff245a008c00e80d925be009c0b988d3114e4bb473e80c3129619840ce90910e2226541c38edea0174b7c380922d004e00740b988ff11a6276c289900a8e0310c421792b92576009c00e87012576234c06f92f90c1e169c2cf801d002a4b940ff92fd0dee1c4485683911b954bf695d92df25f2037c1e7860f0a1a1c741be92fca5ff37340988dd0a5fb23fc9768f68a5f34aec6df80df0e2e234c09883911d494a4636492e48bb714842ed47018aca1c0494852f58a261e7c71152ed93b6052c46952d388064b4a975d041081d151680e8830895b151493884aca5cf0f6c39752bd879e409628a857112df20746e64393880a0b3206fc39301bd16d64b785c312350a96186801500464a7c81240fd87f24baa06fc5b5114e4af44d988ff2266167c00a80df061207fc181830905a2252c49580c307da091438692e701fa27243d287bd054a130c20dc21d1ded037e011801d01b2106c4a582dd01bd106e1fc8661033a4b4c16490b5076e106a916c027003a008c2b2836f080a1c0491652bd80464af2899c55311fd3ed609992949f4315c440e86109f1b3e347da82191f411e7e3cf85708b6b4bb41c984b10b6a16b42d38431003a00542d8842f0c1e11d441f91328727009c00e92f513660c341c9904d25f205cc97dc3ff072a1bdc8eb9164a5f30ffc2b281d9050a0da421152f787da489297ac97713660c344ca83f9004e007400a82cd22de276c09c817711a605340978e98a5e705347b452eda5da2722978c38903e20c7492c52ef83e23a7a976c9b307f212d445392eb861a4032974c12f03294b9e0e780c312954ae626692b8a57b159495e52cb886210d4290856325954b961ed863b0e5545b61ed916ca5c70f842054545898e152c2a252e1814e38aa40bd15d102e13a2913c60f244d4b7e16684050862009c00e8435209a158437a81710a154b762688f4ea5b7009c00a8140a5b31b948ae52d79d663aaa96ac63b2381464e8c98338a5a7198416547738c761dca967c40523d54026219842f0c8602cc80452bd86de101466552b1811206d2936c78503813eee7dd84971ced48ee30786b8a3ab233409880a7117941e640e8576919b04c4466500387de45ea703ce0b043a3c5a454c431085e15cc2ba84b108ee10c421784b1257222a2680c54d0aa2154c2a792b099fb12d42ba4ce1828a3f32663c5510891216e098926c8fe7034c3354545886610bc8ea402b8056183c67e402b8b06132c453858319fa11c44f38583098215242d685a70b3e0074219843510b61ccc33390790a8a14f41dc900300561cbc6708645198e381c3f980e51a01381e399864d12960bec95e45458b5a169c39986670a92167c00e8433086a008c2a2855f01b2381c91d89c90c8a24ac04f86251ca1381e7038e5301ca3a3a91dc7330c9a27244a5809f22a24af472b5079802a008c05b485b99fa152442d83bf0a7a0ee4396923b13d9216e2a4885b13d900ae00e801520f200aa8d7c9bf07162612348ce570d22390a67ed2cd13ce4b342e091af257a4b342d6842f086211d42d385c10cce130496791af1366229c17c88a7139216b42cf8f2519fa191414092d1813e395a967c431085e132c23a52cd8992160a8d7c5490afe4b342ae855b0b4e16c41ec841f07e646ba4aac90d01862552966c5830862007400a842f08f6132c1cc808aa23f0fdc88f52cb82c6140a832c3f520c9215e186916e8ef7215c3bd80c8a59310048f542098b3e08228cbc3d7232d4b1e46f874b11b54b168ae898aa58705240a689028bb715842ed52c1813e249a95fc09f13a94af64f389ed0e9a26ca1c9c30d07254aee218842f0c1e149c044847aa133148484c468f8aa60fa434752b98c1e11d295bc51511993fa62008fe8a56b04c475552b383c607943ae45db886210d42ed52b1886210d448185db122544fe04f913ea55f1e5c40a84e6a55b0f9420748a98a1e27d428a84b911ae022445450f1939212cc4f3485b8aba3fd21b0cfdf10b50d761b0835c8b3b16742d186449e77157c2bf40378b7e00da744ce891d0e15b47494ee19e763b842798f469e7713c42778ee89d673cec75384dd1d653cee27084df1e7537ae8788dea908f152495345898b72180c4238588a55319fc30150ff80ce43fa77ac05f01d23bd201bc0372551000642288430fde417c0004cd18c1e334209fd10d027d4aae39a86771409189e30986750c4d4aa624b843ca54f0f6439652a580be4372951ccc1199511263a79198800312442df8449000210f2950cdf9046e08ac7764f6982623da46e6529f87ae0c24210529d8c9a1baa94dc3e30aa6411294cc3f90e894a5e2af83f703b14a560a4904b07063dfa949c21b1f2d337e13e82028cf709f466f42b5892e00dc15a867a9b5736ac7788f09043a37fa948c40503b1345668a8fcea51f143c1b8528d8e9e31325e5cbcb189140ce2a9874b0aea40cc251528995ea) (ReplayFast.packedGroup 6 0x236c5028e151309236e3a589ec912301542d688d311b620c43b288e70b6a2242473c05511a6236c418876523c624aa46dc02b13c202e425888d78a2a15da2d6c0b9099a16b2466c3d50b8623340e048c5861a44ca2d6c02b13c205c405c84c50b5922de18091388b6b0f546e645ad80aa00ac4f085b5256e005401180bd004e04ec2d6859f0c8a22dc75791d51ca122de28a88bd0c4a236a2dac02b13c210d405c84b10ae220c43b2915d0b6922c61f88334907f341410e82371f3d1e067038f048bcf179c1e345b191621c4407d42139f1620c20d5c60f0e4101560f781ab0b3e1e048b78303003a009c00a8023042602e435781ff0b4e16b42d8859f00aa23146774781873206ac1ec87438f02108a252c5510a9e27e20d5c0b922de043c013801d07b244b41cc81ef25b606aa23cc3f90e8502e6218842f017211e4044852708ed11e623c80b90d520e648e34433805622da05cc92b017210cc41f8967085e02e42188433107e12a400e8015124e1aac6644433a19210cc4b389e6886702e4339883f11ae0264219842f094a18841ec83d503861e643da91a122a6252a41fc433085e129c4ed84a888f3485c05c44358aa227b205cc59f002a26ac67184350b5a167c41f864513560a9400a802311ce02f405c8fc71f8639d433e89cf014e24d205cc2a50b5a167c41f8645238214c481e89ab11ce10bc218843508ea143423c802b13c202e43448a05126a154413489b881730a947e280b90cee24d205cc015004609a41328e731f56042405c4435805627844d5883f137e05c4217843108ee44a477b85ad0b3e191415284352382493447385310e0e1404496850f1f7a3efc9558fc091cf005421780231f9202f47dd88e71ced26fe41f85ad0b3e1914389924c907f259c41f45bfa582224215ac5bf056926ae01589e11356272445349ab805627848788967861a249e30782a50d6d239e1348926919319344a548c591fe252c06188a6916b3dd47bd82231c1d22764ea809f11690a9615283b8895b134c09882c287732784015c52300550b0e2968800854b191c256906d1ad63fc41528e9b0586008c00a80b7235e26fc4d542c3a35e2272152cff11ad6154483684ad0772037c2d685a70586239c3a788c9118a0fdc33880d3054923161dc906d1ad615447f882c311ce1d3c464830d07b245946da8571105e20c47f1876512ce457446249678c2223b4825895e9193334428688c91f42259a473cff120f1199e8db88e70e790b0e7f88d6b0c8e46bc2d385ad0772037c338866705860c147f8906d1366167c00a8f1b22b2086411683991f3145661008ef68ccf12b42d385ad0772037c338830520da045c8ac83b90b4e16b406f8671060a41b408c8ff11ad6191c33389b3235f1d3c8765159802a008c05e4ff1877212b48369159235e36d42d385ad01be19c406984011fe235ac32382a513660f948bd492d92f607c449651af9fe235ac83683b90c8e36d447f83f122f5456645384ad139312d44e4483f8862007400a842f19a2183c41f8478a2670fdc8064dd783e2375a83ccf5520db0ee406f89ed1d363fc4258864721da26ca832cf811f1208947bc504f87ae456494f500ba0f218427f8c3b901be3a6c4d98fe98e9e27b27f2c09f1d3b145442d4e9b8772037c2d685a70ce2438c1dc4e7d85d207c472c44ad895a0ee270ac5511f413706060904e9b7f034c7f44db58a1a33426b5c3b901be27b2685c1311c5527d61f1921c93b716b42cf854b0c89265e04c81148ccf0f5c6b58996877337041dc8549116d0ee66e0866713b627842ae83b893b705c46e049bf813e392a4dcc3d524ae070a4d0c3b72365265e83282151ff926564f092c7132e1d2c4e789951161265e45a89d511be26560988db492ef0f5470a49558a2a04c476c49038aa2154c48948c78f2a073a333c5ad0b4e231c33348d7886610bc864854b094d231e01588b782e22782388c9551161142e1f183cf1fe1096606990ee82e305c420282cd02e236640b884050aca176c013801d1a1505c600e85db004e22dc0b8850b04b2037c47f91330e22236c4d0898513ea144c7da471193661d4438888c7118a235c1bf83cb24d6214a388c751003a009c0b887111dd522de12c85db01be0ffc16688ff116e240c3a889b29207236c4df8985235e27d4289814b1c461e8c3c892e8916f22dc46d89bf130a46bc4fa83cb11e7388c7f2920e916f25dc013801d02e622dc46489b902963baa45bc3e3079646543f08fe325da3f32443c1311d31142e21884350ac21bd42854711a586265c0a588f284b31c4412c830108461c441fc80df0bb6009c00e82cd02e6240c00a813904b20c042d3837d215a221c45b88d7118e3a044624887910e265c479895f0a26052c445c3d31ed1221e9618977025e0c7492c8e9d04323a6a12cc71101be176c1fc82cd004e00740b989030b5a169c33587470a7a16c419483d904b1172e2e5842284b316b40118421078e0c1c12c4711910e1c4444585530bb6037c013801d1366234c1fc82cd02e6276c4818513132a1e7c429490387f21bdc1ca8375076a39f2443c0df0f5b279c25c88a68e231c442ed875112061eb444349038ea2222c17c88f7879e4a6a445c88b11ee037c48687510bb622dc3d6cdbf0f59222e06f890d111612e42ed88b707f20b34481854f0a26)) (q (ReplayFast.packedGroup 6 0x22c4514d138026006c012817b028206ba687c37d0026006c012814122e6160c0d781b502f60db4238872099fb40ec4c64cf18a4645d2677c75d19e1338e1e992308ee70bfc3b946ab8982160a045c929011633440718013004202d420cc1e903ce38fc720821b1c89022e66880e303d2079c6718e3f1c8233ac174808b043e087420c83191c9e37c4230846b08e21aac7248e471c9637ac7284ce381c6004c01080b499b7154c2ac8cb299ab03947054cd1813a24a220dc41b1e1910661f984191ff5022e0f48f0703ce3bbc0f4905d0026006c10e8dfd08e6022c2358f1d034a332678c84df1d450d5618e8354940b0dfc6cb49f98c5a27e43a385310a761cbc1db861e93f30ecc1de872f13db14d430f49e786fe4a1a4f0c3cb05ea0e2c20549db95fa12cc57849d589722d9a4e7c5b7121a17b423a4017802e003405b458787ee157c6c192970b0e06dc1ec8585201a107c13c85e6901f203c0e649c987c20b5472f49bf87c60b846898d1e84af095c904491b8296144c13a41d58802034c0ea450592361d1226bc4d702d214124dcc51306e126ce04e8e1e93570f3c04e8d3723710ee63a783b892bf47744af8334894b093c25249a7849e0b2c17e84a5858a3fe425282888ef71dec3284995879e49b409d498b9fc63f324c2c3e312f73dfc0e64817826e205a4b3c14b1b65257e40a87a292b30d9465248ab80ba22aa4a5c72d0a6214dc3a28ffb031d24d62b68ef8925b177c2dd860292570bb466d91e2924f0f6c92789510e5e18cc2db491b8be61cbc30b875888bb1bdc22e4913825e0e3466d81bc921b185c2fa85b692073d4c74880ed1c1123fe07c8415038523b637b902691cf154c809857086bb17dc15c835d0421005600a8d2491bf0054851486f802a21ba2e7c0150b9d043600a810c8dff005437f4093802a024a0c7c015031d236e00a922a818f0054063462f802a18ba39cc0150e711bee00a86fa91a700548fe48cd802a47e2055c0150155232600a9182917b005483a48a9802a41aa3acc0150eb116de00a85b68053005401448a78ac21bd43a0489d860a0b22448c37f22b51f761c390aa8f5b17c46cf4711a4ea1f8a2edccaf1806193465640f187c60f3c0e1876501e234d20dfc131037d174617c84b9208909be0f8826e8163005405680b08863425421844a5802a1744915447780224272218cc8b0a222baa217c51515650d5e78f817182e238141118f1082e308f41128dfa80570e2c1738412802b00ac4f081710bb60052152c37d0559082617a8356802b05c429382a5105e00ac4f0801513da1d3c1048903086210bc2ba84b108ee334404487ac854b00ac4f08015086205c44f68873198e1b547f184a51f9a05146d8874f0412240c29382a5106220ec3b287e9095f3f3c09d812b095d1296252820902e2149c00a802b13c227b44398fe312061c42252c02b13c208240b88527002a27b43a78903115220c43b2915d11d911261e5919488670bb47c242098866005401589e11fd200ac4f0817125961294152882f10e60054418876510761fa496284490daa0f9439283cf0276070c208837d01320b4444883fd02c20dd418d83b507821f7412f82090512457448d4891a2ba25ec250895e90b7034c8f7466786f2410409d44359d7a20c2165c24f05fa0b2a1dcc3cb071a103a1d0c40122850a6e1d0908d053a45ea14cc5631b7d05c61dc8015053205c448184350536147c42d882f1fc621cc388866690b715cc28a88d28e2310c422486d50a0e05147e688fe853705c4481829a886b05c47f4429982e20a642a68563086a27b2333c17111be16c6418859f8eca373a21ac74f05370a6c152c5730a1a22a214cc1b702e23fd42a58fe9086a0a6414dc8310eca373c46942998aea15cc2588db521e104ee1e792ac802b00544d9401d860e45fa00ac01d002a0c1c8b7813a84f7030414c413b827623fc2cf827b0056278409d8433120615d44178873054a0a6c2d886e913d90a6e2cf827b0056278409d8433120615d44188765054a007414d88df0c22262a2d8c87312b22324333427b803a0054183827b002a007401589e1054a1d2c2cf813b060e240c489916f2272237c4d385150f3e412a2cfc0150b3e007401589e1201243c209dc0150dc2007205ccd451b79009e2b2903c802b005445340238e964a7200ac02b13c205c401185b10b3e007401589e1002a4b1c93889950eca145441884350ae1008e2cf802b0f5a278200ac5b101721c4446f8027002a008c05b889d027604c471c40b981721c46938801c817302e4152c59f13cd02e605c88c90b3e00ac15292dc817302e400e45b183de00742d880b985f602e22d8c94b005627842cf87ad0b3e00ac4f0817110b624341f689030e22073c3d28783003a49c44e782dd013e16c242dc02b13c2240c25c885b122616b63a585ac90b70b9401589e1097200741f680c3039e1e943c180fb10b61d2c93892be90b70fb406181cf1fc620bc25c85748b7f154437445ad87de4a7214cc2991a45169e1fb929e8b3f0074184859f002a080431d904e81bf133466a40b9803a0f5c8b282a50b4e0fd468740558aa233f200ec02b13c2224490b80df00aa16b405c84b1003a005404588db086a15c44188765119a22f42df885a91b714349134891805627844488055017212c40b892c70a2a) (q (ReplayFast.packedGroup 6 0xcf444483e111320d3c011805701c60cf444488ab03d6079c6ab8f41135623e404c88b991c20f6c7bd48ab81c6498c0618e929113254c7ba88e2869f038c0118057067a16bc2d4801b00420d3c06d866b24e2038c0098021062a02d467d434f9132038c01180d900ae0cf444488ab117243bc1ed80c110560d3a455c1b71132038c0118057067a22ac1ee8db31ff626a41ed8fbe915723a444488ab1f1a2502455c3cf1f563f1a44cc0d913b9015e06c802300ae079c05b88bf0116226416888ab121307a40f58d2a913324240118dfb03ce015c05b808b0046256c7e0891707be102c3f18765113124260f38057016e079c0718013004202d471f81e91c82087c3078e4e917f038c0098021016a079c4be89310ee70274134c1f11c7d02de1ed877280af038c38280570046036405b808b04d2030487789dd115726bc494899113d20f7c3a789aa88330dfc2a14269816e038c00d802104d23a6c06d8e28869f3a6c49889151246248425a82e11fa23522134c0b701c6006c0f380210c72036c7468e7f04d238a202bc0e30e0a015a06bc0f111f5015e07192630046015c05b830f1d36130c66b40b783d6079c1ed863b0521015e071926303d2079c7208e291c7e015c0f38e3f24c638a40f48e4111c63fb4151821f1c86394c3528e4e80af030c4a083e3079e0bcc10d90db0385008e071801303d607b401083d90046485c02b80b704ba3a6c67583c7082e1062011c02307b20fd47ec402381b2038c4558d2301b2038c2d785a91c2a0f741fc83f30cd20d3c45f80d7121e24242588022917f348c70a83f907e60d3c071926319ce030c3d0876523c61c147498e29013e1a3c3a589d124e224da347c9cd24e224ca1a7c1e911c6255c4a9893d0e9612e4347903302920d3c1a488bf07323c227ecccc31ff53f2604f8f729f8f355c4e84d15879e34527e2c2e11ee53f0e4a088f5137a0b947b949c180ba23a64e088e9137927063a8874b13813f0604e891c9a6f34dc4844fab87ca3eaa7dfc921138226f48f185510e961d947dec8310af53eee1d385429a270f4c0dd495b9a26258c1c2895a9f571d3c8c24f9985e60ba44904dfb813a027c4909271135136ce1f283e112ad353e25b8d4f1a910cf6009802105a236cc19e8dfb016d36ce0f581e705a236cc19e83db051136ce0f581e707b20a2412e4d23836e36ca67dc1e91c86348c67d4f8d937a27047bfc4b900453dee32182909eeb12e447b4889896a12e44e640d78036008406b81e911c62424444890509723a1c78682a31e9d3dce67380c30f293d061e78fd908213c7e1cb90cc9a57100c6954ed586f60e5c1b94ebd8eca20c44dc4e9b813a027c49148958dea2252134c269125139d63f087e30f121d9413091b89ca315748e94e498fc23f8c4398e1a9c8b154c8254e1f85aa102a45cc1b7117137561e78dd51b9d386e435907f236d381e2a592229bbf154c2078f770fc21f9c04c8fe30fbe073c2ba80c1096204526a2c2d50a8534ae33082c6930f07a40f584011c0d245e1e583cd122d24ee2a8873c91df1c94122864d069523a63a78a00918314542b948b9880a3fea456cfd51a5522668ae91e3122d0cf619e8d45111a0bbc456433d913226f4178892084f707a40f38f8125263ea212ece1507ea0fcc1fb825d11c223a4477827b11c5097670a83f507e60fe412e8987126e268c4ab827b83d2079c169820703e23dca12ec25d1c2a0fd413d891522de0fcc1fa893d127622fc0a4833d0f4242f219ec3f307ea24f41c1831d07a21f14097833c84f709ec3b28e1507e6377c8b787651c2a0f7445c8e1b0b6a23026efd15d12b509ee70a83dd0ab21e840e783f507f216bc2d481e90ce209ea673c5531a3d263e0a48eea92d70af48a4425d8d92004c0108e1507661cb42a580bd004a05041fa83f307f20fdc1ee88b904ba261c4d1895713a20f4418e82452292029c09b879319ce1e2212ec0250026050412e88e912b625ac05391b90f263f8c8b78d891181250e18e8dde84bb0f4439281e704ba24f44c782452292029c09b8793229a38b212ec3d10e4a079c18e8e1b1286457409b80a70f2638b412e8e2e9c370c741e88725048a1e243c9915c917338541f983f907ee24dc48b88e1123a45743c98fe31b1245bc45c4e1583d607b41ec8cc3078d383e0f481e71f19381e06982c49c0b07a40f39064916b22d470d821d1f1d37ee3218df987b638926dec4d3102d36ce1fb8db29b6b145495a4db387b23fea6cbced91dae1cd476a405787ae004c0f581e700420c2402b8e24912b16bc2d48745112a1d026b5d2a11bf23c4410e8efa89df13bc7a44d4585da0be4499484183d207b44204d37915a030c4a94ccf8dbe333a692c6df06a9343e1fd920a912b100c33540d98a4625cc009802501b204e444a4191871e064244ac137119e3aac2888d368e0b004c01080b524e243ea06cc705238626bc69283e312e60f2c2a48f3b1a1e1c141cb8d37003645542d4857f202a153429e81eb03da00847958f2709e213bc76f81cd1e5e3f8c1b687e122ea0f1c20580d907b60b448ff88948e0b1c1469bc54922aa275a382c54922aa3cec8c685a90b661c14012801b02f6405427bcee11e823d7427b8ee29a4b152479d88fa9a270e041c5898c9a1f0df468791750a9207ac0f691550afe14f41e383db1a26) (ReplayFast.packedGroup 6 0x74e016843f046e45ac78140db8bae45aa027c5df01b63d1a016c8b9009e11a4704802d046e3d8a077c2371c11036e2f085dd1e2a3dac03b8836809f00b47b18eb51eba036c70482371e06013c88480e589c23dba06dcf5d01de3c0c22b8f47005a3d8c2ef85bd01ca3c8c11a8f2f03a61ff44248603043e3c547f78f6b0cfe036a0e9c02d1ec6177c02180e51e461b0477490f7020a4a9474840ef81de115c7a340ef81ca3c8c0858f670bae219472a80ef008607fc12d802d1ec611947a9868b0bbe1622077c49501b711947a9409581b6074c04a40e5805a3d8c88b82311e0500b6421884b108a3a4402f80e51e463ad4077844508d6119c7048f5d005a088c0c58f1500fe1da482f84471dc242bc32a8f2f045a3c0a072c0e5117e11a470448bf81ca1c6479782331173445c7814227844e3c52072c0e508d63822072cf5d108a3ad4016818b01ca118c74880791206210c3fac05300fe1da482f806322163c548548f6a81cb3ad47ae818b005a2114748805300f20394774807500e63d1c78a846312061fd403140e59d6a3d740c5802d108a01e40a281ad1eba03947818455043a3c5222ace9100a601e403b84631e8e3b8448190d281cb01e47ae8e910cf6395407284550a0e3b8450b84630225211642286551e05212e2318f52908b21144258f14905b20b47b5484ba17e3c8c235822f1c11184e3098f2e908b11ac10e8e08908711547a346138e323d72300c7131edd16e611f8e0880cb3fbc7b585dd1e5e08d4781810b1ece19d4032846908be11bc79e8f471ea60006000892c80cb08d4781810b1ece3fbc7b5805108ca337c10180651ea6395412d8845092a212c2dc40519eba180479e80511e8e11d42ef810f0c263c547f78f6b11723cbc11a8f0302163d9c032884320be137c3608eb50e0a3ba245cc8b9007e194245cd0a5034a194626f8eb480a3116c7a980511e2a184e10f8f03084a01ae26e8f6e80a301ac2dd8fef19ee3dac14a867f0bba0d843018e551086209c42884df0ca23ad430981a51ece3cbc02882351e0522ae378832706e9172617f8ff88b8f17242e38728914700440068176837306e405583c49133144c8bd48959d7a1842254d1170951082e17e83fb23fe0fec12782c504160f6c44a80ab037245a244ac3db07f6093c1e29021134d22361e7904290c70dfc4ca4683879e1f843f18fe30eca3f340c181c08c4f0f9c34145b98b72189a420c38322e11c362a9870c86f70c2c1bd45bf8e9616fa382c03f21fd135e2b184d68b9f0ef42e7470187aa3762199c3d506650d2e392834a86b70f9c1ad468f8072416a341c2db1a310e7e1f38d9c82870f2c0a1432b873e0caa334c3e91b15172e1cb922e8b670f6c6aa45a1872a218a29ec56107b20fe4282c5052079105e1f1843287e70fe416643bfa5d615ca14fc3db0c86459a011c29f07b6008a1bdc0b31ab50b1e16382d11bf20b1c168863b053d0b1e0f482d104ba24847cc82f505b622344998915130e24244708937079e0b1c1bd83fb070a24721bdce49241d0b1e0f481eb058e0b143238dc086b321ac14e91b6853f006c0f481e71e2e3c1410c8f2484c307a470282611f2e087c7d94261843208c47cf40b587b2006c0f581ed016a35e41e340b5803607a40f38f171e0a086410d8f25082e3cc200dc0210b5e16a40f481e7016a006c4de916112a609841fc83f3140219a44ce82071e263bb439a8f150b960c1c49981f11301098605a801b1c2a26f200dc0b5004207a40f6837b067a168414f83b307920f6c166892112c6006c37b8ed4803726d447a801b004a079c4c6817b19fa0fa418e81570f42350c76d87650eba09840e1429f816a0d64010833d0b420efc47a85531ff60f7420183ff128226340f48013004a258c0a083d322ba0c7409b87931faa34a47508fe307620a7c0e743bf91ea0efc29e82cd1eca258c4da8e81131916862d785a103d607b41ec85d307f2252c1e3870b1ae90dee1ac874b004216bc2d481e903ce23a41ec916122c6255c33489a305be330c1038ffb1e263c1c33e8683082e3c4478684711b550d6605a80210b5e16a40f4835901b226ec1ec916122c6253c4cc82df1986081c7fd83f913fe19a43268f95060e24c46d4897c86b316bc2d485a10b6603644fd40b5816a278a1a7c50f06b10cf62d785a90e0102d601085af0b521d443a680d913fe1c042d785a903d2241405a82cd13de0f3c19e83db126225f4177834713321bdc848866b10820e5c1bd434787c63314429433d859a27bc7fd853d1eca1d144be899901af1b5450240b5920a0ffc4cc80b513de3a044be40b58ac22252045c6c913cd008601088a280af0dfc18e9284804718ec7124021804607ac1a780d7080207b40db83c707b6022c0718013004202d41e48057067a07a434789af19a239040e187650fc6104c208834713211a3e0718013004207ac1a780d7080207b40db83c707b602d444c802301b2015c19e89c11a62390c04f809d1bf61d4434740d79132015c38280d70ea2278a06bc7051132035c382889901c6008c02b833d03d6079c04c809f013a222445c88f891130f3c1f1855311ee10440748fe68e0b008c4d7434f9132008c02b834f0e0a26f425c8dfb1f851c16071834f24c6226402b88890ea21c1469b8e29013e02743474889869e2264071802300ae)))) (q (q (ReplayFast.packedGroup 6 0x1f41c7819884bb301c0618b66847f0f943928245079a33ba11ecfe310e60d6211dc09f1a3e030c172879484730b8c118c75111ed08be02a822d903a344a115c24f05fe4402113c6111b4e0d52111c42b085a1f6210acb870e9e2dea0ffc3cd1f5507ee31d86b483d30fe41ec854b03d104260848255012d07b62928f3a83d712e48f2402f83e23bfa009c013005d06e600981b883d3004c28241e7802614f20e9c0131219066e00989ce831f004c49340b1802602c200ac0130029062600988de8273004c437410d8026043207bc0130dfd03be009818e81cb004c31740db80261ce2055c0130df5025600988d2811f004c4664029802602aa012c0131191008e00987588043004c2db401b8052004e01081e903ce008c009801b012a036c6e340138046004c012801b012a04e4047409585ce0b1a00dc0950035036e13d81a5011d03661c88f7c816b332478e40958c1e00840f481e720b9023e0108ec904c209ec38a87191c1e13847d8408d87de3faa043c4c5023500e60618e2880470084011825d135d008601080390616004c01281e7125205044b98061826e4bba01cc0b513c626bc0468039010e006c2d785a901b22774030866b08060f3c467839111f60b4420987e11fc607a40f683e30aa6203c479904b028a264438189d680c3021c01c808f00c2233a047c01b004207a40f581e708060b3c082878080c3023447d808d01b22774030801b05a20f3c208868321190236043833d0041021e4f489af07ca00e4925801b004207a40f5808d0c9a233c4a382fd010e24a447d83cd243a1f743f08d0f13210236925801b1ed900e600d8021011200e2043c1e903d6034c434406f848a0aaa036c3cb068d01ae1c58f7c80d3029c68e85c280cb086c7cf40639f723e6c10f8f8280c30f841f188e280bf20fc6828f7904563e22028c3ef1efd013e2a989be80771304843403983d2079c3c04037880249a201ace9319aa395a017c3d911bd00b635b86170d71003602d808f0eb500060178f63005a00047b3800d1ed600dc70480350d0219fc7918f5308de014201bc02f1ec608f411b8f23109e3c0a01ac0011ece00dc78a802f1ec600b479e806900723c0c11882351e463cbc028845f08de06a47a38f53104e395401a8ef50fda3a4482f82b721ba25640308ee8807300042048f66806f00bc7b1822b043e08947048f0302163c8a006c02f1ec6003479180371e2a08ac10f8e0902163c0a01bc00d1e4600bc7b1884f1fde03bc781400d805e3d8c6bb823d044a08c411d8e091e2a3c0c7978041010e0852000c02f1ec600b479e800d1e4608f4112823104761a347048f151e063cbc0008e5504ce0ad44168e90800310947b7802d1e7a35dc14182151ed600047a3845f007100060168f3d00023d4c2378038800300bc7b185dd005a000479e400d805a3cf40178f63001a3c54115821f045238247818f2f00a201040d4845f08de20947a38f531d221a2c77a8e5504fa423a006c02d1e7a00bc7b185bb009e003401d8f03046e382402880691fde06a4413846f1ed639547a9867506c10036027802d1e7a00bc7b185bb1aee003441b8f6b0bba19d415780471caa3f7c01b404f805e3d8c79780650b7100360178f63005a3cf46bb800d00de01a403b8e911c123d1c11f8f2f222207ec13e82771caa0d740358036807700bc0278f62807313747ae402f805e3c5402f8f0304323c8c0368e0900723ad404681a5005a3cf423884611ea63d1c03187f71bd61fbc7b3803b006a122c72a81092125023602f808d1e0500e60178f1500be3c0c01c821b1e5d01ae7808f6a80bf01ac7ae912100be3ad2035c09500d63ad204ac02d09be3cf2035c02d1e7a4454035408d9e5e00bc10d8f1480db01b40178f15005a3cf410e8f0322421942036c613005e089a00cc06d012a006201cc7190e2a03947ae402f807200b479e802f1d6a11b406d4039833638240468f2f007207fa029c527036900e60178eb5005a3cf40cd8e091ea603dc0468f2f04663c0c0c48039217e19ec7488e5500a6023c249807f0ed61fbc21e858d0d1d03de7a98e0901ee240c85f8f22811b00b479e802f1d6a138c0464189833638240178eb5031205fc79790af1dd1066e0168f3d005e3ad426f84731eb9017e02f860081b7137c7ae405f805a138c79e402f805e017c7048473007e11847ae8ee10336414a02fc2230466017c797408d8e2a3dba017c02f00bf00b479e87190e2a01ac7ae402f805e38247978233044500be0f48069007e408c14a802f02461c14230802901c603347a3808d1d22017c8628446805f01a481182950be2367c1fd91031e0611cc7ae803f1e5e07a47748375030e0c94014808d08e211847a98f4700c200bc74890bf045a3c8a017c02d1e7a111c3fb87f90ff61fbc3bc881f0076032425a8516805b00bc704802d08d63d8a016c02f1c1211947a981d31e8e036c781802d0ffa21241188f230b7a177c1178f151fde4aa47b5422f81b63fda016c0db1e0600bc70484691eba074c7a385df005a1b049528ee91d221c1408282311e45036e06d802c83a700bc22b8e08805f00b40e98f63005e088e8908f0283ff08e4791402f83a63d8c421802f03a63d8c2338f5d00f208bc10e82331e463c5479790bf215e3a442318ee91206061422a87f483a7074c11b91131e05) (ReplayFast.packedGroup 6 0xdf40c6814505a203040d8811511090d261559028867b059c4f54267855635ec1a4826703a2154c155842d085614bc3f4833d07c6103c1c585de867b0744133853d06790d2613381d1067a0d241e787f30a2d0cf60b3858903a10a0e1558d7a84cf074415585530ae620c43b28813105e20640b38599085a164c21485e1082613e4371885f10ba45742cc8427085a162c36784e482cf0aac216842b03a247ec43b855109361e74133812b03820e7439d86d502ce0a0c1cc8725201e143440088110e3e1b242d4426782ce0a0c0f7826707320744216842b05561c942a8900f0a1a4ac419e4267885a10ac0e891fb10ee0aac3928551201e1b54251873b0a320fac133433d82ce0a0c1cc81d1085a10ac15587250aa2403c286849b0f3a47ec418872103561824009833d0af60154457433da2ba25b2141c8d103a20aac216842b0e4a154428a900e82cf059c4d881d10aa20aac216842b23f620c42ba84b10e4a403c286849b0f3a1f8c43b83cf07ca331c2078fcf08221cf436a837d031a0b44343864711b209de38f87210d6a1b44302808e82cf05f419e89b102ce0744216842b23f621dc66382ab0e4a154480783cf06ba0a0c3c5827682cf059c216842b03a247ec15583e50fc60f3c207838511e1059e0e88551055610b421591fb0e4a403c3d08377028a059c7e6851886ef10b421581d123f60aac2a883e509361e747e7812b0fc60f3c207837d0e4a403c28681ae867b0744216842b05561c942a8900f0a1a126c3ce91fb0fc60cf40b084af13610cf60e882ab085a10ac8fd87e31362264c1e783e5070a103a00ec3d700390abe31a924c85570aac1bb83d9055e1e643cb87650f3a201c40a8831093616f419e89d30a961cb44c486c909d50cf60e88427085612cc24c8445067a1894459858d1272175e183916e8b7b0aac1bb82af0f3a126c3cb8815140626240e885d709d61634282c6c9247d126e0e8842d08561c942a8852e855f0ddc8ae82af13110cf60e885710a0a154c098891103de2372157d15d03a21d2c4c181d10aa21c948ae82ab242e0cf42b6851512da0abc4618857112d0cf690b81d1085610b42a88725100220448fd8831084e15c419e84e502621b24972849b1196249442b91e3113d126e0e885c3096a22ec42b888e85570ddc15581d113861c942a8842b085a20043c9915d12c90dde155849b06ed14f64d883f90a790dde15581d113620fe41bb853d8d520d22230c30122dd0dde2eb8974818f031c1bb4071a02a13fc0388100875b143439043478dee3d9429c8327212e424432e8659011e48040104327864e490a155c1d10e9e1d441d683df07c60aac1a3899f1b32242a1a3c3df07c20f8c1a388f106de24fa1a3cd990dee06741a342ab940626942de8a030556237430785ca875b07443a8874f079e10b421582ab0a7a177450188dd1312175c8ae81370ad21e4c3cb88010f8e205430783ad09d6172c36489a525ca0dfc23045dd8a7a07443a889e50dea25d42eb915d0a1a1e5c40a860f24fa13aa29ec1d10ea214f44f9850f0bae260a29ec1d10e9e0aac2de85dd0c0214f40e8460183a217842a785d7123245b44a88531021a3d94475841312b917862eb89788bbb17744ba45df83a2143c4bc45dd8bba23548ae8797102a13ac3648e071bda272c1be8f7c8bbb074428785d7a2ba04dc3cb88150a0916f60e8842d13ee143c2ee89390b7a274c2a586390bae1ca22eec42d25ca175e3648817131116f62e18797102a141409b89888b771be437780208557074428a82aa8b730b5420c45b78cb227e213ec3e104f913ae213842d026e13aa04ac563012a07722d7c6d525310d2628a83488b53109c21684ea8b1b145446e83f30693143c46a428380120014216842b07c6200414187e102b20d2420745898a1e27da29ec50f13b10d76216842b0fb60fc41ae45198a1e240228bc50f136d09de216842b0fb209da282c427085a139a27dc6431ff113ce1ef83be89c310b42158553201d126e1f989b0892b197445344738daa0e64236c527035511a6067846888d747bc0b584698196006a209c42d0852104a233c2ed00d90cf6213842d08560cf20b5c0cf02d5118619c81f11271117e2b281e888ab13fc7a441d183a2277a223c13709cd1116213842b013e126a157c427085a10ac04f82ae8827055c429876109f5102635a83618da2036a1aec28306b313cc25143558a9215fa1a3c3e107c6239219ec82109cd0b3e1e7838d058f436c30841d199e20742133c6fd11e107464529087098212c40e88267138d0aae213842d02624abc6e7427b8c421ac20e8c1d1136223f40d1c3d90a920fdc94b855f083e15fc0d185190b0d099e213842b227e35220e8c1d10a4617044f541d183a2099c84341d18a46160c0e884cb1149074629192cd0556148c4f281d104f623420e8c549058e26c48e190d7132615fc4a4855b0c9a07444ec42c787e20ade3a682b485570fc406189e5129209ec46882ab21ae26c415ac2f91aad0abe329849a85571d3486b89b084f715643928427085a10ac13d874d1362211c36489750266449213dc52304f50a0e216842b0a5e1ea40e6427d85c2355a13dc583084e10a47a484531e7d09de1f185990b2621dc3d087e309460734861920e81d310b4215852f0f521e740e780e90385099e26089c684c3)) (q (ReplayFast.packedGroup 6 0x13c641874f195e29fc641834d067a104c2cc91c91f6d0d360278c830e9e03548b68531069a474c657434d94fe0d3420992e50a3213ac27d8ca31f5e2dbc309809f118d13ee364834709f630cc4f38c5c89f7104c04f8c031f8a2d8a215c95101dd0d369728caf050a02fc35f865d0cb21b4c010404f81aa320c027842b09f629fc70382f30ca617541a68f0489f710ac6418a7f09f60f942c544fb809e035424dccaf1c0e0a1405f86bf0cba19649028020885749c4027cc8314fe013c1f2842b0b32126c02a91b51061126e4d58bb48857320c215804f9906035453f804f069103c60779214809f29fc209863b07b6254497283cf0456013c08686130935013e07884b516b62fec1e7804e81e317841708bfb164e027c07844578a2a410a215c0d514fe104c87686470c760f3c7d5860f05a21aca1a4c0bb0557166472b40d5995629fc06a82710556323432a8efd07b60f3c65d85511f56115c2ba82d110621d946a48fb71942026427d42ab81aa29fc64182f9097209c41a48c47055645721a4c3cf1f550aae3b28831069109c63178c8d0e96323a093c2ab16dd035606a82b519050356656842b01aa29fc64182f9024e17745b18601079e0be425c85991f6e1e643b287830fc603ec20880c107be04040b08b9f04e23172300c0bf050a48143004127824e29fa2fcc951017e1804142442b94fe3bf46418a7f0ca210ac5de45e18a3223dc6ab8b5a846325440c7924f02721bcc90a400b82b2426c00540d5995629fc06a85e1190608c432a84b90bf119563178bc7085232ea2fcc62f0bf232bc2a891e48bf32f241e791408463320c53f80d50bc217e477e8655160608c454c46559dfa0ad447b926f166d194e2ee8b168bf317e485384050aca366466080bf050a481466586018dda04e22fcca7f01aa02ec2cc8385242109c61e684b9014218942fc857b0a56127440487e90f7209c22fcc3cd106220ec3d887e904e305dc1d3921c82ef0284312827081ab29fc3008cab01aa05dc53f8653056b1d44656417781aa2d442a98a7f191a12e457492711fca31ea093c4b90ca1035653f805d24e229fc15a8c8301aa18bc77e865515e62c141178ace81ab06dc127840124d2159485380d5024e36640bb42b5856a017453f42b594fe3bf493882b4885b2f5c2d68c46856b10b453f85f90c5e0ad4606827d19410ad615a866b97f616b465142b588aa18bc15a442d94fe17e42164655869220ec3f488388c83190431980208c5f1d443a78cba8bf329fc2fc805d14fe18bc32a875124e2180a32aca7f0c5e194e32884b90bba2db2328d271197d18be5f88b510bbe49c463d4603981a32842ef8b6c8bf336642b28405254607622f0c5f90bc10cf619e86028c27323c1708c0e878f0b7417b8c0c81cb093c20180e5078d180e5c082e1175518061798c828bf30bb41788c8c8bc32eac17c8bc68bbf12d47e445dd911203c22dec0dd09c313ac71444b7896e13822c7c8510b1d11561f2845489330f8424c4589873241ca2a3c5470b1116a62a98b6286b7081c154835b0c8e1b5423c44eb89d62d8a2cdc6e523c5166604f809d1769164e25c8d588b1b02ec72b458b93562ef207ac3e507c62dba006c3e301e9000e001800c8017000c00545898006166a2c3c0031079151e001875e8a8b000c3ab453d870e319228cc3e307c22c9a28bc3f507ae093c85d8ffc80130f5c00444f98a8e13043e944eb8186300a272c4750bf21e6a270c0c301f61df43bf8fe3100a455c68f44af86de32ba24dcfab195d12661ef8be488af303465d82e11f5511561f08c0e88a30b841f082450fae11420ffc2ed03fd111633685db1ed910b66478bf100a2323200fc4050aca360c85391d3003e332a215cfdb180510a61f289aa884f0c747424413896a325a1e1cd271b76497c1944385897212d465043778c2231121aecbbd069b07c461d427b8c8e09ea1a4c5750aa232ba07ac3df1689039e078888901ce03d47f0433d85da3fca155cb2700a22db2039d1bb041e01cc83442978a4a46320f6c54903d90a0e4398d7084cf0fe4806422387ea40320e8c7a10f461d743e882968397208c825416787ca0b8c7ee86e88173157c1fb83d90b0e02e41aa40f3824e03ca08ac2e307c24112079c07302ed039612784030cc20bfc0ce900120ee1b142fd80e50b9103b606e8e9281d30fc43928fe310e60d343c4407f8a8a15ea038c3f11eee0f0c7db400986124592002c5f900e1000e0b389eb0006429c00282848007000c47e4005855610a422a400383a20aac0018d7b09c1000e15584291e920aac2138f3f03a2154c1558283044620c42ba84b1085610b429787a904ce115c0028003073a0f3c1e981cf1362030470580ed067a04641838b8e8007115c0e8855305560a0c11188310aea12c4215842d0a5e1e743f487a90386070404c800307c603a408a400383a2154c215842d050614bc3ce81c30132070422b82ab044620c42ba84b10f52099c276800303a2154c1558283044620c42ba826701e60cf2001c0e30005001622b81d10aa60aac1418223106215d4258842b085a14bc3ce87e90f52099c27683d523c646e40e08099022a0cf4001c11303a2154c1558009000a000c06081cf0396382c1f481830eda01fa19ec33d07e6226a08ac12b0a1a07442a982ab07c6103c7e68349039e) (q (ReplayFast.packedGroup 6 0x6613b83f707ae006420f431792a21c8442a86f90b7619040c7825313d9006613b858107ee158c0db830907ae159c1ca911f03b205a49388951027a0c5c00c84d10cd6110c88c8f331d52138c7a8417982f237d46ff818d1c051fe696b8f5b0fef138c79a42259e9a3c341128f1a8feb2af43edc0c3152d1e7e2a9879f19cd177e2dd87208b1712e425a8bfe84ef177c2c5827712a24b9436887d70cab29bc3a78a848bbf162c2ef927101aa1f6c32a8bef169e376c3fb46558b1649c42ef87db0aa245b429a853301aa254431d87f50a42426490186d50b761954129861f0c8e1cfc43b87650fef31e46898c268feb0f1c2a88ae70fdf309c3f6c3d320491f6e2c5895125ca1b443eb85df191118be18e812f24e50a5e0998515052e15c22efc58b04ee1d3c938895125ca035436887d70c5e30241708c9d0bbe2da2317c2770b16254497286d10fae45b429986c90e9e18bc29092030fb63102317c6c9027a47d43178c410fb21f7609985151d4a1c5c75547db93ce31aa3ecc9e715c51f5e24a85b700411f4e36492848b1709dc2c587b994de1e2e3a88a828b1749c413b858b0cd6159c268878b0f53321c3cac74b19111e2e1c991db0ed9162e13b874f0ea232d413b87510ace1344335839323b609742c547818ace32fa3bfc6c51d251df625985ac8ef31454576476d81ba1b14743476b8972321a362c6c5169d1da623a8767808611f23b0c8a921d51d7e1ef83e114891d6e12980208e8f0f941f08c088e070be47d546ff87be0f845f1468782622bda13bc6ff14de1bfc52c83cb22ba1e4c3b288730fc620c43008a650a3e413437e8a850aa20f9409d85750e7a10441be84b10c8e0b44343827715051bfe38186ff0e8e2d3c8ae85530f261d947f1883119ce15d45f784b901aa321a3a3c6ff0e060e4c644822f24e231e2381cc270dff1bfc25a870301ce49c45ac47038e060e4c3a383e524e212d433580d5026e2fe41708d148e8f49c42c94703896a1c0a37fc6ff0e8e039c91c87e3106218042ba8b430aa241345b447478dfe1d1c2a887598aea1d5e91c88308e8f0e4c28f915d0eca1f8c3008c6b0dfa05bc8658675089a063a39cc3df19c51c666e68ad48dff039c59a871910621bfa38cc7651a921c0e9388c308dff15d42a886fb87263102371d23914b11b3e8ae8b308d8f457461346c581862fba360d15d185d00de12780368d1f04f40228eb68d1b12d402a468ba2ba2952340c515153919ee1e781148b572a0c2598a768653154c7c9426384c60ca485042638b4a16ac85041258e8a1d1c0928262855b0b441568a4a8ceb14cc88343b987ca0ee2335c4b9096a326a32cc3e50cab0fbc830462f8c5e2b8c1bf8ad48ca707e414646518c121834010462f870e0e3461143298652349a314c6ef0c81184e3268c9a8c0713543634601879622422f0c4b9186d172631d85c88bbb0c949344593896a327227cc4b515e112be28a8f5e885b14541df43c7896a31e21bbc4b516b10d36103835085231984433404b80960a4215bc5bf15f908ee972916d0e1646f209fd1970019049e03e92fe809f013c972800d061218ec1ec8421077a440202ac5530ece339a027c00d22a229fc93884f900aa3ebc093804f078e180a027d2710ace013c09f823b181e0adc117842c80ab13e40068a7f0ace49c402781ef00aa44e416882fb095e17741a685510b5a3a7455f434d960a01f46e981be80ab00340f784f914fe159c938804f00aa0bec26885930aa20d3441887650bc20ddc58145e18e960bdc7d645939946027c2c940558ace013c257813f00aa17765818cbb0aa23a7202ac5930e9601542d68831157e1d940df4593960a31c4098851500fa06fc1c48dd089f329fc2b39271009e13442c98d9909f1164e0068a7f22a213ac2c5c0dd1d0d13e600683f907b206dc2fc8565050a02fc823842b0c3a0f0a257d251009e027c09fc66b194103de07b819c807f00fc09f4385978e1d2c5e4434d8ae215d419e874b0a2a2c1219ec51516050ade606874b181d0a5e8188260809f164c1c28cb6801b013c844800c8457152426487d2801b003465641ed871a04bc314400d99060a5c0f6800d24e229fc5de80f5045626aa006c1ed190629fc14b804f24e20be422e83cf001a0cf415b840a867b30ec1bf8c64856f12bc3f141ed94fe013c14b8c83056e0be40f69271079e2ef4115809d13560f94623891316090ade14b84f9009d0a5e656804f190629fc14b8c97056e17741f280f503da2c1215bc3cf05f20adc1d383a507ca311c6a4812f071a1e643cb87b50f8e05dc9428bc90d92463a15bc2f9056e162a14bcc97009e29fc641834d0a9208c422e83cf05f2178419e8297159e2b7420c8aac867b11741e782f90679178617c83a707be2e7c6a48d1b02ed0d361a68c9708aa177615b8cae8b170b3c623434d992e117417c834d0b1613ac6a7458b8a9207b42d98abf12ee2ab21a6c499079e0cf629e8d5284571d34657404f809e32aa06ac3db0c7608ac972404f81aa29fc027833d24e20d342ee8c830e9e162a2eecb6309d6320c1f18553039e1e84257cf8b1779126e3a78cae869b320c3a7849a867b013c06a8a7f19061d3c1a680bb0b320cf4257858b995e13ee33089f923a614c40ce86f30dda03c40479200895f16f453f433d81aa013c641874f095e) (ReplayFast.packedGroup 6 0x10d62108107223d06060c08434878f0f1c53744e3862e2a12178c3db09c505de178817682cf1d340b3466b904a140e071850286cf0d9c6c2462f87a618ba2d5c66b0b5501be16c806e919f0e6409e46f187d6233a333c74f0ccd17261ed85c8809f006402743278de20c9a25dc0e3097523561ea8e748337185c0cd480f87c6203a469c51321c1233e0a68d2491930f544d945578aae4bd245dc0c1011921761f083e507c62cb235dc3e107c62caa2b5c3e107ca29422b4c5b106f109de00c8a38847715a411d88c904ee1aec2b5856d0e9e1d4457888bb19391aee2b4823b11922fe45788b5907c2154c6188515119d15a613b84b5047623242b480191452285435d83e3059e29622b4c277096608ec464851f10ba15ac2b6874f11a622ec5b48c09196a31041c68133252a261463581450dfa19d48b685689177147c37a904d11762d9c6348387029204c44c248d38a3e276c57f860f0dea4134566871b0e422b6c18e86c906fa443a42ec51f04ee217446448d196ce31a441ec5152491164e3a784578b262a1211dc4570ac6232413b83930a3e20f4468856d0e9e1d446008af719521a1c7e7813d18721e5c1c682cf0f223b2c0ca82d5028a08ec5dd48d1872620f45788ce3186120f61f083e518011d1e1e783be88af09dc25a88c907261d1c41e8019142a28c451d8a85079a15443a78456907b0e4c13b84b3119212c4468874f181232d42b4860f1079234628f885d90ba04f44aa48cf871a0f2c1df48cd8eca373242ec9db157a212442e42a187da36240a4831d07061e843d18d3d0eba1f4415048c995ce21be28f8515027a4ad241cc5c317511fbe2598c868fbb321c2598c7884ef20e43f7874f0fba09dc4378b2d119a2b12437c8390fde1d443ee827710de2334592486f859a0ecc453904d15862adc4378ab49173145447347dd907209dc3f787510e9e1f7445c88c90a2a22e2464c7dd11922da245cc74f15fd1f763ee88b9119b1454464c553113522e637a8553209a2bf445c85710a1a2b6c56689e70c1e49f245cc8310eca457456647dd8fba22e245dc60f0e361b4c45d47dd87c22d9c09e8b35071a0b3c3ee82d525ca2c5245cd04d153a2a4445382cd07662a3c437c13d13ce04dc3648ea90d3e1caa3f7cae71172154c3f748698a2a15c2432c5c3176120e6437883910ca21a2437c83917dd219e1e78fcf0302483a41cc8c910de219413b88670aa615d441d87e91071219e4338b68919321bc13b886523c215d445fc8310eca184461348b984ee2d3a437c86510de2b9a432c8b91192154c43288bf1579232e052811f000522fe46485530aea20ec3f488b91122232c45f8aaa919722e4464823915f9232613b8b25117209dc46588c9209a229c16683b31eaa1a9c34f8f250e560b543648b0f13ce2c32465c8b904ee22fc464d04d152e2d9c5a182e31f961f9c3ef88d6828f154c2ba88310eca20bc7f181bf1b9a02941ce8329039a051c00148b9a09a22e2461c611166122fe972895111771b443eb48b984ee22cc5738575105e3f8c628904b169d22ce2a98b4e915f0b54558482d848a20b2447c5c30c222e2a421c2e3187d20e616d883884ef210c1c9888f0e9e3024421888f07261d3c13b856987c22bfc5e182d5059e310213bc7510e9e09dc45285290ad232d497286c9102e3102452d2bd11491c663088718914b2124584489f8c7620fa44dc5b10ae122461f08890912f170c550489185aa3e12447c39310861d1c434886f19c6222662088858aa216c4460486f95fe0f3c16d8faa90d32af460488678aa221962d8857490bf2bf42d68afe90bb27245554855870e150a421cc7917de2b9c421839310aa00646448ba90aa20f548124855872621246448ba9109f1544425c0a71d39212631d8845861620fa421c393190e16b4644483f899a48ea41ec30b0c761ae241bcadb06fe2b32416c3d5063a25aa150c2a106a1209e63f874b190120965d482d705e22fd2411c64d190d208663f82f1174d1aee5188a6e8d6b45e45fb450385f21aec1768b84878b137c78e401984ee454400c40318062140c1e246298d721ad430290fd0c5219c200cc01904ee207e94f83bd06120f5c9294095a37602523fecf1f1b49006613b83f3003249c43fe4811827a3ada1b3ccf706ce0d9428340438086110a04acde91b6e02522ffc44d0c1217fa404c64d20051ff62d58a4b150a16b45414727825e290a2ffc6f90bfd1c7e54484b314f917c610891870be21aca20dc41b1c0118a61298d0c8c070f9c11344bb806212ec281c62119f102566f48d870129085e10b8502854712d461842259872027c0df8ad4803309dc8a8851f04ee00642118951003209dc1eb84e3044a4b5431d92e50a6614c488086d10e2a140412980210bea1aca112c27707ae138c00c82250e2a1cac31982a30ca1089613b83d724e2159c268866b003245946c2822489c71bbc271431796d2030c60442a38c060eec210406580ca1c8a00cc27707e60f5c2b38309003249c433680dd09a20a8c18b8609031e1c9c39586290e3d1c9e29a86d10e4e21b432842a38cd60fcc3368395073236147868f4b1d123d3c15185151579138e37c870b09c5019623a806508f91fee6e587fb0452368a3fdcefb04363c42032c04320f5018e0318065045208d47bc44e38c821caa032c0651f11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4616838f03e204bc92c834107561b2413986210e52147c33a4779a3b61de4434c74f0ea232d23bcd1db0aa624843bc84b310d11de63bc87ef0ae124862a9882f10623f8c3b2904b0d821d2c4358c570182082a402c13d026220142b6851f1d5520162668ea88d071d94447418d921202540c68683124a20142d88920900b40bc40e8804924b0254484818d0d060a444788095121206343418291124a2304148883110761d943f488d1072204ea492d02f23c2248e3b2891d90622302341c55310ce23020c6c095123a06343418921a3b623c42bd8b66900b2d54459857a8d0716c40c68909169d063648e8909012a476c2a988050af615cc6438187879e0634341920f0f26061c4c54805905e20c441d8fe30eca1fa44028553105e3f8c8258c5110621d944178d330c2230ba48ec0d5012906367e783cf0d060634907486790761fa44188765105e3f8c447880590ce3f3224fc49f100a3ef248cc74b16cd245e8718094922b154c4814913905e20c47f18765209618442e18b889213458404a46818aa2242434049118eca184a340c57b0d0215ca484c8310eca2382479c82f1fc623768258c68917320bc4188fe30eca412c28046138c22170c586452b872a34ea294c6110b862e5a274c82f10623f8c3b2904b0c22308a24ec4b316cd08ee1f3823a811b0b64046423b840e35ca0cdc2371b25025611d83f30129051e25984b5149d025604a81470476066c55d8c010e9615445ff8bd30a2a127400c843596fa292455d8bd302660f6405d813d013a10d224ec30d118a44e45918fb517c1066e04a81470476066c2948ac5182a12cc28a84e90a2a04140538b870dc2127459645298e96301a274c41b14a1066e11d8095033600642748a0b1542028455a8aa107b202ec09e8241026e242a274c095003202ec09e88eb1a1512762a98fa117b9025611d83f30129106e25a809f020b04c474e81bf0a5614a43cc8797100e205424e861309d1025604a81050032106c5dd8af714fa08ec22b8515048a0b5c8f188c90f2e1d943108815106249342b886c90a521a1c274441b820a025445c841b01420b5c25a82450b860f543cc87830f6a09ac3b781f115a922e604a8105150910d6120890a883700645e1410591ba041404a8c9c820b08ec1f988f3012a08ec45c890912220f645b483f70ac61b8421a8d83223e403410781050482106a488d1f522722dd41838977163922e647980950476242457f83ed11720f640a4916318d524262598cb491e708ec18682670337066c11d46138c4223ca13bc6e5209506ae2e180a71c3102a628f81aa812b08ec04a80a90c2609dc12283d900320fbc392813d048224245098ad915960c741e882bc9213006405d89091222306428a807d07120f5497f49118266243e04e890a9213295c9788a6284ef006413b8aa917362e3428a838307a6049a481c5151f69184e898823a857b0af48f140a9812a051c3a5873301522bd4309866d026204f475848fb9b1223d634b87a08153025411d8af111f60c3489c88c507de1c940548b4116662c4c09983d1128647da054c51511f6154409880a91b124a543d08b8d0d2f1d942da40a9861a44e462d40958476051c47a80a9003215443a583130d2e0fdc05d9139012a242450c8ae12512240a484c909096a28fc53492f114b9242628a884b1f422e5234bc8f50152006411d81470e96147c34b8a19153a1c34558469786261a5a47ec29716751a5e21188cf1b6902a628f823b07b223d40a380a907ee47d43708435083e108488f8095119e0414120841b1b6a276a054c74b15fa1ccc336874b0d2e15b45b3813112121b5437e8c6911fa081c1c481490151242609e8d968d2f44c45b3855111fa3f8c28a869691fb362463448f591fa242400c8aab048a029c2e183d50f321ed450a8acd05ae23d2484c23b07b223f400c8241027a02ec48484b51476011452c890d814e242e0f88e2c921323f400c8551109e24167f287ed1465240e16e82071cb9240625a8a1491fb08ec399819b8a3e066a47dc30d113d23e61f7872513f923d60f8826a91e71b24926462b8c222e320a3c14715e2051c11d88f30c5600640a3851511e906ae37e81aa91eb154453b91e9176520f61eb830722c918ae315814711e608ea315c14717f2051c41e86130e6618aa41ec23b028e0c34462913915e22d6441e8c5a91e70fcc64e41ab872a06aa478c55116d123963088bda91c32cd43088a9691af235c54f48bd8aee20c43b285c3112e402c5bb41f980521904147828d04a622f40fc802091af402c59e45018b862e9210bc2170a01181e30386b691a3170c58e485f8b862c6a257c97716e9051e46e823b028e12d428f885f033612bc50a485f895e276a3b3c5c31555051e46e823b0a3e235c478819b10be038c1ec876722c623440a38b2491a316b4468476791ca23820cdc60f099a0c3441f80df0c6a14240cd81d30ece110a470cc0911c232d2472c307113e217c28a88e491af08ec46e83d911ae23c600c80bb11e615442ba88310eca006496888f091e704f405d88e91c7231040978afe91e3170c51d48eb813e48d2474c09f014e2902472d00b1881235e1fb88d691c7170c5bf48e192ee2f0a0a3c945028d237e5f592491659217e42f8abc91bb0fcc11d48d98fb6285246bc4351ea9209625984b51431) (ReplayFast.packedGroup 6 0x32bc46f80950aa213a464684b30aea20c43b286818c2230a2274c44511be02542a884e9195a12cc2bd85ad10621d9460189170a2f0c041fb824f122513a62a88cad096616b42bd88310eca06dc03f861117ae075428b8b90888b237c04a84450d023ebc461817509d22d2c0a68eea89d3144c274857291873ebc28988c316ea12cc46b48c38a2615cc4188765105e3f8c47e86990182230c03f861117ba082c5cb48c38c223132340cfaf197615ec41887650c22311a222c09511be230c222892d0d01111604a91610889244e069901f03a9230e4618c8291bf025446f8913117d25166418937937224dc4184943864e023a49bc765107122fe64188bf1371244e18283f51226034c49081d523460edc80f491381aa3ebc49088c1122320c44898910925b0fc448d48df812a237c462892d137220c43b28849111d24b646f88c523e6212446088310eca245e2e18bbc91bf3ebc49689371242245c4dc85131062237c3b288fd1283184459e49178a2a245a49bcb5717ee23f4647492d925a24dc4dc882f10623f8c43987651162128449fc611165d24de4968175126e2d444c78c52926f0c3449b8b2707de14548bd864701bd24de460882f10623f8c3b28d890c223072496c921125a230e4dc882f10623f8c3b288b1118524b64908b5117e223044178831047a1d9479285c306162eaa490c30d22710dd6390837506e61814683491798e249245b749058a9e32ba47ec3ed123500b641f8607005a18d404785bb10df1b4438d4095812a21bc578459387ca0f7c6314187871a164a0c0c3cf0aa60f8c0c38573077e060413a47678c2230922c9c387183115de03e8389032d10be3088b32831b084c2bb416d955247945094095812a1d9c21784b3096a06342c991db02da24dc53947ef89661fbc427c74f1969164e0c6842f0ece0254148816d0ac7164c1e3418d885e06342b180951b7e245c2d5442f8ece0634482842f109e0e4c42cc8590ea21d2c577485996121d3c576484f8ece241421783f315fa1d2c57f44a595621d2c559442f8ace1d9c482842f02da006404a84d123b624e405d8e4b014224b2165c2fd059600a41ed885909491dbe2e187990f061dba217c095031a158c6df8019120a1d9c2b384d107e602ec42788fd085e15447f2484f924a213c5424905812a0a444828aff120a245c3b3874f15cd24160b68095120a248414885c30f321e0c3b78a849243213c482c09502da00641488bc302da00642a8890492030e0c97448fd8142392a3d6cae715562bf40edc62505de076a3b3c16d003202ec968816d0d1d10be474842f02091ade3088a328a031544644416d831a158c6df809482d317dc706816902da0f6c42c81f8882f1d9428041db879a397c1d381aa831b076c0c68a9683b724840c68aff082e00640ed818d0ace1d3c3a586b7104a2ac457683d915a609040f8928a8d6f076c3a7818d122e2b9a20bc18d15fe076c0c680950e9e1d2c20b916115d9105e0ed874f031a025406a8ae7012a0c1455583d9227241cc1be84170ecd14ae2e184178f2e1f1c1ea8adb159a0c7409b91be8413457455141db831a1adc0ed8209104a154c2ba883b0fd2006450a8aab082e2b9a104c1db0d6e154c0c680950a562bbc58484b30af63f8441d80c10fd227d4559820b04122b8a295c18d0d6e1eb441d87e907e2076c29588fd1556487457348fd90761fa41f88ab115da1e061738f848a57063435b87ad105e20ec3f481db012a34cc29544d589aa490a295cae715b642e409d41db8d6e06340ed8825031a1adc0ed8780878307c456641db95fe1eb4417809507ea0c04922824f078220c43b2852b0b86076a3d6c55313b615d235bc18d11fa1adc00c89010aa615d441887650b8628240738aa68d6f23f40c68aff012a06344a084b1127e035435b87930ecd1ade1828fe310e6386c43591b70182191c08c87ad0d6d24fe04a818d01aa24fc5554941812a03542a9818d0aea197c418493f87e20254182876715ce029c7bb82a50f25249e174826e91fb0254181818d01aa0f6489c8241027a23f456a8ab303e204dc76248fd87ea0c0c0ed876715b61e4c1ea902a8cbf1d943b341db95462a941e990c722b9063604a91db124e197c0c6801903b602ec14b809f0a2a147c7264297945e1d3c51241db924e197c0c68019122e0a5c49f84b5014223f459e81db16e923f62a8874b11f924fe517874b14590a5e50e84b5052d249e04a91db124d24f605d9210927324e45d88751179d24e63a7874b175d249e4938553096a3f92499c1f1187d249e32f818d124e24ca49bc74f0ea22a22499c019017624b40228931827a38aa496c0a7125328dc3a78a40924f245c0c680190cbe249404a83f507b202ec20f88cf008a4b82492ca410e9628fa490d1db0129197e32f818d0b56063432f8780852f2c745868551052d24264398fe3217a386c0a28d40900b12d4514465f831a006405d865f25a2395c0538a1c8cbf063404a85530cbe15cc2ba90e3030e0f1a32fc18d0032025487188668c0f197c30347798ef21d3c3a88b748ef32d543a58b56831b02540c691db12121de45a7874f16d11de604a91db100a1de449083e30e9e1d4406c8bce9243476c2a9892117623254259884a9243154c3a58baf07aa029c2e187930f321e5c7f187b50f8e412c85e8c57028a)) (q (ReplayFast.packedGroup 6 0x11ba07bc5b70cc2474c18280f70a6218d42e386b28b43052c1f6833512f61e843b2812f0b862e3a270c8310eca20bc7f188e31b8a2382249c2d31c2511be2d086f7033a320c1d7cb4f184e4bdc5f7434d848a0c741e881f1069a0b4c6dc87ce87471b7c4b342738f261e5c40a84ac8023184c04a801109c211bc8f98513111e1d9441885710f2e20543cc87b50f26134c09884ad09ce1c941d783a30922124c5d88c2f03e209ca309c09500221384641846f87b2090446280bb08de144c2a7861311d218a425a85e68c5304f40228a411216297a309c3d9048218a409e8613096a123c022881b0e821b7c0a682868e8328d44868a528c530e54314468383e20e3c75d4629827a144c30984b5008a18a40538e2d1c6208d43078e368c5312d4519860f07a60e3c97f8ecd046e3aea309c5510a2614a645b857088df231405d809514fe12d42cc807d027a04c47198def08de145471a44e1802202547d784e11912320c28987250a5240bc59885778f2e1e740978fa1102a22f2294c8b10d061e82270c3d9012a3ebc309852911d202ec871916302ea38ec2bb84e08a5302547d7861312421d04289852911a22d2c59e8797029a1e4448045298c5214a43d047419f5e2dbc6388903188d184e1ec80950e82438c8b1861309c302ec53f84b50b32392c25f84e08e83025449087410c2720cc309478d8f1a2402309c5130e4a184c48887970f3a15c440a84d30262219a45ec4d310cf14b429748339162123c3d0474192421d0458b8b4525e22cda3a0c9210e8224842e187931fc639146324741972224545cf462990a631aa2f3c571106214a63b28528802318a404a863b002247cc84a85e70e8215c44188765091e1b023a0c845078d1c9e3b2861080234b9436480950dc2004402784b10a9e144c2b888b70449065e3c98797032e200235bc14d044d089609984b51b7a297a099c54f0ae220c43b288c302660892314c0950c5219ea34cc3bd24a518a628992e501aa1b2431d84450d3218a461792f717ed1a666de8b308c53144c0a583f111ce12c425a860f0d720c2c53744458a2603547d78009002212c42b8882f10623f8c40c87650c5211144a04629916224fc36f8263829a363a008c00906124b9436880d522da14dc29883db0c7607ec35c8d6724a618a42f683bd0022098a33dc63b0bcf21140274445a0963e4419a434989a216ac7aa41258cd6491a072cb2b05de2c2a05ec12501ca02f404a83491b3211141e78bbd0b861d943f18d8118c90d260c0844516c501fe259886700fd049604a80bd01ca20cc0924093808e024a092c517024a179c6cc85f90932338c5eb412587b60a541a481b7080a15946cc80bf050a14f409285f3026242cc8d88ece86931dc42d4867b0691179e0c08b628a2f16dc8b692e50a62254421586d10e821974010434983022db2072c0bd01ca145c25a80e30ace32fc071801e81cb145c25a80e30692153c289857110621d942f380e5205e145c07183490a2612d42a7857110621d9448d839d037503962b3851701c6179c1a484b5017a03940718cbe8bef1b1434c40e587b6038c6bc80e50e4d179e2f380e301764b422f3c0e3017a12d42b39197197d145e28b80950bce29fc2a785130ae620c43b285c30d6d179e28b80950bee179c4a248678c4a455a2f3c0bd012a009e2b284051b06429c87781b707b2009c2e982bf0bcd17de28b80bd012a17dc45e893716a232342a988670af522f645e84fb0e4d22f66148811825e20422fbc517017a025407e85f71067144c2a78573037f20c44098765037e20ba2fbc5a9177a01fc65645a1861a168437b909125f617dc0ce8d06869b0f9c1a64771896632b228bc095117e454404a80bd0ee2144c1eb88330a2e0a1409e80451db21c2421586330e55145e28b883586fa174a419c2b101791dc61588a7e8e4f153c289857310621d943088b3111fa2f420dfc4d31b9a06fc09887708a2f153c289857310661e4441887650a2e1844510451791fa1c9c28b476f871a31022d8cba511222faa1dfc401122502f605e8095077d11162a78513085b16c42b943bf888a32ba05ec0bd012a10b41e785510a260f941c883be885b30ec2a8838d07ca0f2c21640bd817a22f46444197902a14b205ec0bd117a065a2bbc14d02962d2a1a6c38906990bde0a68576832f0254469819711d212d417b854f1d390bde25a876f1791065e46984b5009e153c2898571032e20d43c188310eca12d403e809f1a2603fc17b8c4c832f234c0278513096a153c2b888330f2220c43b283090012108c1be807d032e05346898c2291a702544698a7e8ee3139c1d1877091a726e441887651187184452f41338266234a45ec0bd069215442898573116f20c4247c8130eca144c2698131037e47ec24784e68693025453f804f0691145e289921e89d30bac13740bd89d202f4222c54f0a2615cc41887650c22310205ec4e9088a237c05e85130a9e15cc4178873094231442a785130ae620bc4398c870b7e2fbc069807f04162ea205ec3f70a26153c04a8573105e20cc4398791094222dc63488bd0602034c0ea8517028a228c66080bd022201e40cb891306fa268245ec54f0ae620bc43985bf09422f8a45bc8c30a2622dc2a78573105e21cc2df84b3107a22f2461c54f0a2615cc41887650b8620f45e044e9812a) (q (ReplayFast.packedGroup 6 0x2443a78ca318720e343088797102a02f45dd81f105ce49641d282ce817b4b94364927a81230254008807b0122144c4dc88310eca3f3c2b4868681232214651407b888a03d4289854f017a00440488c81184a3e841e38c250ece1e5c40a87c70f2204bc1e9867301c604841ed8ba7071e07c40cc834100f6134c36684e71d8210f2090cc250ece1e4c3e686f1189e0ff43cb88150f2204bc0db813d24f61b24972872b0e5a2e9c31a862d235214c4055838f03e23b0c0ca92590e6a051418d8ebf10060772048c8c50a2600440488c3914fa03e61e9838f024d02462898011012203e43c987970f9a1e440908c1905ee295a090c12f0de2098453140f9827a184406c8c1906124b9409886df08461c2c38b8ed681231c9409e83d90a26153c008834300120e5489c824120e60b4421a83ef01b21e4c3cc87970f061ed43c8881508ae295c5c684d30262477403e83d5013a091415e8801032603e48ec81210d7a0c8c04886150909115e09782610d0628e2222c0f5002226e4417883110e61d943b386110b6a30e45c684a100123062138ca63013a2e6a131c255003503d605e8011012a31ec46283d9009e02ec53f8131176a09042cc8c33027a242a05ec0bd002203d45a68b61085e2ccc3c987cd22621bc45a040f5802202f428980951f5e03d46408c39226204bc94a8c6281eb0fc445892250f4230943b2844501b316d431540bd812a3ebc0088c7b16b61454098913118ba4a546194011812a02f400880d904e21d4407a82850daa115c6cc8dcf0a9e1e4c40c826318d111be6108be9044a2e8a22bc0bd012a004406c82b481eb004406c80bd0ea20254656848f093a03d461f4271880e09c42a784070fde4af21d4c38d0796102a06cc0d9002202541a384fb0752153c289851708ae04343058635113612c435c86ff05a20b3c5c788551835115e28984570b861e4c3cb8fe30f22388c5a18b35029a0e7222bcb8f162a4bdc5bf43a9827a0d1c20381310a7a04ca112c2d5059d04ce1cd8ea481eb0f8c91240d9875203d42588095017a004406c849b0a261d3c22b81330f2e1d943c887e317861dbc620841b073a30240a2814d0802034c1828c6b044a07721d4c095017a004424d85130e9e18ec23792e481eb025405e80110936144c2a7874f0ae220c43b280f50265089641f86070a72250a099c5c3178503d604a80bd0022126c289854f0ea21d3c97288a50d92089206cc095017a00443a7813301b22da41d48bc281b303d406c8bc8826702f400881330ada1d3c31d92e50cf611be3648845044904ce04a8faf017a00443a7813308de144c2ab8571103a2342237cfaf10962f22099c0951f5e02f400887510e9e101c97288a50d920034289813288370f341f08e1e8753170c3728e22873b0e349744105870e4bca008c105012a0044259839c834f17e420280bf050a429c45081a71a4d0e7684a83a9190500460828011012a32342a78513185a0e263ee8fa084e71e4c40c8286820b025408282730022009c0df833d817e0a142f9856507b20fdc0db8d99085617e485982531a4e49349308dba837f1b840134105812a02f400881bf067a1d2c2598515020a153c2f341058a2a0e140538104867b0f6409e824102623a7c4998bc0837f004428a82730dc2013c2a7833d096606fa19ec6e1009e145420d854f1512297439285770c210ac612e8a4e84e7004413982b1012a0cf45aa84e116a10cf60088095190e12cc2a9833d0a2616f219ec553212a3e8461442b1812a0e742a9833d0a26052c15884b30b410ac619e8553012a0ac423784ad071111be28985530ae212b4479433d812a0ac419e84b308de12b61ec8f651ac2424429886d3216e470219ec553178e0cf42e1876510621dc42b842b185620e76256839c89c312cc24744ad893a123e28983a98a9e06fa1cecb6d09662cdc2d487ec8563174c1be82b10a26052c1d484b311ce0e747b443a98562123c92d83a8891f052c28985530ae2239c41883ed0eca4544472446f8a2a154c2b88fa1105e30747f18e4485630ac402743a98a9e12cc1c4c8dd0f421d942598611187d09ce04a80bd002214547d7838908de123c259827316ea2f3c2e187930f2e3f8c40a8335075212b2139c4b30e4a20cc139885e891f14a42b888310eca219446883d922c622e2237cfaf070a1dc44254389812a02f400885151f5e1384259846f07121de45ba925b0b8e134c247814d0dbe206c27e4389812a02f4008851509c212cc2378389106632521c4c095017a12cc237814b0a2a3ebc419925b18ee04c41f4838888df14547d7827108de32ec92d83f104ee04c40a48389871225ea270cfaf09c206fe0df85708b8f2d243a58b4a8b7b052c2d0c57111ce20c41ce88cc89c33ebc138925b0ae220bc7f182771c8a11be5b6874b16dd09de637874b18e1004613b801108de0a1436a836f012a36646418bef184e171c62842af8da60aba237c8c5003d09de00884fb012a09dc237800d0a26153c1e38571105e3f8c5a785f714dd0d360a6834c88df004413b8095027e465c2e990e306fa144c2a7846f09c212d42d08a4a89c3144c2a784e10ae111be289854f09c220142b8413f827e29fc05d859921c616f21d7c91518a109de04a846f002203f413b84fb075d09de5a88c530d02154c13b45c7829a180a237c011012a) (ReplayFast.packedGroup 6 0x964659442b888a009465991db0886115c5b240538112014a118c2310a6247343a286630855123e1e78c0518ce0b8c24287650fc6102c1bf8c3c890b457461e4457977e32ac1ce8c66888b2efc4bb8c0488873d9437b9091072e14e429886650cc60c9c01086d313361ca221ed191189510be1778542878b0f3c1e0c37f0d250e7673785c283cb078c0f2878887130e245f981db18210e264bb89c9192109be13788af15d909be17182d9154d03f62db842b050900960128afb231203f2104cab70dbe2afa07ec0fd15f60094104830307b2211c89c90730d920df4137852b15964a1c56c426f95464a1c552420995e20f141ce820903462a2c1e08a8c841304fc2c2862104122a8444b8a0b156a0ba468d826e84130e241048ddb14110f16186917508461c5c42343c18b0a18841c4c24507aa0e221ced17d0b0a2acc5628a1b0c420f5412282d703550e2616981aa86670bcc6af431b8c4e1f8415242b98c1618dc35c42a587c20b6c6af40fd95f600948c480fc84570f943c98765047a34d207ecafb004a03f45788ae7155608ac1f2806b15990a062e1879307ca0a942a0423f863a333a115ce5115fd03f657d802515e22af45738aab05aa09141f0822b15fe1c9407e8acc84230f4c12281f1032b029c6f185c2824f0f841bf831d0e22106a07ec0a70666150a06bc2d506fe0c7411f40b985fa3fe2012cafb004a035c56983d90a92458c8aa8ae1160602e47408a9c81af035c8a8917d0a9203f40938abb15ee284c565915d0f263f8c6a882811529049e07e80d722a21614310917d07b215248b191550172065409380fd07b2458c2a491550172065406b915122fa037455e864d0fb619b4747419582ea04f402290591d31049e54f809f024d03f606b9151108e45f418384230cda0e2438a80fd0d0a499a07ecf210d2a3d8206bcafd0b0a211c2e686450c2e16748be80d7027a03f455d8af71596193409b8eb081fb04f41ec9163042203f45508aa3032a04dc75040d7908e16142e6916103fa04f405d80d715522b2c5098137121d035e2c2859d108e173432286170c320ae416891610176035c09f813d241a2a8a15cc3f522723372140d1550171035e1e08ddc804b009406b427f85aa01b206bcafd15ce035c13f8aa915762b2c1408af708ba2b641bf923308350a0612283cd05de1d340b3864d112215642aa87e1152a2bcc3dd834b00de415c56c427f9556035c07ec9771579035e5738af101ae1eb455582810c4a0f3418d845d01fa06ac1d38837081503f632f87e281af45143d6874d01fa0bbc5458aa3156611748ed8403154a2ab406b912281fb1d348a280fd15162a8c559845d23b62a940368aac81fb451431283cd01fa09fc22e81ab21023eea07ec2b9063611748ed90f907c6278407e42b9a03a1f8a140c2ef05f22822012c02515f909fe549874d153d00d612783fb0bb900962a48025006a148c843857f0cda132c2af80dd157a0bdc46c8e8e806b0f6c09e8549249e063c39786330e5a17341278cf10a46421c328857f0abe0e74140827f006a0ae41e284651ad63dc4106839a857310f433e842f09be3ac474f82b9043e3a82217cef91eb2087c15c8f0e878b3cdc779867d043e3ce415c8f0a806b04f4347842f08ca110c08e8034873b0124217839d078a1a5421ecead09be3d5a1e2c3c51d4510be75b8f3f09be3d7a1cecf190d2a3cda1c4c66d1eda0bdc55e431b8e9a2bfa184c13715910bde3268afe804b0f6c2a4872d0d9200945668ae713ce2b6a09fc09f027d06561038aa4827f029c5044127958a286c17284b681fb2b1c4298ace81b3061c03d8011012a03f406c81950a26049c09f8751079e0414630413f8a26313c0a6813f1849049e7b2854d1b32065428982f70ea22d7c0938c3685ef0e24612419598f61d4465041278a2648947d083e30fb9036607e807b002202540938195050a1b541b7851701b21e4c40c90a7028a0a1c63d8c5d17f630cc5da82d5028504fe30887970f2204841ce8c4e824f004404a819502ea325c17b813d110d03f603d8309027e03f40088127067a144c2a780d90eca20c42d58570861301ec07e85d3002202541ca81750612013c53f8b5b18ba02ec2cc81491c7504fe03d813f055f0abc086413f80f603f40088095027e174c1be851316b2052c4458c3081fb01ec0088095037e03f4191831b0613153c28982f7061204c40908b3307d220d44bd4323907a12b2184cc1903270e3c44541878646064c00880950612061c006430980f60c240088323012a04f421789b910621d9406c84358a2e0cf2217ca7f009e04c42cc80bb1c710c8e0c9807b0022025418481bf0646061e289854f112a306461283cf030e13ca191cc5d18661ce463d4309832602540ba801106120c6e62e8b5b122a30ca184ceeb05ef05340a58b4083bb162c5244195868e01ea0c9c07b1b32004404a9131032a26e441788311fc61d943088192832b31ec0c08b5a83273094711842e82430f4c1c18f6880f7004464e801100f604840ca81928333004463c41958e9e209a0c9c127024200444dc883110761d943f48767077230c2093c0110121048604a801100f644c464b81210e9626e4417883110e61d94250861118310486630814d07d61b7c1138c3681eb12e451340bd91ea22c2048c095192d01ee03d8011012a)))) (q (q (ReplayFast.packedGroup 6 0xcd6173869a86470b5434d422797262e0c1f0834a818f04f406341e78c4246aa063c12f1d45009e6588027177d00be609820718e9009e063802703de0c8a013c0c7036e0c8c1ec83f7004e117c2a59163201a470420f91610e5a090431087f10cda1c2c000802f223e135c13c911a805f00bc6218c1f0dbe312a017c02f160e304c63a834d1971009e063832315f64584013866d044e0efc09e812f066a3ac2013c3f3004d031e5df81e7018e32141ec839922c6090461e8c6707023ffa0f3c1e7177d0efe6098977194d079e19183d903ce0c041df8241027a30f40978d6c877f0c041ec8ad1027a090493c41e7877e0c8c1ec81e7048230f4336802f866a00ba1dfc1e719650cd63268c04844f30d44bb8bd883cf2efc61e82270a96031c1e88c85254e1b240f38a9b025e0bae1c781f106821f2c7ea85b483cf152c95386c9238218840f38afb025e0f4465582eb071e07c41a087c30f923f8c3da8335074e09b2191c0c71909089e57d80c7187a0c8c64283f916ca326422b8c670ac20fa40a491d1044d0c8e063832319090e2612f8788858f0f7c1e682c686230a1405f86ed09b22282063ccb1177e0f3c06383bf06224884217842a86230e2412c8310878b0f1420d43bf879e031c1c483bf04b230f41c6842f08560e940f89258885f30f4097926c877f031c1df8c0507c211121dfcd990713031c1df8311085e33a4224842b0fc23f8c5b28cdb071111260788c98885f0c4406383bf085e396c222c3c5085510f61c68c3c885f0bbc0788b5d186a0f8c1d487e11fc60cd48268c9e87ff102c1e2c59f0fc50c462038c3d077e32641779205062207f490c41138112131408943ad87ca304a093c44b0e39031e06383cf075a049c5b280d3078a121421e43c5a3de2bea093c3ad018e0f3c5b283c507fe0f3c21e87e10f76049c8f68c05018201bc6594127879e10f43f082ef024e10bc65c8c0b11de31b2093c2ef080e1d346258445024d10be21e87e110e610bc224927f06fe364463a444985de101c22281270892319a093cc13024e31d2222c3111ac510f691082ef243a102c3a6843c885f312c6c88bd887ff0bbc5608b0715be1d3447787e111210f161e783c50cde15342178c04878b2c1c2228a9b0aaa2c021d6c407014a03c406383ad07fe4b3c2568cd3018e0bbc1e244ada09a0eb21ffc39315350eb60638407014a152c17784ad075a334c90283c5036e159414280bf214e1bb4077815b09b10f1659c83c5168d0eb625680c7080e02942a582ef07fe345c5948b6b16720f8412286f721220e5c323915d09a61e4c3dd82a7040a0dcc1da8d610e5e1b2422583ad102d12b61e780c705de2b045688a9b07c236641e08ade891f04d400140c7818e0f8c1778cb30e9a3e14242c7e30eca1212222cac102ce2c1a005c12d0015031e1f182ef079e031c61e8d030d2506264cb81c2818f0f8c20380a50312031c0a28f65187a1534201d2d90399031e1be83ff0a961bdc063418987fe0f8c20380a50a960bbc1e7840b0fc23f8c37b8f6515f615341cb81cd028a031e8eb80c681e3100c90280f103120ed4222813904ae0082222c6d1206d03c62d1866501e1031e1ff86f71ac222ac84880c70e5d10be0b38cb288570bbc90e83a924250efe6588bbf080e122c05282ef0c4a0f340d583a7072210ba1c4d04b18cd0ce680c904b17410b2e0ce8849014908664f38c7483bf0684107419d987a0e2416580a509f64884182802507960efc5d08bcd063a1c9410c8b1903aa4b240a28bc50dbe1fac3e787d10eba21e4121819d03bd08665d0837f063a13ec5e683cb24420f1411f8bc50a4204dc4f3915d0d921e4c3cb8fe30f9a1f1c85e886b0672051406082191e5a1b546d886750e36433c394869d113910368a4813722790efe05282cb071213ec910806a833b191c1d040238b6e06748e9853100450e2605282cb004a30f45df80f710b6396c03542cb859630121a8c31d0e4a1f043ea87350fa23a12165cc3d05962efa1a5c2db0d350b2e1f0806a855319bc8f7854d117502960528c9883af0bf412783be814b3214215802519620e2439981d705960294154838b16710aa61e784ad2255029639982cb16ca0a5407180a483af075c1c58c3c83af0bd43a683e5088a0f3c20687e110e62d942478c67180a1f343dd88730c9a1ba4103834b0a9a0aa41d580c106a205140eb448f8cde15343748c04888b038c222444987ca1eca1c4ccb107ca1d341c482f5091e0f3c270840d1a06216c2248b3889c31d343f087e310e613cc27092c91d2a32ac63386df233113863d884e089e71ec442d84e19632189405384e91671123e1c4829501c6123a1c4c31105ea1d343998d6f0711132e0b18521036512de1738e5e814b0f3c3a683e50e4a04ec3f192b3014912b63a683e51a661f8417a8410891f1d340ed892f014a0e2c5c9428385062422222c2f50e9a0f942ac83cf0822059c3f087e3129a3f8c3b290bd039e3edc4658fce814b15641e783e502763ddc40789950fc2029408f8fe30006073a1c4c389170510ae2158c84877f216c1df442b996210ac2228cb28597075420080d302b6057c1654445888a08c62018230888b0094222848e8937141c33a81d30e5d069e1ed81b7034d123e669848e888b0f6c37b9091212e1cbc225852711d910ae65884450856) (ReplayFast.packedGroup 6 0x30fc3a58c40862312e461f42e595aa1d2c56940f781fa309c1df8acd00f6004c304831306220ffc1ca80f683370b9416b8b9481ef03dc7d9821f03350ffe7d980f7046a3ea21dfc0fd184e169c07e8c27242e025403d8acb159e283455183ad896a0dee2a782a123c50c6e28f85de86230b4c16e8a32800b00148798748858b25bc46042b38b7e128462b426f8a1e47a2105d1f5190503f607e8bd48373152c18840fd81fa06e487780c11a2e0f3c14286d50636306a0dcc1b90209072e3a8928c837306e410581cb186227244248b8e841706e41058105879e31042a88104841703f41e78d4b076a0ecc8f58243188230ec1058c1a820b31040b38c3e81fb0eb4082826f0ea203645658ad31b320f8407e8aa305aa20dc2a1426f830e2b32082c3ad080a0f842a5826f0ea216cc15983c901de2b4c1668d99188a11bc289810484df0eb41c980ef07c2101c0d3837b04de2b3c19d82c486f736640d3837a875b0eb403d8acc875b0f3c1f083ad0e9e2b549388719172e1d9416a87e30722102a1d6c88915990e862a8816686f70f840988dd51a2a0e1c16a82e317450cee2a78af88673497c08042cb862a049479242bf897212d457a42a58fbe15c20e5c1cb14b1082e250887f0fd20a920e5c20b17aa013c2a783e10396013c61f854f24e2145c165874f057e30e2165c2e107c2153c162c50f11190afe25a8d4905431d9441882228417082c1508a4b0ea2101c51988910fc21f9c43987df0b7e297c1c9928f00190a861058bd507c21d4420381cb135601442a7800d07262f0a105ca5904162f52144c74f0851082e105874f080e1bec0068c3f188203bc5c7854f23c61d946188831096a088e287857084331f7c947420b9fb62e3a0efc2451191072e3a883cf0ba106e63a78c40833b131c059863d09520dea040c1b7080a02fc14290ef0102429a0c8c4cd2161061620d87a082d3133489b415d863a0f9c8c9411787c61a6a083c4c71ab903de7c0913521ce44bc7d987631b5d03ce0ae922881c30c74103885302ae4152068cfd709d102e61da90c0814b041c8774081857e1eaa024ceab1d3206146fa404199ea41ea01acb1903e22ce2013c02724e200d201bc3db0166190c05c830b0bd6131c128811b022e02040704035804e00d41838223004e00d418380a50dc2227c0be813d187a44e4633812f04ce19b4659803703222ca201bc3d3006e2dc432682df1d8d00de1f5831d07061c940a48559054236240e581d10e6a3b1a01ac0a5004e067412782fd006a30ac06a8231192600dc1058c5507060c7402083a10802191c162907d02d2322a020c19116a500de06080d316a649744354035804e067406a819d014a009c1188035244201041c380371892312c3a68dd4806f0294013819d046200d417e824f02fa01240db83a101a6100401b82c502d203cc0ea404980820c741c3817d07b603444a8813d025e012407b84091d4e0bc400081b90e9a1cdc5b8929509ba443a0dccb730432052426e812081a348846714041a44231cc63a874d03bd00d601382fd049e0f6c10583fb019a03440dc8035204200a400d81f90512010410690010bda0d5a0efcce3183d0676642819d004e077c42480a5183e0e1c5ec8cd318920b8c113c3cf07fd077e052838d033a05f41cd80f6833b009c4248c8503be029465883e50e9a067461e82e307ca0b3a0efc1df044e324c6cc8b52844f02941658d9916e22ce41138b28859702946258c13197a089e1f082e3059d077e64280a5196641346558e230b3e1e820cecce317b103de0be813d02623a92052c02724e2009c052830b07b603dc34c842081ef32141658c98814b009c9388027004a175c052408b87aa091444887e101d20f543f087e31fc61d9443590bd1f6e070402d80a30136002a011c0230bf60b22013cbbf187a009c0458857044e06742a58639098e0d346a580ef0e520ed41d986c901ee090c8958c8519a6077c602872507a20914633831d03e20cea0efc3d118ea304c017831d048a04dc0f8833b1a5a077c6bf4243872e0882113c027044e022c42b83ad1909089e013808b10ae06742a586390e521b2411380ef0432324a077c54b0c721ca43688d4b076648142db80ef1bc20082113c0270116215c1a38c931cb60cd20cec0270116215c642808b004e215c0be819d193103de1018cd881172efc013808b242e0094462830d01ee099c1138b3911f6312a113c027011603dc90b92f1004903de07b8c668117022c5578b93175a03dc5d0831d07be0e341e5915d059e1e4c1688fe30f9a0ce41df8bcd0e4a10ac3c48bc50486089c0698401058a41c470643bf87260a145e286d50d6d0ce655783391631022e07b808b1856307c56883df070e0f342da87650fc60b9c205408b990a009c07b83bf011510ae378814d0a221e32045c02515be152c31c808b0e51106e1e887c5235a1d72204c87502ea3a621e2c62d0c6a023c2dd84d4877f0e341cd813d025e3a9207bc0271242321407b8bbe869b0c142a58639098e4814204872881ef0f34013834d01ee0f145688c4b05ce0e441f283bf08150f16013834d01ee0f14182813d025e0b9c0f88eb9235220fa1e2cb07075b0f9419a434d990a089c0138347069a10f41d683c517b10eb61738027068e0efc1d4841b07590efe34b87e2869b2b0458383ef15a2)) (q (ReplayFast.packedGroup 6 0x154c3a382750ae60df40a288310eca43940e0434585ce0d1220dc1450dea229c90282cd21a20ecc24d4417826e34521fec06f07fa2cd2200d1db16c50ff68ae876507fa2c52072c41b01c90ff63f1802a871320c41bcc7650441008e96983b700450d1617a8b94864b2d3c15dc553057505962a98164857715cc143c83104df1d9436341658eae15ca00dc39702ca0fec079801a845b469c6274221907231e2105ca41096a2eea0ecca4117762e5c0eac22d0ae9065e4748a7c82d712e41e7870282770c4452c40b190b60e5c05840d397ee1604607406f80de0e4c069406f81a610142b2806f0276065c2a7928f105e20c440c876522ba05ac105413b8276034c0378407001a153c287928f10621d948ae83cf23d2007468b836f17122e541ef85d08277034c202856500de29fc947882f106220643b2813b0d1605ae0ec814502d504ee0378a7f251e20c43b2813b22ba007209dc06f14fe4a3c41d87e910621d94069915d146604ec68b8a5282770f7c90e836f14b9034e037813b03aa1544110915d0f261d944398831251e15d413781970b0229bc11784b117de1dac63c83ef01a509be2588401032e160482883c714de1dac31c860f05761ae2110c1d504421604613422194b230ec2a8850f077d082e0068a5504de2e2a0eac1d50b0232220eac1090eca20c4947819783de003209dc06f0276065c09b838b1329065e52c815f85122e3a09dc10918821d943f1802b1785044e1f28725079e20bc418883b10e61d943f48cc7038604ec7c28345071104268ae8a5f23c62e5a069c60f127618e46b4406f80de07bc12c801d22ba1d943f18d17259e20c494780d3190502c61fe822080df02c400e915d07a61e4c3b288730fc620c4037810903de065a084d28f003a057c084406f816207bc00e915d0eca20c43f1879310e60f4c089806f02bf47ac1ee816323da47d400e8601081e16c41be855123320de436a850d09ae06cc0418468822700748ae876510624a3c3f183d300de042622a838b081d034e3008be511222e7a058c1ef03aa056c0af92c9090a216c06981090162065c1058113187645743b287e30c023192089d28f022620c41f283df082d082e2c98113194630cc62e813710c5044e1e7850f251e410c41882d10eca43a408840b18162044a0cbc19719120c94105828718f22ea432c872518a220b45f74325a592320a143c01d259230a20cbc287184e04dc39284d30a1e153c1928c791752065c8a443258ade20c463c8ba90eca4522143c4d30a1e153c2768c81176230bc8a481370f261e5c3b288151062136c2b7848d1002149c6f2424383e2124a110c16103660884041832508d505ae2d7828682bb153c641406f80de131c31c815d0cde05ac12144dba396323a0aec06f003a2fbc0ae84db1752314464188f91b59057662c8bb1048a04dc1e98107070207c46ca815c89b747ac1d98d4a80df140426d91ef01822fbc64483ef10461cf443d87bd175201bc64344db8a0200745f784f923da47ac06083dd1912208c39e887710f61ef426d44f999122fbc159887710f61d943de87bf0132044c06084db975223e40378c568567140415986e91959090e69780b1064a0ff4121443b8942320a0fbc50f16d9008e33080232429078e43984a30e4a016c074814f0db2091c06487770bca15142c3852f087607dc26d85c48137039c1f1809b03c603a2279ca370a1e0fcc53f44e9a17a000c43544e1813e027458944dd82ae203a131c55311e104260ea815f02b636fc29d885b01a6100404180150212098a15dc2bb0d6109c604f82708913214c56d4255960a1d3c57440cd81b21d4457340ad8f421d948c0409784aa033424480ad012d13662a785a8895b417489383568953419c3f24213842615c2247c07b10b1121e8a78830890b1544482446f88fa11fc86782031c21098e131901a88bf13e450a42bf904a0afc509400580ea001222bcae10e962b8a0d5c3d50355112e3fa8a148893036457c4445a3ce170a21ec2b715fd10d62438020885f2da43268b668857272451d4217a022085a214c24505a64692210c891162906c61e78d15082204ac3f080891fc633840d840f58aea15ec07a4055897201521d0c3cf0741106e20d82e305aa2c6a20dcb5505b22c421cfc9d51451002e02d800a83bb14c481e40878112021a0a3c14703b90b7e17a8faa8553183c0b441df825634520dcca470e9e294204dc5531fc642e47e681cf1eee26540a7848e80170f548dc809b038200cc00540fda42e036200ecbd501fa106c00e408d8aca06dc0dc401d803a023207bcad3002230da00ec01d08be077a046c0d91599007662081df011a03dc00e8421011a30fc5c7874b0c9a16fc16c824510f60aa43de839f1835023662081df01ee1084336808d060e30fc32682df1e4102361ff8c41011a030488f83ef159a30fc61d864d113102362a88c3f171e1934122808c884303dc46281de81ef03dc07e841b83de309a204c4b91a420b020cdc4b50bc103de0cd80fd01ee102421a8ac8881349c406c43c3836e21c412983c283bf03f4613419b94b22b3407b856501b210240f4819b01fa03dc2b28f65080a0b345c58315185a077c04e90ef214e1a4445190828813007c07b43bfa3d22e3a07bc3bf01ee49c403d8acb141a2b5456984b50b5903de1df80f707ff) (q (ReplayFast.packedGroup 6 0x35f208ec553090e15ca089c553088903a61cc80530a4e02240d081b3024605ea02dc0890c1e05a4266852700b50316044860f0322080c0b484cd0a4e30a4287805a814712cc24f40978e4a29d202dc0c504923e1a015c0f10cd603c418a80dd0d8a3a5a001c02b00de22cc02d8003078e028a03fc3790f41000e02d802b00de22cc03f80030182025c11087931fc621ac0e78c8907da13ec5f7405b80de000c02d9067023a0504841802b184e29bc5d4809d2419016e02d802b00de22cc03f800301820d34077808b039e09bc3d0408b87e20fb45fb407f805601bc459808b0056321c074805b0056309c8ae876501e2149c418928f00fd0416143857481d3016c01580030182309c5d48c8910d604dc056405b8056016a06bc0f1197d031630785271c3a0e5c237402b81ae00ac2a9800301820f8c0e78fe30fc237cc07380c5071628ca06bc02b0aa6000c06083e3039e3f8c3f08780805701bc58a80c500de00ac3f1876523c628a2015c06f018a000c060802b079e288404e91e308660bb449588ff0f320e9c3da823304d5031600183fd018a154c06083e3039e1e8406b8b8f0aa60f8c0e78fe30fc20e2c6f940d78eca170c8ae8c30818b154c06083e3039e3f8c3f08df3079e03141c583e31fc61f8420882db17a903162a980c107c6073c3d080c50eca45745c740c587c6154c06081cf1fc61f843d087650f4e0d347db83e3079e104412f89f51be63f3c61f832d07621c940788cb481372cec59e85bf17a9002e25a81d4800701bc001809b018a002c04d806f0006035c0738a7714b210ac07484fb149503a62a985ab0eb1035e05d8a2909c2395a005c09b00de000c00580c5878e22cc051c3890ae9026e05180ef0135028e04d806f0006002c4598b4f14de2ea464491e523c612c43c98873236e191c30786390d61002e037800300162c540738a3a8017000c05180e7150a2964073800b14ca0e5c07383e3079e457409b879304560ab468a40a380de028c1448b68814701bc0018a288137000c04d8ba900de22cc062409b8136000c051806f162a0e7c5148fdb23ca2c942a78400813701bc001809b11662ea4062cc8703d629ba04dc00300de026c051c0e71506039c51d80e707c6487437187e281370e7c59a88f10eb101c67f0929b053a46ba02fc5530ae620244178fe3217a20c43b283d5230246e4051811f1fc61c941f881e509d1016e0378b4e80472fe40b38c9c800f01bc58a40038136000c00380970aa6149c0be850f00b608843c98765106215d401184b101c605f4044860f1aca01c40c888ed2022080c02f4071984e0f4c25888730ce601c46448c79175208f48db82450c1e09ec0d5402381c60c1414a8673184e0f4c0118071984e3f8c2a98ba900e2322202dc55301c605f4263834d184e0f4c8ae87930eca20c42ba88731fc6122c33980c507da07340e78ba9097a016c12280ef101632243c38158818b18e430780ef17ee40b4358409b8006001c15d809780de1b3c3b28831251e2d444598575096202243078d650322172c226844f040642b402f400780de000c00380970136154c045c2210eca20c4045409b96222d545a689771641025e00380030a4e01bc192850f169e321c03fc553184e45743c98fe310e6320c5f783ed0b7e073420d8c88800f000c037800704421e643b28807106201fc2a9808b8fba15d203fcb1116aa2d34053807e80373f8c43983592179001e0be80e30006001c0378b4f0036154c2878295185a2ebc1e8915d0f263f8c0788c9500e30fc443581db2179006e26285530a1e025c245829501c609bc43b87a1106215d461389ad1752320c1e8915d0f261e740788c8910d642f48db84a3028a191c32586490cfe19e436a8db104ae078c2268c5107f60e5c455801b1aba008432884410da618fc2ec4007800601bc5a785530ae620c43b2882f1fc60a54071915d171625848c091b9025a04d427480f10d81000e1fe8003000e070c5c74007820a001a005c0d7079e180404d87e0800f03140be82ef0a1e03a40058007139225a404540078aa615d43398bd5060a001c053828100e2306a003c4b1079e038c0be800701121e4c0c440e981d22f544e48c3081d30f8c1828023096e30e2062c48b079e19cc1f1855301c60bbc287811311220b5412287e111ee345425e8fe30f7604b409a880d10163f340e7878710a2016c06290350a8a03a40f085970b2a193c1534113869a2f52003c3cf1fc6026c003400b8e4a0f3c1f18553105e20c40898fe303ca1d947e6800b039d0bbe1f1855305ce2232124c30519ed091e1bf84dc83b721cc02d87250e7a1cec2f181db0f12056407483210dcd076e12382490ef5001e1f185531f9a001c0e741598e4a03a43c4831f02b1000e1fe800303b60bbc5e083e3026e0bd468a42ef87fa000c08281db879e076c5c68b9509660d1494d41db987e076c618400387fa149c00181c3879e45743b287e30716483a082c3e3026e0b9c68a400780b612f440587750f0e001a001cb8f08d6154c2498575096204140718c3f0a1e0f3c4fa80030fc21f8c14a8fe30eca3f340e18145013230ec37a88a70a9614fc28385f5216612aa082c0e3187e0414001c3cf07c6154c4fa82ef0fc21f8c68a8fe30eca04b409a8fcd039e070c4b8800289270f8c41d87e9068a3e12235c3cf07c6) (ReplayFast.packedGroup 6 0x13343078089014a42c421b82210f2e205428784d3088e03120ebc137255e4522052c0d50149047e0eb81db038e13b427d851701de0d1c06c816302ea2af456d815710a6350c3d08765023e2b2c2e18aa2823f214c0ab83cb00da0dfc18e811e83b7075c0ed84fb0a2e03bc1a380d90046077c548908115162a5454683df1a89077e1a382850daa429c0a28adb0fd648e43e741db83ae03bc0b14121829a04820ebc0ef0a2e133402dc60f011242c4889850f00b506c663c8b4f1752309c14290a722921b540a28272833320bc4188fe30eca214c11640df8616133430780890a4e0aa406f847f057248dc8794167953a00445af416383322b9a08ec015159a046e287875706e104460778098820b00545734103802a2af2067c639209102ce07b8e8115c102c60c3811515f9026600a8169159a01c600a813d026e3ada031c3cb02cd013600a8a96809745245534023803a2a3a00ac0030bae00160018023049e0bf414f80050aa6005402587dd0aea20c43b28003004608c43608527000a154c00a804b0fba15d441788730006008c17e8d3318a20a0c21d404b80060354011c06f002a00140118c890aa6000c28b87dd0209008e00a800500061ccc01184cd0149008e1f88200802b0014001801524e2000c02582fd1a22013425880630a4e008a026c5530aea20bc418883b1fc61d943f48fcd1f9e37cc0a2812b06fa0262025c0030a2e012c16888f7009a12cc08b8c30809b045c61f404b8a4e02241f1811d06fa0e2c02640158006005404480050a4e0bf41f1811d06fa0354011c3e303620bd40254015800a01bc1f183cf000601c42588023014a005416884110fc61d948ae8c3e802b149c04484b107c6018c00a40a587b60c2c31d81fb25ca254435c8509220218143ad4099811234e2038c5530aea20c43b28fb7013220ec3f48df311ee0b447f080c1079e02941c58bd500e208e465a40a5800618ec4a88110810f093c17e829e804712cc011406387c60f3c2a9837d1e52477c7bb404d84162f52025c08900060bf410b8c3e802b06c416d821717a900160378005169e0054293808900060bf418583db034e19b402691eb23da1ff40b184cb07760ef408185ff05e205ec26b8641009611a2026c0050006069c6448003002a0c2c00285270162069c17e8bef0a021f74159887d0fbe046a002c003002a0bf4185808700060bf403180890a4e02cc87790a7259e029406580cf00b200148f89137222601349588715066d02ce058800300c60bf416891c5082d0056001801503ae2d3c0018015049e0a7c0598015079e000c0eb823116b22d9c5b4849d05bd02ce00a80d50005005610d801503b62d3c043cb2516ce2cd41f082e3082d014e29386f711da425c304818e802b000c00a80b3010d005610d8003002a014c1e98b4f04c62c942178b6902ce46bc24e8b5e80a707945ea40158cda000c0448527002a47ac8f684cb07760ecc06783670bfe0bc40bd84d703f1005600a85010fba149c0588053023715bc08cc50f1905014e08c882e802b149c05880890006018c1e991c500a600542a88485181232d40b182e303bd014e418883b0eca1fa47e7840f02560df4029411990e62fbc1598c88815f19645fb83e718b1005600185750ae612c428681190236032c04c80af002a40147bb421b913e000a10bc3e307160472105c3ed108606c2069c0d3165908063ee86eb10462fba0f2c06316762cc41d08b3c83c70f7442e91eb08a9058e0b181ac80b3005402c411182220a34041820083c30f2c16d906280530c2c08690ef214e033c065863702b6005401486528047154c01141db834e000a0ecc0e304e107563a5880883a30f4c68441cf87f6473a0cac3d50329069e28b81a68387451c35a40fd82fa03f20d5c2bf004906461f38428820f0674083418988be00920c3c9db0049022e1f1808a82f71bbc26a407b82fa01ea0b4c17d030d0046245801081b305f406c414187c20a6a09ac0e30ed9047e1f381d0823b0f3c6ef41158ea20452089c3db24a502a63a885d080df49c4001406383ae0072003c1eb143d000e0318007023e04d40898063000e047c09a8003242e154c0b2850f00de04740a0817b015205a20bdc22f176505a60018399146a45746f6831d0f261b2485c910e828329fc1178bb480df018c003811f000604d40b2850f242e02ec20383f3055601ba08ec20b03b1044e001921707b228cc5c68589028101be2798164800f001c031c135023e05a4037811f026a044c286850f14fe000c1ec839908da48fc307858901521afc37c808f238214cc29882170482018a089c11307a20472037c11f026a01bc0b4c003242e02ec0b4850f0a1a000c90b80bb013a0f641cc846d247e183c2c48e710d7e39ec15580a90df2023c8e085330a62085c1148e6082d302742938e7880df047c09a806f0006485c7ce858c8227000c90b80bb00de2cd4089800307b205a42878003242e0f641cc846d247e162436a86bf0da62f5415587d701861a3432b8c3882d33a2c2c48bd48227044c52b850f014e170c53f879307320fcc0548e7114be42e4529415987b2004c90290390c62182418d411d826e04720a0c68d17a9044e510811314ad04d600183d90732047c3a1412da276439c0da41238aa6100a08fc00307320f648b191b304823cc4782821b0466))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc05e80b1012a067400e80df9a96381c09e83c90d9217541cd80df0e4a039456b8b99025e1a0a072c31d03ca47dc3c987970f121f1c122862f154d037e62c8aef018b0e0c94340b1909202c43a78029188200a4058874f017a3c7c0628b8717d60c741bf81f103a1031601480bd1e3e02c4062874f01be2c7416d811681bf00a405880bd1e3e471419140c58e9e471400e91eb07660d2c5c38beb1a960dfc7be8c008163212461380bd1e3e02c470386c90a42041c0598b99063a0e0488740b3898e07c449a8ef68163309c05e8f1f01622dec0598bde8163031405e8f1f005202bc0588bb116222e6448f915d07a61c9418e87930246081c1c087cd0f12054c0a781d1221e0d4c125824d03ea07cc36586dd0a8d02c601480bd1e3e02bc12283d103f2320462782d30161031605e8f1f003a03145bd8bed17be03661e880cb83e2047a062d1ed175231e40608c510b861e4c3dd8190817b012c01480bd1a96067470383c90d92031412a813101961d3c22a8c0f188e08945e440cb98520bac5d540c5809602f4014819d00b21d3c0f18c0f188e0c8c5e440bd809600a402c874f1946311c03d825503c601ac06f8bc8805313ec025802901de0184224408395d2004463d407f875e2b9a014c04b0052018461d4029809600a428b80ef068e018464185191806325c5de85b918c9018624a82cd07760ecc0bd83c5120e1f5a02cc04b190500a60258393021a00a40778d99050a43bc853860b10521b540658059028a020c641849900c231740358b9e80c305c40a1404b80c2458403f804b0ea21e52025c04b00fe213c643407f80fe4584030407f80fe018405e807f0ea20184025854f09da0964078823108861f745a78199014b04642b8407f80fe018402580a501e203da052c07f00c2012c2a784ed04b203c41188443024e056a03fc06122c201fc03080a5017b03c406640a580fe018402580f101b22bf203fc06108c2018412c80a50ea203c42218231169e314403f8852814b018412c804b0a9e13b40788443036207da030c06101ca029402583d9018a2f5400e80e924b602f43a58ad5167a036409883ed024102f65698c4d167602f45ca40e987b203a43a58ad518462cf406c83e7026204862a58ccd12bd03a65698c4d167630841f783a2818b02941ec9163014a143c1ec80e9014a039403080c50e9604f4025845702423a0454f4121826e2b141e986e10cda0bdc5598d3f048a0b643e040c5814a0f64062851301d303642a58ccd1b79031602580e515f901860309131014901860308c1b00c200745ea80a501ca2b3406c927100261bcc23c8647171e2cd472287a50f7a08ea030c0e501d201840628ab7163e144c0a58192818b04847408a8c80c30294072813d07b203a42e98267060e090406280610a260364097854b0fe23aaa030c06115490316072837d063a048402d80c503a103a605280e509da06fa072c0a52386029427681ef01d1038658d8b49016707c418e838103a102c61c08350814b02c43a8874b19120294058875101662fbc5738c2725ee2d3a059c0a50162012c27682850de602fc3a88567019a42cc2a58431027a079439487090e0e3b4c3448ed08163029402580e10e9e02c42478c1510b2072c93883e1044a24e2058c0b31b3230fc35d80b11586489459540b1879e153c058927101ca4bdc57e40e58d762a7407282ce8163036405840b3830e02cc93881de816703640598166830f153c00e8285017e1bcc287915d03ae1d9436488310ae242cc394854b01b2061a090c51302410386052804b0a9e2bb46168bf50a2603643088fa107a64bdc93887930f321e5c3ce812109622d545d787b5102a315c1228d99192a1c941f787890a960f4c09784d31b86139c29786c9066210dc240872903ce129a052c0e1009621a40524127986e30841ce8b9481c302943a8804b024e42441cb8f650dee14c407086c9187e075e2878dbc824f02943a8804b0a9e13b409381df24e2075c0fbc1f716be2cec24e8d0083bf075c1e786bb169203941e08b3a83af30fc0d8ce8118d1056e0fb8b5f093a495c42f4127803a0a1485386d5028a049a052c0a50e9632240ad9091072e3d9437b853103be03820adc04b02b6069e5a78c511d02309a0adc4ed038e429c0d3815b011a06c2093c27322b903860938728814b012c643405b8702016a025c04b10ae153c90b892101b20384871851725ca029436484b10a1e15c44178fe3091236f401140e18096438c025830d10ae23144908267242e03640708bd500462b1c56a83e702ae1b7c1a740e183ae03845528ad9156e07e60f882d3048a06520ebc3d315162a5454880c5023f0c741c0840c81c30e0411f805b1589031601181f11515016e1f680e08097012c3a7811f00b6133428780a5018a143c09e854f01b22bdc56a8ab32292134c09b87650f3a075c4188571091a34a429740c58a9618e4062872880b7133408f804b0e9e016c2a586390e52143c062c6c91b7a310202dc11f014a016a025c0c5023e13b42b38431099a0294025854b1a9618e41e487290d9207940e08797102a36f46e18ac883cb04c4184404b89da159c218854f01b22b945778ac90612012c39284d303b71e4c3cb87651002205441881da818b03142a586390e52077e364850f09a6205c61341db8a5a15c2062c11f09da) (ReplayFast.packedGroup 6 0x47da04bc0b3005a00a490b8d4b1c0e49c408383c90d9224a40eb8245001a025c8fa808c812f45743c989e7012e452a060c39701561c82059c02d016601ec060810f020e00a414b80fb001a013c78f8929011a457406c8792821f00a4508874f1435041e01481b881b302ec1e9824501b2452c0cb8cec81f700b40eb8e810d920234066c3971bd903060148a29005a02cc03d80290182282c04a83ed2262416409140c18052292c01480b3018229fc0278f1f019a036639283d322ba1e4c532914b048a28ea066c029005a29f452080d914d5030628785051b7902ce014802d242e1952046c02914d61d3c530402d818200b40148567011a08c407880bb0b56134405280b30ea2392c05fc09f013a2ee2059c02d01820234118802901e202942b384d10b5602ec0668285017e1bb409c860d016603ec6988f1a81f71a54410809f1ce502ce0598e4a819b00b4060808d046200a407891db001a02942b384d10b5602ec72580b3019a110c2708e8103b102ce04f8c7e814b00a43dc408d805203040878393001a02fc32382850daa36642028565036e03ec0528751005a21c4046861d020e02cc603410f81f60294060802d021b1d44014856701ba097408692710b564992086c75104ba00a406e83150a063a0a07dc029005a1e2c052c0c1005a03ec0148101072600346cc8405017e0a142b281b710e2187404680a5020f0f6c93486c31b75023605f88710c360a1437990b3072615940db854b011a1ca40948338820300a42b38c8709720374362813509a249c418a81251d0503ee06080f7805229ba060c02d00520304027927101ed03062b3802907b20fcc01680c101e216ac26882411dee03a41ae406780ce05ca07bc5ab01d3153c072c2a122b90306014802d01730f6418990d880db12e425a8b5e805b01b4157802c80b71ab435381dd238100b6036802907b2485c1a383f309f6145c26c90d905a200b402d84e10f7e1e6405c8783082613ac07d40b98a1e02e202dca1d14460364513402d89b2016c0168599082613ac7b988c707d22f92016c0c101ca478c3c98fe3005903967408b7881834b6468f405b80b629fa05cc4e10f7e1d9441883770ae1016e525805b14c901b603680b8814b13b405240b98052018428b80ef014b0f1c0ae8389014901b605c836f00da00a452580290172145c077836f068e01b43af8a65147616e453b40bd8d92075a05cc06d0052018427d8517068e00345258a65145209fc51d406d8052018400680ef068e145c27d806d050a02fc36a864701661bfc5f18b7f17f20dfc6a640b38a9e02cc5ce8c5b0a1e12d410940b385c20dfc02581430fc605143b28101018211446a48bb280db00a4030800d068e145c27d806d164a2f8c2338b7e80db00a4030800d01de0d1c28b82e100da2d0c5ce870d18b501b62a7837f00da012c5ac87e7096a143c15240af87960e2c179840a815b0e04213405987960e2c971404b8796427a016c85317c500a601483d9005a012c04a854b0e5a49c4902916100b2108c38a871706ce12b2041c1b7223e135c13c897e80b300a4016804b012a0564014916107b200b402580950a961cb4938920503fa1c5438b83671ad6043c02c8cf30ada3be410f8f56809700a4016916f22c20f6489685211b0a0e64183812d00950166786856d1e1d012e0448daa805b00b4014804b00b20f6405780ad010601ec2a581310e5a184436487970f8e49c41c280b187a207c41c78340815f00a4025802d00b20f648b78399225a0c1c1208385015a07c4778838104ed02b6622874b188d020e582874b1605016601680290096485c03d885715f100b6014804b07e6016401683d9037e03c40f4801324e240e42a686f30c4211e43238c3b00ff300c898807f155a2c5c4818b9e80ff0b4c12283d303e209b43d787b70f763f5411d861115b9016601483f300961124016c7f3005301fc014886900fe1d440148c3f005a0b341d9904d00fe1d4401480590a961cb436489e718d10166016807f0ea200a48ed83930d7602542908059028a048c5b3407f984e00a43d4802d209a0e4c16683b3010602542a5872d0d9207948fb87970f8e01fc549862f167d020e016852100b2051416683dd0726048c5a74059859a0eec0bd83b30dea229c24d86750da61cb2016c04b00520ad402c4029805200b43a78c41015a03541a6802d0e9e00a464e8bc300d70b9c03581f1074e0652016c0ad00960d3404180ad00b2148418284cd0c1e00b2041c095010502b601480bd016202540ce80ad0e9e02bc5ea8b87158a381c1c686c9221e0e9419a40af805202b43a78c41015a0f843a780bd016202540148d4b1c0e1b2416d80b3015e0b3c05c40df8e4e1f8a05cc117153d02ce16787d8815b02f40588095033a02b45ea8b7b1572381c097813d0baa4bba056cc27016202f404a819d1752012c05880bd012a06740568e070baa07948fb87930f7604f474f86391d5e1bf40008673068602e439a83ef048a02cc1028265054d02ce05880bd015a02546a58e07033a17541d983b50dfa0dcc38b80b2817316443aa888310c102be1da86fd02de363405c871706cd02b605e80b1012a02b45ea8bdf1572381c18e8383138902b605e80b1012a067407280af15922cc460b8b8b1c8a079405640af816200a405780bd012a067406f40e58052)) (q (ReplayFast.packedGroup 6 0x440018a96805b112c076402380220fcc011921707b2145c0888169031202ec19d816d027e39dc02d90d88053030c52c40238022465c001401180da02f4008875100da008c01680290ace029459d801d01e208c418880be8023004404b80b104622ea2058c0b100da0044016801d0201025e058806d004600440168c2d08122cc2036c09700d902c600880f6812f00b401180b11669008e0168023012e072c011809700221ea204bc0230052025c06580f10b55032e011809701a6032c0e380110219032e25c8011005a30b205fc0bb017e484204bc02d0046025c3a88c3e812f008c008802d01a6032c0e38101184a08c45c580a1012d034e01180a48197008c0e3801101e202940868100814b004405240978052159c011825b1279008e011806d802200b4620874f184d008e0368011005a00a427d80ef00c22f54151809700190046008802d0196008c93880e101a601ec0f782e481c300b400880230052032c19e8b3481a700b459d874b1679032e008802d005201b40119271009e143c0cd802d0f3e45445ea40238022008c05ec02d07fd008e0368011005a0fcc1888b8f06f630ea008c0cb017a485c03d802d0022034c04a8acb0046036456784b501aa143c1098aa281a7032c01681ef166900460659217005a00a400881ef1441032e05e921700f600b40658011012a2b545658acf07e212d4287879f11ce2f540ab830322722b1a065c81f00da00b41ec858917aa2e3c2cd8ce6802300b40148a0d0022295a05ec0b1005a032c05e9197161902f606583d900da00b428b84fb07e60d1c86c8bd517220b4405e40cba42e01b401682a3016213ec5ea8b3505ae030c41540bd99ce030c3d287a30f7a1f445ce815706b502c6016808d86de0072036c02d00522962016c08d0e961d44036802d19110236058874f011a00b403687a8816302340168cb480db02c405e806d025e1454130878f0eca47da036c06d011a00b4014915d0eca20c40658019009e49c406c850f035615c2065c08d005a129205ec3d1016202748f187990f2e1ed43e382e9026e02f2058c3d900da00b4014804501a601ec30892710a961e5c065872d0f8e1b2405840d3811a00b40148a190e96286a036d0d700d902f60f8892704d618841d5923d249901b605e8407011a00b401481ef01c2034c09b915d0f261e5c3b28815106201b439285510e9603a458d8b5f022e013a074d15d0f263f8c673814701d22e12036d15d0eca20c407d806d163a00640278faf044503ee8ae87931fc6339c0a38b8701d303a402740d3811a00b407d806d06f6246406984af16c103ee8f187931fc602340148ce701f61d2c158886a81f700a40468147005a305418b82c081c307bc1cc83d9011a00b40149271002640e4902854b0c621cb436480fb03ae0e1429085bb0e420c4c78f85ef083a141c1ee8145024603843a58b1c81f70f642a5872d0d9240e43108399017a38840eb808d005a03ec3a58159181903ee0ac8c0e819702340168029124902f6014802d011a2a143a58a82811b00b404680bd019603ec083812100f5041e06a810681f7032c01680fb0e9e048403d806b15ed03ee06580bd0242058a065c08d01aa00b405e80cb01f62ea2065c12d0e9e048401680bd0252049c1e8860f18f204642e580cb18a104662a882130e9e0462096c02d017a0484644806b193904a60148562824f00b405e80290ca9048604686391c0e481436880db81b6095c0108605023f130c358410f872e02ac3ff40d98a9e154458240bda1c60232056c09d1cf9023601480ad011902ce05e92e4812f143c3cf408d805a0234087874f228e025c059821523c61e5c3b287c70fc60364562807b071a0ea40978e07074a1f4a06cc0b3021e1d3c016808d228e025c10a91e30eca1f8c0258beb0052036478f8c01075a0032025c37f00950366087874f005a025c05980291c0e1b244f381d701b22faa087c09701662fba083caa70e9e2aca07dc74f178502ce04b802d005202cc3a780fb020e2a9c03d86111c0e1e5c364813d102a370c6da851f0019041e122808d05ae0f44014809701f602cc1f7872523c6027415e87990f6a09ac197813d061e3a8a07dc0b30e9e025c5d48245011a0b5c1e880b307de1d3c39291e3013a0af43cc831d0f6a09ac1988097005231440eb80d8816700b40598bc281b33c7c00640b3811a00b404b81c3013a09141e891e31bae1e6204bc81f012e485c01480bb07b2023412080b311d609a45bf40b38ee62df204bc029012e02b697280bd009d025e0169217011a02b404a807b22ba1e4c3cc87970eca1ed440a8831012e02cc16b821081672acc55687250aa204dc08b409787a6025c55440ada42e02340f7913101b2138416e83d30f7e1e4c3cc87b501661f341088b0f08e602b206cc08d25b2339a059c2431625025e04e8242811b00b404b807b01660364087810700520f4c8ae81370f261e5c3b28815106203ec392874f0aa229b408b800d009e3c7c494808d048a452a08bc50f09a60b0c2b840fb805a02cc04b80d900f6043c083802914fa29d42b580fb001a013c78f8929207e106404640fb805200b453e915d0eca20c43cb8815026e153c28784d303ae15c427386c909224b944948a7d00d229d206cc02d00f600a40f780951426286c53f87250aa2143c269804503b6) (q (ReplayFast.packedGroup 6 0x4c80691310a9640e4396841f1eda1694022c70b0fe2020c2ed4037800e07bc014401987a601140e080230f2629fc43980190b7e485c50c402980160fbc003801d002200dc0148ae705c2105a014c007003a038c0088028806f001c00e800b006e0fbc008813705b63452026c011002a00a201bcae700220054537403380222252005c011000e002c0be88110039002e005805b000e0074016c13d026e004475b400b800e00740088099001600a6001804f0047004408d400b8022001404c801915ee286c06c800a800f00140088007002a008c0148bd5165a2a342a8804c805300cc014855100460044003809900aa145446081d51676485c01b802c80ab1544029c011009b248c3084033800e008c008804c8053014c011c02317aa00440198023000e00440814023800e008c014805501fa00440c08553050e230202ac01101320054566921722ba0f4c1158ae68053004400a805500c600a461f4063802200ca02ac2b7159a379c8ae4023800e008c0028011188200ce28a8164805314540ea4023802200540028afe800f008c59280330046001c01483ef00aa01b490b806280db00a4003802300660fbc02a806d00222d3c4d58b1480db0fbc02a927100c700440b48a95045e2a3a02ac011140e288407e8ce3144900ce008800324e2001c01180110006013c01980550022000c40f8757166609f4598405580224a3a019c04f01662882016c83b0fd200442108b4e8053014c011c0070022008c90b802924e2000c09e8d4b1d6e0f24016813717a900b60088003027a3adc2a989bf03c900a6011801124e2000c3474023802205a400c802d004600cc02a868d0052024202ac01102d22f541178aba806729fc04b8a0c805b0044001804f0a1e00442938f5e804700440b4800515ee2b143468a1a800f008c5b3802d00460044019804f00aa15440288007161501560088033009e000c01684b90046001458e8a9f0a2a0632029c00516d100ce011802d0066014c25c801100aa000c0288bd5151a2c2c42081ff163e44c459040558e621b2402881d717a9014e2a784b9000a039459e4033800a00647d78011005a008c07a882f106221cc3b280050136004401986e9045e2c8a019c0051a262d82016c0051f4a008c5168a1f002228bc374887d0fbe00b402780031182281a016c023000a3e945168a1f0022014c51740298022339c7f1882f251d008e0198c07004600a402a8033002212e41f88bd50aa60ca40168011009e000c5ea85530d8a112c28a8fb522622f8a011c055005200cc011805b09da12e41f88bd50aa60044149891b005a082455c913924e20c4a02dc01100dd01560198005181100ce014801119ce1e9c43e8fe3105e154c01988c1000a10f2019c01100064a3c0274029949600a402a8a83009e0014326866d14760b64019405580522a0c008855300a71ba410c887c80670c4c7904029800a2a12011c0230052051c5ea80190aa600cc02980e517f5014e5ea8011045d00ce0088553000a300460a8c0f0af620bc7f1885317d644c45ea8553000a022c5fb802d879602a2014c01919ce3f8c41780110d1a00a46cd928f194100a6008868d000a01546544023803229fc0088553000a008c5288893149e29240a3872507e215ec19482930dd620bc41886d70db619247f1801b102642f40aa815109ea403c24180c90eee15142c386230872028c01984e68047006453f83ed0052008c01680530a1e0752029c01914fe004404a8a5c805b0014008850f04ea055c8988a6a8053154c002802914fa295c0318a7a8053004400c8a7f0aa600a43be8a5d0796050400d87e103c100a60028a5f0e3e2a241e581148047001453a8a7314da1df45234005800a00a40468022805300440148111004500a601484fb004500a60028bd50022037474980291669008e0118011005a014a011c005003a008c59a402b802a2b32011c02b004600440c040238022008c00a80051599008e0118011059649c4040402b800a008c6134005802200140b480f1000a00440158ce303020f8437f8d99164900ae0028011112a00ac0118393190500ae00286110f263f8c0088895000a008c5a78c831c8a413462840058056004400280710222007a016c0f101310016052802b004600440018005080a36641ed8231050a1bb4036402b802200ac0888070805701c40158023014a00b41488d11233e003403f805a814b004428b800280e300440388052812f004404ac50f02c901fe2a783cb0022091c0738a0e80a7008c008808124e203c4165402b8046004408280230056004403f8d1100062b9a015c053004600440828023002200340278019000600ac5084053804600440828053004600442b380f10fba035a029c02300220b2c0168053034d02062b3808080ff03743bf8a6e8033004404a80190005008e011807f0602099a011c0230022159c1a480f100ff004403f801d17aa025c00a809903d215845668c3b166a004447e40978046004404b816924e202e204bc0230ace01fc00e8097010300441a4407f87b2008c1f9807f03de06fc19e808080ff004403f81690c2207a43b2854d123901fe1f983d90022029400a809903d249c4009854b2072153437992a70c4211e4364864703ae01fa052c7f30059025e0089271000600b2036c565078500b6008802c80b7) (ReplayFast.packedGroup 6 0xd404782e1014601fc06540a381aa0462047c0b3010e01fe80392910c5d00d6026803500fe020c18e808f014601bc1b783d1013a04bc056805e811f0bb407c4083810e0bb4049407f81660bb403d402d85e600b2030c0bb1c86015604f80a700e10076026800300aa4b94364801d00c20314052406181ee013a02ac0230052009c0269217014e02ec0be812f1261013e01380068007013402780270006156490b90e300aa412c3d0881f00c201fc06c88f901190186014881f0ab2018482587a10eca045a030c55920961e843b2921711f2344c038405581be02e405f80bd1aa21e843b28d128007438c0e3817d0006052407980610161000e0e3817d0006037c02d80d907f20b341038da102ea3b72001c003002a00741f481c90f4a1e8c3de87d100aa2f5416e835a80ab0fe433486d508f21d1432e853123824a9c368808e800703b405880550106000c0e4831d07064152027c027003a013407d80c301aa013c07c811b00be021c6c4812f07a2027490d411b870e462c3f087e31fc61d946c4810881f303e4049404f87d2034c02d807f011a013c3928d89063a0b1c097818481870fa40618087011a0e1c08c8226818705f409e8383025e04ca02ac05b0186015207dc14902fa071c030813d02ea3a6407ac12f0051032e06a80be80fb01f407d40ad87d603ac39288ad037902860a5814d168502562a4802680d7025412d806b010e170c7be82e9079a1e641d383e307ca0f843da8195014a020c5ea817706de03d2035c06b00090256050848b04b6038c1be80bb00520f440658037005a025409b81c50f321e5c3da87c706560cfc3648dec812b038c12d802d01420c6404a80ad0c4a46a473640cb871600a2053c09d014e032a08ccbd505c2021a08bd15d17a904561e7805501060b841f086928223039c06982db01b101b604b806d19fe02e2086d29100fd041e34d80bc820b352405c410399e2009a024c049020605fc0c58ee28207380c0c18df682030f3c0f640ff87be0cca025c37f063a074438088d5009503e601180f921122c6c07f812f02fa04f4755915d0a221e4c5e38fe302022e8c6c485c1179d040622e86fd179e42f40a290cb009219d422d919a81ff0f4c286851b178e052c7408f6917460e348988bae81f3008c2af80f90a1a0d5207cc0ff0a46009c07c807e81ff04bc0be813d1d55004e00983030022004c180800681d704bc90380ea81fb03fc20a81bc81f73a9401f8dfe81ef169c00840eb863a04bc920402f9eae13c47a1400f9bfa038c7838357043a3bbc8af90fd001e03aa001c003005d0096001802481eb000c5e540f3800621d2078c003225503b6001927681d3000c91040e780063722072c00319a503860018aae81bf000c53340d98006293206bc0031705034e0018a708197000c53c40c980061d4a05fc00317cd02f60018c1e8173000c62f40b380063152058c00318e902a60018b46814b000c59c40a380062d4a04dc003145502660018aea812f000c63e409580063242049c003172502460018c34811b000c52d408b80062b42043c0031855020e0018c4a8103000c56f407f800628f203dc003174101c60018bb680df000c5d6406d80062ff2031c00315f5017e0018c9280bb000c653405b80062a1a02ac0031825014e0018bcc80a315240c7404f800629c4533837f14b501360018cb0808b0114013c003004d01162929174806f000c4f88bac805700ac01ac00319c900ce00180348063000c940402d80062eb41748a708057000c5388a3d05aa2932014c0031879008e0018bbe803b000c633401980062d92005c0030015005600180c31809004e0018c048023000c02e400b83e22e82003c003150100166428003800600140038011069a0262002c02d0aa2001400880030132001c043800b07aa0044162400b80522e3a002c0050022000c00a8029000e047414c8ace800b00a459a8029187e001428a802d0016004400180e30052017c5c7400b8022000c04c8087000d001601480110056000e002800b000500160168029002600140af80328027004c001400580522962001c02d0aa2000c01480110a2a143c01b804f15a628340f58aa28007001c002800300f6006400e8011005a15442b988310eca00a41df85b5146500660018033002200b42a8842c8007000c0148acc8007004401685510ae600640088003000e0bec1eb882f10e600dc250802920de306a00cc02d002215442b9882f10e600dc2508003005200c409d801900660f3c0114019802215442b9882f10e6001c019866707ca331c8d7888d06fa0062019c029184d00c660b8a5302d63082016c005188200a6026802c80331b5432382d10031008e003824f07ca1544008904305a2495200ec24f05f6495200cc1cf041a0fec008800301e60f6c12780312042190414780930515004e06a80068017438c003c0050016006407e866d00f6152c1ec800707ee004400991c10e5a00a42d29131201a107c0228f6c80170064003801d001600cc06f83b8803300640118abd006f00440018015009d00ce00c8bee8053001c019801c8047001c011801c803300640058551000e014c00e40198016001c00e80110052006401b822f00a22bc490b8afc8033001c00e800b005200dc00c88c50052001c00e800b006e00640088005023602641fb866d07b2)))) (q (q (ReplayFast.packedGroup 6 0x5e1e880d0802345cc003c027000e0014008401380261c1429180170032007623d847d0982021200cc4ff119e1c8200bc8cf0e45004e467801307ea1aa409e40138c12183c21180510625003e2fe80770ab64052004c1ad0011002e3398011009d001633980052112000a004c049004900168449131004e001431c863b0c6a18b40558621068e002c33980bb000e00740008e531cae1cd4064805300ba017c44080690b1d00161a3800b001e00148c4800901aa25448b6853510da02ac009800706fa0e5c09e80351d6e3ac40008735022a017a009c00b001e00144a8801722da14d443680210c0a49c4055872123120024293813d006a00a2007c01300160c140138095099e441439786b10e2a0062002c00b000a003c08f4005805a1cbc2a4801f00561b4c00280230a4e0302016c01f002e00ac3698021001600143588013076a0ecc1ec802d0992008e05d8007003a008a016c10f061d00ae05d9105000e00740668023827a00c200fc00b004615242d180050d62004c168802b2262007c01640238016168c00286b100260b4439783c9004600b4015c527005500b6003801d096202ec016807908ca00dc09580fc805b001c00e80bb005a114c01980379c9a391c26f8e2a806704f40d085cb202900b6003801d017611ec1018e4f1c7e08dc6f840238016001426486b0800b005c009800b0c161abc302802122620c3c00285cf0a92441430f87130af9005e36883270a661ca2002d135000e02ec00240138016183c359400f8c0a182c0058e071a961b441db8434801719cc007802700060d1c00586050d4a44e400b801301aa044c30e8670802f002c339800f0006381c6a58715002e00663898707076a0ecc1ba4013800e00b489a80bb003a00640098e59072e00dc1c58e628017002c29380228017008c339800f000604f401a800b00124b949388717005300947528391071e021a005c00f0052002c35c80270056485c019402b806a04f40138007017600747154029805219cc00780030d4244e431a862d015618ec31c8027072e1c743688017000e02ec00e88db005639ac72e82291cc500a6339800f00061a8489c863b0c72009c00c40238ce6003c00180270016008c23e8475000e00a421f895100ca02ec00e8397007e00c601a8e2a8053003c013800b00461da423a8e1708fa1ae40218029242e49c4018403581ea04dc0454023801e009c011921724e2033c019ce070063005c1874023801e009c00386730006008c36989510e361c8c05d801d06d20e5c012813d1c7639340c18e2a804717d4339800f0006009c00580230d7200a43688017004200c43908395061e0f6c8b685370066126c1b1835f1a4d00ce020879a80631bf402084e48053002c35c8673001e000c01392e50e364934055865b061d008e339800f000618b40e980ab10dd003e843800b8ce6002c26480028017132435380cf004e001c353913900461b443698017001604f400c916d0a6200a438b80e702260ef430e8251016a22a46658465001d00a635391390016009c00c83db027a009400384bb00461b4436986a300521c24089861d0ec100a6390908b01560dac1b68d268017009c01186d30d4e001c89c80170d460e5c2e585270182187408980bb0052058425f800a80530034003802b003a02ec7358e631c7a39a411484f11cba437c73340238d3e1a9c339924d25ca381c88280270006033400cc0bb000e0074012813d1c5601840978082802f1b4c1b0401589e23d12005c015003a38a2002c005003a38fa002c02903e2008a001c04d0006013c0028025242e026400582ed24e20382005c025242e0264040801701150016027804d0032002c8bb804f01c6013400c800b003e001406a8110803f0f4c1e78086800b006400280b9012e024400bc3df0d3500160278005017a021c6a4878501fd0016026804f0032002c00b82ff000a02cc08280bf0eca1f8c02c400583761d943f180ff0009005e026804f003203c4071800b0c76005c14685c9003e445c88e80311f4e3e8c24b806c806318ec1ed828f04a60a3488b895125ca109438a86d10e2e1acc01085f508f5005e078863b07b6005c01880b70516083c128803d109a4b9438a88b480630f6c02385e8803f18ec1468e63222e39944a892e522d61c5c71784df1cd1002e011800b01c60ba4030400b85a2038c005830f09f6004c00f80f1006201ac04b80e90d3500c6037807101d2354a009c09100d6024a005c01d01c602ec1ec83030026090471f803100163902018c073237600e4019400b840e002c05e4019809a013c31c921701c603c40189271240a03bc703802d003e07f407486d108161f8c3b281090e4a036c0788019061e041c10385f120ba1c547c74031a42e021c059831d01e207449388036803f00c41e98086803302fc5ea804b01ad005600a8018803b038c02a4003809a000c00e8027006a026c013817d003e016c39280d301be0f7c1c3808d063a012c086910e806b00d400e8003009a015c03e807f009a01f404780a900f6027408080e906de0392047c07d071a0b1c07c407d816601bc04383d1013a00dc075405782fa009c02b80b3010e0e0c097839b00f9015e02b807f817a0e1c1ef822680af01fc17f80e507521f8c3b287c525ca49c43648105025e015a03fc17d018d00d600e8003009a) (ReplayFast.packedGroup 5 0x2d9a001c001000a00cc5b38033000200d4001874d16d1000e0008033169d0006081803500022a1401a8001000a322465a83e305f21a6c62040018206001c537800515061d3400087e105ea0152000c10300020fc42a68002800f040c1f880010a9a005400680070a161f84001cfe3039a0514001400782060054003800f00521632006c005190e0054081803b001a0fc400289ab178230fc020915d0d921e4c00d8dbc802b001400a8c3f22ba00540028c87187e0fc43b287e3015d005608183f1007600342a6874d184e003c5d48017009e1b248f18dbd002a1e4c33b8fe310e64a0c39f40178c4200563a6800f1752027400b8c26801f040c613803b000200b40068531031e254497386331d02314430480c080030004010802d027a005401980190002003c016803b08ee01d480a86090046116c8848d6a80330004010802d007604f400c807509fe4054304871a803300b400ac04908b600f2000c021005a000401e8019027a012423280148033040c01d800d000200b427b870700421c2c845801f003900060168023020600ec019847720a600142548175004200b40068035006200ac00c817908f60da41b287150002016c0208057004e0b240928024803300ec0198018805700b4018846320f61c6c1b48722803f040c01f4019820644340334011805a0142005c01300410026025800c800f00b402640038022000c01681b3072e06b4009800d034200f40188007001235ac88a91130e36405c23d4009a16a433c27b4007805a116400f4003808a006401e803108b611c4001802f00260034005802b0012001c88a82351fa5004e016804722de004c00191c300860f64085841f07ea329423887fa80270e640da8013036500260048003035d016e2778f5e80a7014c8988c6a80a7016c0298b6880b73a046204059814243d2012c0dd1d0600947904057808243540274037a26205d200cc037003101561e79028804f040c18c4007804e001a00cc019000d003e00780068027004c003401d803a001a029c1a3000d01461aa8006809f4414003404d8d56001a025c847000d011e8ce8006808716140034041a31e001a01ed087000d00ee2ad8006807315e400340378a3a001a01ac55d000d00ce2af800680631304003402f8a4a001a016c523000d00ae7958edf09e23c9a014c09f013a2eca013c5230e45009639a84e28047160c003402180c600ec012401f8e1e13da001c3990005005675987f88007000c0cf81a9034a022400c800d0b06119422d84f70e16005475987f725ad00567ad80151dcd00662ad8583210a116c6a3400b805e3b92001c3970016000a009ccf10025)) (q (ReplayFast.packedGroup 2 0x2c009813d2115001601e8039007600040098033072a05d4002845b09ee1c2c025400580660004009803b02ea00f401c800b027a0122001c03b000200d40298cae8003040c0008033145200040198b4f000a000c000803305f20f3c0038e270fc61d948ae8b34800f00d4019800116d1001601980050002) (q (ReplayFast.packedGroup 1 0x41ec9163020600ec00280090d92000c000800b006615345b1805918ca0fc40e687a10f8a18bc61d40058002001401d8013006600dc000803d0072) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33185 : (runProg 6 (evenMask 217) (s33185,get4 s33185 0) p33185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h84 h90 h100 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z933 u84 84) u90 90),Z4718,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u93 Z1593 93),Z5558,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R (R Z6785 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u100 Z174 100),Z3887,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1137,(R (R Z4878 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨Z2847,(R (R Z7069 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z380,Z4231,Z380,Z380⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2236,Z6086,Z2236,Z2236⟩,⟨Z3043,(R (R Z7408 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z568,(R Z4454 u90 90),Z568,Z568⟩,⟨(R u20 Z1415 20),Z5425,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6354,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3394,(R Z7511 u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z994 20),(R Z4771 u90 90),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5594 u90 90),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2734,(R Z6828 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z263,Z4016,Z263,Z263⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨Z1966,Z5803,Z1966,Z1966⟩,⟨Z2870,(R (R Z7189 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z420 1),Z4326,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1261 29),Z5224,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u124 Z2278 124),Z6162,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7430 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z600,Z4500,Z600,Z600⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z7631 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1015 20),Z4812,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u100 Z1751 100),(R (R (R Z5631 u39 39) u90 90) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2778 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z300,(R Z4070 u90 90),Z300,Z300⟩,⟨Z1192,Z4974,Z1192,Z1192⟩,⟨(R u100 Z2067 100),Z5958,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2927 113),Z7212,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4378,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1333,Z5249,Z1333,Z1333⟩,⟨(R u109 Z2324 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7454 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4550,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1493 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z6506,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,Z7801,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3853,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z4838,Z1101,Z1101⟩,⟨(R u100 Z1854 100),Z5676,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2822,(R Z6970 u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z352 u103 103),Z4194,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1209,Z4998,Z1209,Z1209⟩,⟨(R u42 Z2152 42),(R Z6026 u128 128),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3020 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z544,(R Z4425 u90 90),Z544,Z544⟩,⟨Z1391,Z5284,Z1391,Z1391⟩,⟨(R u109 Z2420 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R (R Z7475 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4632 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),Z6638,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,Z4736,Z962,Z962⟩,⟨Z1624,(R (R Z5565 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u124 (R u100 Z2662 100) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R u100 Z185 100),Z3982,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1142,Z4900,Z1142,Z1142⟩,⟨(R u109 Z1906 109),(R (R Z5731 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2851,(R (R Z7075 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z391,Z4238,Z391,Z391⟩,⟨Z1242,Z5053,Z1242,Z1242⟩,⟨Z2240,(R (R Z6110 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3081 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z579,(R Z4467 u90 90),Z579,Z579⟩,⟨(R u20 Z1421 20),(R Z5431 u90 90),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,(R Z7556 u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),(R (R Z4776 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5602 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2758 u62 62),(R (R Z6886 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨Z1171,Z4957,Z1171,Z1171⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨Z2878,(R (R Z7194 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4338 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1304 u90 90),Z5230,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2302 45),(R (R Z6175 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7436 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z611,Z4518,Z611,Z611⟩,⟨(R u29 Z1476 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7642 u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z4817,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5643 u90 90),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2789,(R (R Z6937 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R Z323 u39 39),Z4080,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1197,(R Z4980 u90 90),Z1197,Z1197⟩,⟨(R u100 Z2073 100),Z5974,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2946,(R Z7237 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z518,(R (R Z4391 u39 39) u103 103),Z518,Z518⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6246,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R Z3263 u125 125),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4592 u39 39) u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z6530 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3568,(R Z7811 u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z4845,Z1114,Z1114⟩,⟨(R u100 Z1859 100),(R (R Z5683 u39 39) u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2835,Z6975,Z2835,Z2835⟩⟩,⟨⟨Z357,(R Z4202 u90 90),Z357,Z357⟩,⟨(R u20 Z1213 20),Z5006,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6038,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R Z3024 u60 60),(R (R Z7305 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z551,(R Z4433 u90 90),Z551,Z551⟩,⟨Z1396,(R (R Z5291 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2441,(R (R Z6314 u16 16) u80 80),Z2441,Z2441⟩,⟨Z3351,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4646 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5528,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u84 84),Z4740,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1630 u16 16),Z5577,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2681,Z6799,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z3992,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z1936,Z5743,Z1936,Z1936⟩,⟨Z2855,(R (R Z7080 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨(R Z400 u80 80),Z4251,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1249 u84 84),Z5211,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u42 Z2246 42),Z6126,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3088 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4482 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u20 Z1430 20),(R Z5437 u90 90),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u49 Z2496 49),Z6394,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3434,Z7571,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1002 20),Z4799,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5617 u39 39) u90 90) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u126 Z2768 126),Z6906,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z286,Z4036,Z286,Z286⟩,⟨Z1177,Z4962,Z1177,Z1177⟩,⟨Z2030,(R (R Z5828 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2887 u128 128),(R (R Z7198 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4350,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1316,(R Z5236 u90 90),Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z6186,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z615,(R (R Z4523 u39 39) u103 103),Z615,Z615⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5463,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,(R Z7672 u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R u93 Z1076 93),Z4825,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R (R Z5655 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2810 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z332,(R (R Z4091 u39 39) u103 103),Z332,Z332⟩,⟨Z1201,(R Z4986 u90 90),Z1201,Z1201⟩,⟨(R Z2080 u103 103),Z5990,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7272,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z525,Z4404,Z525,Z525⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R u45 Z2385 45),Z6266,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,(R (R Z7465 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R Z750 u13 13),Z4618,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),(R Z5510 u90 90),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R Z6566 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1119,Z4854,Z1119,Z1119⟩,⟨(R u100 Z1863 100),Z5697,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2839 u103 103),(R Z6991 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z365,Z4207,Z365,Z365⟩,⟨Z1217,(R (R Z5021 u39 39) u103 103),Z1217,Z1217⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z559,(R (R (R Z4437 u39 39) u90 90) u103 103),Z559,Z559⟩,⟨Z1407,Z5303,Z1407,Z1407⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6330 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3373,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z894 20),Z4676,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1569 29),Z5536,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),Z4747,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1643,(R Z5589 u90 90),Z1643,Z1643⟩,⟨(R u113 Z2714 113),(R Z6817 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨Z1154,Z4931,Z1154,Z1154⟩,⟨(R Z1945 u46 46),(R (R Z5791 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2860,(R (R Z7173 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R Z404 u80 80),(R Z4319 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1253 u84 84),Z5217,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u100 Z2273 100),Z6142,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3098 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4494,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z5443,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2502 49),Z6406,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3455,Z7580,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1006 20),Z4804,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1731,(R Z5624 u90 90),Z1731,Z1731⟩,⟨(R u126 Z2774 126),(R Z6916 u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z296,Z4062,Z296,Z296⟩,⟨Z1181,Z4968,Z1181,Z1181⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R Z2892 u128 128),Z7203,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4367,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1328,(R Z5242 u90 90),Z1328,Z1328⟩,⟨(R u109 Z2318 109),Z6206,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3233,(R (R Z7449 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4532,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5477,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),(R Z6490 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3534,(R Z7722 u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R (R Z4830 u39 39) u90 90) u103 103),Z1091,Z1091⟩,⟨(R u100 Z1850 100),Z5662,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2815,Z6947,Z2815,Z2815⟩⟩,⟨⟨(R Z348 u103 103),Z4107,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1205,Z4993,Z1205,Z1205⟩,⟨(R Z2133 u106 106),Z6006,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3012,(R Z7277 u128 128),Z3012,Z3012⟩⟩,⟨⟨Z536,Z4420,Z536,Z536⟩,⟨Z1385,(R (R Z5277 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u45 Z2398 45),Z6286,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R (R Z7470 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4627 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5516 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2574,Z6594,Z2574,Z2574⟩,Z3594⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1125,Z4871,Z1125,Z1125⟩,⟨(R u100 Z1867 100),(R (R Z5717 u39 39) u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2843,(R Z7021 u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z374 u16 16),Z4218,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1221,(R (R Z5030 u39 39) u103 103),Z1221,Z1221⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨(R u124 Z3033 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z563,(R Z4447 u90 90),Z563,Z563⟩,⟨Z1411,Z5419,Z1411,Z1411⟩,⟨Z2466,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2466,Z2466⟩,⟨Z3385,(R Z7500 u128 128),Z3385,Z3385⟩⟩,⟨⟨Z928,Z4692,Z928,Z928⟩,⟨(R u93 Z1583 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z934 u90 90),Z4719,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1594 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z178,Z3889,Z178,Z178⟩,⟨Z1138,(R (R Z4879 u39 39) u103 103),Z1138,Z1138⟩,⟨(R u45 Z1880 45),(R (R Z5726 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2848,(R (R Z7070 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z382,Z4232,Z382,Z382⟩,⟨Z1236,Z5043,Z1236,Z1236⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨Z3044,(R (R Z7409 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z569,(R Z4455 u90 90),Z569,Z569⟩,⟨Z1416,Z5426,Z1416,Z1416⟩,⟨(R (R Z2486 u80 80) u128 128),Z6358,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3395,(R Z7521 u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z995 20),Z4772,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5597 u90 90),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2746,Z6832,Z2746,Z2746⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4018 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1167,(R Z4953 u90 90),Z1167,Z1167⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨Z2872,(R (R Z7190 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,Z5226,Z1278,Z1278⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6166 u128 128),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7432 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z601,Z4510,Z601,Z601⟩,⟨(R u29 Z1472 29),Z5450,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,Z7633,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z4813 u90 90),Z1042,Z1042⟩,⟨(R Z1763 u106 106),(R Z5638 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2780 126),(R (R Z6934 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z308,(R Z4071 u90 90),Z308,Z308⟩,⟨Z1193,Z4975,Z1193,Z1193⟩,⟨(R u100 Z2068 100),Z5962,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2928 113),Z7213,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4386,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1360,(R (R Z5250 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z6235 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7455 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4551,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1494 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3563,Z7803,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z4840,Z1107,Z1107⟩,⟨(R u100 Z1856 100),Z5679,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2828,Z6971,Z2828,Z2828⟩⟩,⟨⟨Z353,Z4198,Z353,Z353⟩,⟨Z1210,Z5001,Z1210,Z1210⟩,⟨(R u42 Z2156 42),Z6030,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3021 u60 60),(R (R Z7300 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z545,(R Z4426 u90 90),Z545,Z545⟩,⟨Z1392,(R (R Z5286 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2421 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R (R Z7477 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4634 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),Z6646,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z4737,Z979,Z979⟩,⟨(R Z1627 u16 16),Z5572,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2665 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3984,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1143,Z4922,Z1143,Z1143⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2852,(R (R Z7076 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z392,Z4239,Z392,Z392⟩,⟨Z1243,Z5208,Z1243,Z1243⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R u124 Z3082 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z580,(R Z4468 u90 90),Z580,Z580⟩,⟨(R u20 Z1424 20),(R Z5432 u90 90),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u49 Z2493 49),Z6378,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3430,Z7558,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z4779,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5603 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2760 u62 62),(R (R Z6902 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨Z1172,(R (R Z4958 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1974,(R (R Z5823 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2879,(R (R Z7195 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z459,(R (R Z4340 u39 39) u103 103),Z459,Z459⟩,⟨Z1309,Z5231,Z1309,Z1309⟩,⟨(R u45 Z2303 45),Z6178,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7437 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4520,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7661,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),(R (R Z4818 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1789 u36 36),(R Z5646 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2792,(R (R Z6938 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z328,Z4087,Z328,Z328⟩,⟨Z1198,(R Z4982 u90 90),Z1198,Z1198⟩,⟨(R u100 Z2074 100),Z5978,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u42 Z2956 42),Z7241,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z519,(R (R Z4392 u39 39) u103 103),Z519,Z519⟩,⟨Z1375,Z5257,Z1375,Z1375⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6250,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3272,(R (R Z7461 u16 16) u80 80),Z3272,Z3272⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4599,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1116,Z4848,Z1116,Z1116⟩,⟨(R u100 Z1860 100),(R (R Z5686 u39 39) u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2836 u103 103),Z6976,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z359,(R Z4203 u90 90),Z359,Z359⟩,⟨(R u20 Z1214 20),Z5007,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z6042 u16 16) u80 80),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3025,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3025,Z3025⟩⟩,⟨⟨Z555,(R Z4434 u90 90),Z555,Z555⟩,⟨Z1402,Z5298,Z1402,Z1402⟩,⟨Z2443,(R (R Z6318 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4647 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z4742,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1631 u16 16),Z5580,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2682 49),(R Z6805 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3993,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z4926,Z1147,Z1147⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2857,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z401 u80 80),Z4252,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1250 u84 84),Z5213,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨(R u124 Z3092 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4483 u39 39) u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1445,(R Z5438 u90 90),Z1445,Z1445⟩,⟨(R u49 Z2497 49),(R Z6398 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),(R Z4800 u90 90),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5619 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 Z2769 126),Z6909,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z289,Z4047,Z289,Z289⟩,⟨Z1178,Z4965,Z1178,Z1178⟩,⟨Z2044,(R (R Z5831 u39 39) u103 103),Z2044,Z2044⟩,⟨(R Z2888 u128 128),(R (R Z7199 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u42 Z475 42),Z4354,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1321,(R Z5238 u90 90),Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R (R Z7445 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4524 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),Z6478,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3530,(R Z7677 u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R Z4826 u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1845 100),Z5657,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2811 u39 39),(R (R Z6942 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z334,(R (R Z4092 u39 39) u103 103),Z334,Z334⟩,⟨(R u20 Z1202 20),(R Z4987 u90 90),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5994,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7273,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z529,Z4406,Z529,Z529⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨(R u45 Z2386 45),Z6270,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3285 u60 60) u62 62),(R (R Z7466 u16 16) u80 80),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨Z767,Z4619,Z767,Z767⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5512 u90 90),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z4855,Z1120,Z1120⟩,⟨(R u100 Z1864 100),Z5698,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2840,Z7010,Z2840,Z2840⟩⟩,⟨⟨Z366,Z4208,Z366,Z366⟩,⟨(R u20 Z1218 20),Z5023,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2199,Z6054,Z2199,Z2199⟩,⟨(R u124 Z3030 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,(R (R (R Z4438 u39 39) u90 90) u103 103),Z560,Z560⟩,⟨Z1408,Z5306,Z1408,Z1408⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6334 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z897 20),Z4679,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z991 20),Z4750,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1653 u80 80),(R (R (R Z5590 u39 39) u90 90) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2719 113),Z6818,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4007,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1155,Z4932,Z1155,Z1155⟩,⟨(R Z1946 u46 46),(R (R Z5792 u39 39) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2863,Z7175,Z2863,Z2863⟩⟩,⟨⟨(R Z405 u80 80),(R Z4320 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨(R u124 Z2274 124),Z6146,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7426 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R (R Z1460 u84 84) u90 90),Z5445,(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7587 u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1007 20),(R (R Z4805 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u42 Z1732 42),(R (R (R Z5626 u39 39) u90 90) u103 103),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u126 Z2775 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4063,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1184,Z4970,Z1184,Z1184⟩,⟨(R (R Z2052 u36 36) u39 39),Z5859,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u49 Z2895 49),Z7204,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4370 u90 90),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1329,(R Z5243 u90 90),Z1329,Z1329⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,(R (R Z7450 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4534,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),Z6494,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7747 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R Z4833 u90 90),Z1095,Z1095⟩,⟨(R u100 Z1851 100),(R (R Z5672 u39 39) u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2817,Z6954,Z2817,Z2817⟩⟩,⟨⟨(R Z349 u103 103),Z4108,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1206 20),(R (R Z4994 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u42 Z2139 42),Z6014,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3016,(R (R Z7293 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z539,(R Z4422 u90 90),Z539,Z539⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨(R u109 Z2409 109),(R Z6290 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,(R (R Z7471 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4628 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5517 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2575,(R Z6598 u128 128),Z2575,Z2575⟩,Z3595⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3884,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1132,Z4872,Z1132,Z1132⟩,⟨(R u100 Z1868 100),Z5719,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2844,(R Z7026 u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4222 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1229,(R (R Z5031 u39 39) u103 103),Z1229,Z1229⟩,⟨Z2211,Z6070,Z2211,Z2211⟩,⟨(R u124 Z3034 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z564,(R Z4448 u90 90),Z564,Z564⟩,⟨Z1412,Z5420,Z1412,Z1412⟩,⟨(R Z2482 u128 128),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3390,Z7501,Z3390,Z3390⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4694,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u93 Z1590 93),Z5553,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨(R u93 Z1595 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2659 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u100 Z180 100),Z3975,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1139,(R (R Z4882 u39 39) u103 103),Z1139,Z1139⟩,⟨(R Z1894 u39 39),(R (R Z5727 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2849,(R (R Z7071 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z385,Z4234,Z385,Z385⟩,⟨Z1237,Z5046,Z1237,Z1237⟩,⟨Z2238,(R Z6098 u128 128),Z2238,Z2238⟩,⟨Z3051,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z574,(R Z4456 u90 90),Z574,Z574⟩,⟨(R u20 Z1418 20),Z5427,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6362,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3397,Z7533,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z996 20),Z4773,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5599 u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2750,Z6863,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4019 u39 39) u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1169,Z4954,Z1169,Z1169⟩,⟨Z1971,Z5807,Z1971,Z1971⟩,⟨Z2873,(R (R Z7191 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z440 65),Z4335,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 Z2287 124),Z6170,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z605,Z4511,Z605,Z605⟩,⟨(R u29 Z1473 29),Z5453,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,Z7636,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R Z5639 u90 90),Z1765,Z1765⟩,⟨Z2783,(R (R Z6935 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z314,(R Z4072 u90 90),Z314,Z314⟩,⟨Z1195,Z4978,Z1195,Z1195⟩,⟨(R u100 Z2069 100),Z5966,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u113 Z2934 113),(R Z7214 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4389 u39 39) u103 103),Z512,Z512⟩,⟨Z1364,Z5252,Z1364,Z1364⟩,⟨(R (R u109 Z2328 109) u125 125),Z6238,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7458 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4590 u39 39) u103 103),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2548,Z6518,Z2548,Z2548⟩,⟨Z3564,Z7804,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z4841 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u100 Z1857 100),(R (R Z5681 u39 39) u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2831,Z6972,Z2831,Z2831⟩⟩,⟨⟨Z354,Z4199,Z354,Z354⟩,⟨Z1211,Z5003,Z1211,Z1211⟩,⟨(R (R u42 Z2157 42) u46 46),Z6034,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R Z3022 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z546,(R Z4427 u90 90),Z546,Z546⟩,⟨Z1394,(R (R Z5287 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2424 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4635 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R Z6651 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z4738 u90 90),Z980,Z980⟩,⟨Z1628,Z5573,Z1628,Z1628⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6794,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z194,Z3990,Z194,Z194⟩,⟨Z1144,Z4923,Z1144,Z1144⟩,⟨Z1925,Z5739,Z1925,Z1925⟩,⟨Z2853,(R (R Z7077 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z395,Z4240,Z395,Z395⟩,⟨Z1247,(R Z5209 u90 90),Z1247,Z1247⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨(R u124 Z3086 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨Z1425,(R Z5434 u90 90),Z1425,Z1425⟩,⟨(R u49 Z2494 49),Z6386,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3432,(R Z7565 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),Z4780,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5604 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u126 Z2762 126),Z6903,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z277,Z4034,Z277,Z277⟩,⟨Z1173,Z4960,Z1173,Z1173⟩,⟨Z1975,(R (R Z5824 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2882,(R (R Z7196 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4348,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1310,Z5234,Z1310,Z1310⟩,⟨(R u45 Z2306 45),Z6179,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7438 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4521 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1479 29),Z5459,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2516 113),Z6462,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3510,(R Z7666 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4821,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1799 100),(R Z5649 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2796,(R (R Z6939 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4088,Z329,Z329⟩,⟨Z1199,(R (R (R Z4983 u39 39) u90 90) u103 103),Z1199,Z1199⟩,⟨(R u100 Z2075 100),Z5982,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u42 Z2966 42),Z7242,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z522,Z4401,Z522,Z522⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨Z2382,Z6254,Z2382,Z2382⟩,⟨Z3273,(R (R Z7462 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4606,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,Z4850,Z1117,Z1117⟩,⟨(R u100 Z1861 100),Z5693,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2837 u103 103),Z6977,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z360,(R Z4204 u90 90),Z360,Z360⟩,⟨Z1215,Z5008,Z1215,Z1215⟩,⟨Z2189,(R (R Z6043 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3026 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,(R Z4435 u90 90),Z556,Z556⟩,⟨Z1405,Z5299,Z1405,Z1405⟩,⟨Z2452,(R (R Z6322 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3355,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4648 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R Z6706 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R (R Z4743 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1632 u16 16),Z5583,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2687 49),Z6806,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z4928,Z1148,Z1148⟩,⟨Z1940,Z5749,Z1940,Z1940⟩,⟨Z2858,Z7082,Z2858,Z2858⟩⟩,⟨⟨Z402,Z4314,Z402,Z402⟩,⟨Z1251,(R (R Z5214 u39 39) u103 103),Z1251,Z1251⟩,⟨(R u42 Z2255 42),Z6134,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 Z3093 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4484 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1446 124),(R Z5439 u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2498 49),(R Z6399 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,Z7574,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1004 20),Z4801,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5620 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 Z2771 126),Z6910,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4048,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1179,(R Z4966 u90 90),Z1179,Z1179⟩,⟨Z2045,(R (R Z5834 u39 39) u103 103),Z2045,Z2045⟩,⟨(R Z2890 u128 128),(R (R Z7200 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4356,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1322,(R (R (R Z5239 u39 39) u90 90) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3216,(R (R Z7446 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z617 u80 80),Z4530,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z5475,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2520 113),Z6482,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3531,(R Z7686 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4827 u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1847 100),Z5658,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2812 u39 39),(R (R Z6944 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z343,Z4099,Z343,Z343⟩,⟨Z1203,(R Z4990 u90 90),Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z5998,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7274,Z2999,Z2999⟩⟩,⟨⟨Z530,Z4408,Z530,Z530⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨(R u45 Z2394 45),Z6278,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3286 u60 60) u62 62),(R (R (R Z7467 u16 16) u80 80) u128 128),(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩,⟨⟨(R Z771 u80 80),Z4620,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5513 u39 39) u90 90) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2557 113),Z6578,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,Z4858,Z1121,Z1121⟩,⟨(R u100 Z1865 100),Z5701,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2841,Z7011,Z2841,Z2841⟩⟩,⟨⟨Z369,Z4210,Z369,Z369⟩,⟨(R u20 Z1219 20),Z5025,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2205,Z6058,Z2205,Z2205⟩,⟨(R u124 Z3031 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z561,(R (R (R Z4439 u39 39) u90 90) u103 103),Z561,Z561⟩,⟨Z1409,Z5309,Z1409,Z1409⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z6338 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z898 20),Z4680,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1581 93),Z5538,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),Z4769,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1654 u128 128),(R Z5592 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2720 113),Z6822,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4008,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1158,Z4933,Z1158,Z1158⟩,⟨(R Z1948 u46 46),(R (R Z5795 u39 39) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2867,Z7176,Z2867,Z2867⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨(R u29 Z1255 29),Z5221,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2275,Z6154,Z2275,Z2275⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7427 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z594,Z4498,Z594,Z594⟩,⟨(R u29 Z1468 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1008 20),Z4808,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1735 u36 36),(R (R (R Z5627 u39 39) u90 90) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2776,Z6920,Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),Z4064,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1187,(R (R Z4971 u39 39) u103 103),Z1187,Z1187⟩,⟨(R (R Z2053 u36 36) u39 39),Z5865,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u49 Z2902 49),Z7210,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4374,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1330,(R Z5246 u90 90),Z1330,Z1330⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3235,(R (R Z7451 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4538,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z6498,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,Z7798,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,(R Z4834 u90 90),Z1096,Z1096⟩,⟨(R u100 Z1852 100),Z5674,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2818,Z6959,Z2818,Z2818⟩⟩,⟨⟨(R Z350 u103 103),Z4119,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1207 20),Z4996,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u42 Z2150 42),Z6018,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3017,(R (R Z7294 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z541,(R Z4423 u90 90),Z541,Z541⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R u109 Z2411 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,(R (R Z7472 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z776,(R (R Z4630 u39 39) u103 103),Z776,Z776⟩,⟨Z1553,(R Z5520 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z6606,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3885,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1133,Z4875,Z1133,Z1133⟩,⟨(R u100 Z1869 100),Z5720,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2845,(R (R Z7053 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4223 u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1230,(R (R Z5032 u39 39) u103 103),Z1230,Z1230⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u124 Z3035 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z565,(R Z4450 u90 90),Z565,Z565⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3392,Z7505,Z3392,Z3392⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4696,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u93 Z1591 93),Z5554,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z941 20),Z4734,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,(R (R Z5562 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u100 Z2660 100),(R (R Z6789 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3976,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1140,Z4897,Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R (R Z5728 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2850,(R (R Z7074 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z389,Z4236,Z389,Z389⟩,⟨Z1241,Z5050,Z1241,Z1241⟩,⟨Z2239,Z6106,Z2239,Z2239⟩,⟨(R u124 Z3080 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z575,(R Z4466 u90 90),Z575,Z575⟩,⟨Z1419,Z5430,Z1419,Z1419⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z997 20),Z4775,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5600 u39 39) u90 90) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2757,(R Z6873 u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4020 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1170,Z4955,Z1170,Z1170⟩,⟨Z1972,Z5810,Z1972,Z1972⟩,⟨Z2876,(R (R Z7192 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u126 Z3201 126),(R (R Z7435 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,Z4512,Z606,Z606⟩,⟨(R u29 Z1474 29),Z5455,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),Z6450,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z7638,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z4815,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5642 u90 90),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2787,(R (R Z6936 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z322 u39 39),Z4076,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1196,(R Z4979 u90 90),Z1196,Z1196⟩,⟨Z2072,(R (R Z5970 u16 16) u80 80),Z2072,Z2072⟩,⟨(R Z2942 u125 125),Z7234,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z513,(R (R Z4390 u39 39) u103 103),Z513,Z513⟩,⟨Z1365,Z5253,Z1365,Z1365⟩,⟨(R u109 Z2357 109),Z6242,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7459 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4591 u39 39) u103 103),Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),Z5495,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2549 113),Z6526,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z4844,Z1111,Z1111⟩,⟨(R u100 Z1858 100),(R (R Z5682 u39 39) u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2834 u103 103),Z6973,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z356,Z4200,Z356,Z356⟩,⟨(R u20 Z1212 20),(R (R Z5004 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6035,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R Z3023 u60 60),(R (R Z7304 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z548,(R Z4428 u90 90),Z548,Z548⟩,⟨Z1395,(R (R Z5288 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2435,(R (R Z6310 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3339,(R (R Z7481 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4636 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),Z4739,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1629 u16 16),Z5576,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6795,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3991,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,(R Z4924 u90 90),Z1145,Z1145⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨Z2854,(R (R Z7078 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z398,Z4250,Z398,Z398⟩,⟨(R Z1248 u84 84),Z5210,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u42 Z2243 42),Z6122,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3087 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z585,Z4478,Z585,Z585⟩,⟨(R u20 Z1427 20),(R (R (R Z5435 u39 39) u90 90) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u49 Z2495 49),Z6390,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1001 20),Z4783,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5607 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,Z6905,Z2764,Z2764⟩⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨Z1976,(R (R Z5827 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2885,(R (R Z7197 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u14 Z471 14),Z4349,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1315,(R Z5235 u90 90),Z1315,Z1315⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6182,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7442 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4522 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1481 29),Z5460,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z7667,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4822,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1800 100),Z5654,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2808 u39 39),(R (R Z6940 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z331,(R (R Z4090 u39 39) u103 103),Z331,Z331⟩,⟨Z1200,(R Z4985 u90 90),Z1200,Z1200⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7247 u128 128),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨Z1380,(R (R Z5260 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2383 45),Z6258,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3274,(R (R Z7464 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4608,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5505,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1118,(R (R Z4851 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u100 Z1862 100),Z5694,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2838 u103 103),(R Z6981 u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z363,Z4206,Z363,Z363⟩,⟨Z1216,Z5011,Z1216,Z1216⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨(R u124 Z3028 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z557,(R Z4436 u90 90),Z557,Z557⟩,⟨Z1406,Z5302,Z1406,Z1406⟩,⟨(R Z2456 u46 46),(R (R Z6326 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z883,Z4674,Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z6714,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z4745,Z988,Z988⟩,⟨Z1637,(R Z5587 u90 90),Z1637,Z1637⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z3999 u90 90),Z244,Z244⟩,⟨Z1149,(R (R Z4929 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1943,(R (R Z5790 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2859,(R Z7117 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u80 80),(R Z4318 u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1252 u84 84),Z5216,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6138,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3094 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4492,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1449 124),(R Z5442 u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2501 49),Z6402,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3454,(R Z7577 u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1005 20),Z4802,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,(R Z5621 u90 90),Z1712,Z1712⟩,⟨Z2773,Z6911,Z2773,Z2773⟩⟩,⟨⟨(R Z295 u78 78),Z4056,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1180,Z4967,Z1180,Z1180⟩,⟨Z2046,Z5853,Z2046,Z2046⟩,⟨(R Z2891 u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4366,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1327,(R Z5241 u90 90),Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3217,(R (R Z7447 u16 16) u80 80),Z3217,Z3217⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4531,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z6486,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3533,Z7712,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R Z4829 u90 90),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1848 100),Z5659,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2813 u39 39),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z347,Z4100,Z347,Z347⟩,⟨Z1204,Z4991,Z1204,Z1204⟩,⟨(R u109 Z2122 109),Z6002,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z7276,Z3011,Z3011⟩⟩,⟨⟨Z531,Z4418,Z531,Z531⟩,⟨Z1384,Z5267,Z1384,Z1384⟩,⟨(R u45 Z2395 45),Z6282,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7468 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4626 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5515 u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z6586,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R Z4868 u39 39) u103 103),Z1122,Z1122⟩,⟨(R u100 Z1866 100),Z5704,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2842,(R Z7015 u128 128),Z2842,Z2842⟩⟩,⟨⟨Z372,Z4212,Z372,Z372⟩,⟨(R u20 Z1220 20),Z5028,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨(R u124 Z3032 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z562,(R (R (R Z4440 u39 39) u90 90) u103 103),Z562,Z562⟩,⟨Z1410,(R Z5418 u90 90),Z1410,Z1410⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z6342 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨Z902,Z4691,Z902,Z902⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),Z4770,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5593 u90 90),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2731 u125 125),Z6823,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u14 Z262 14),Z4015,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1160,Z4936,Z1160,Z1160⟩,⟨(R Z1950 u46 46),Z5802,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2869,(R (R Z7188 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),Z4325,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1260 29),Z5223,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6158,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7428 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z599,Z4499,Z599,Z599⟩,⟨(R u29 Z1469 29),Z5448,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),Z6422,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7622 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),Z4809,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1750 100),(R (R (R Z5628 u39 39) u90 90) u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2777 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z299 u78 78),Z4066,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1190,Z4973,Z1190,Z1190⟩,⟨(R (R Z2055 u36 36) u39 39),Z5954,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u113 Z2921 113),Z7211,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4375,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1332,Z5247,Z1332,Z1332⟩,⟨(R u109 Z2322 109),Z6219,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4540,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1491 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3542,Z7799,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,(R Z4837 u90 90),Z1098,Z1098⟩,⟨(R u100 Z1853 100),Z5675,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2820,Z6960,Z2820,Z2820⟩⟩,⟨⟨(R Z351 u103 103),Z4120,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u20 Z1208 20),Z4997,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u42 Z2151 42),Z6022,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3018,(R (R Z7296 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z543,(R Z4424 u90 90),Z543,Z543⟩,⟨Z1389,Z5281,Z1389,Z1389⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4631 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z6630,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1134,(R (R Z4877 u39 39) u103 103),Z1134,Z1134⟩,⟨(R u100 Z1870 100),Z5721,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2846,(R (R Z7068 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4224 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1231,(R (R Z5035 u39 39) u103 103),Z1231,Z1231⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨Z3038,(R (R Z7407 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z567,(R Z4452 u90 90),Z567,Z567⟩,⟨Z1414,(R (R Z5423 u39 39) u103 103),Z1414,Z1414⟩,⟨(R (R Z2484 u80 80) u128 128),Z6351,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3393,Z7506,Z3393,Z3393⟩⟩,⟨⟨(R Z932 u84 84),Z4706,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1592 93),Z5555,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,(R (R Z6782 u16 16) u80 80),Z2626,Z2626⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33185 ok33185)
