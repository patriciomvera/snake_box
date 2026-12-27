import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 7674584207470803320854) (lf 57349)) (node (lf 90673421238059478307651620) (lf 819741999237611550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472298815628) (lf 1144014369366638646) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7986913395) (lf 1071946881670430756) (lf 7986913395) (lf 7986913395))) (node (node (lf 900812293645844612) (lf 1008913530189774888) (lf 130854232637478) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 100066832859176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354476007624) (lf 136353133035596) (lf 136354476007624) (lf 136354476007624)) (node (lf 9150697582724241866934) (lf 138001997414468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687637) (lf 100066497560630) (lf 1062968272603676742) (lf 5704687637)) (node (lf 4362575925) (lf 9298023798844391161900) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 1130517864806744072) (lf 1843421) (lf 1843421)) (node (lf 16711950529) (lf 1108019659154571380) (lf 16711950529) (lf 16711950529))) (node (node (lf 29140078370853) (lf 136350381572180) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 1062934733740933134) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 936825693676273676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8707800033984021921814) (lf 1597587)) (node (lf 25841409253391) (lf 9298077834343338311710) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791076936) (lf 105558754050112) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68727329169461) (lf 16846094374) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 94568939372588) (lf 135252279214128) (lf 11610988677)) (node (lf 135802505339063) (lf 9150485872852442087464) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 1135024762163740756) (lf 1728715) (lf 1728715)) (node (lf 136905775456473) (lf 1130517868967493702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546408279781031942) (lf 12885450816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1135012671898681516) (lf 1144008871808499756) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 101164196872200) (lf 3449251) (lf 3449251))) (node (node (lf 8412526037914533249156) (lf 15033983072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 891797948303196180) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227973) (lf 972867688995258382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 1597475) (lf 1044925280483147812) (lf 11074117765)) (node (lf 35737416605737) (lf 136350046027806) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158341) (lf 918844280784126024) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 138001997414448) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 900815593925050414) (lf 936857586492899398) (lf 11745222791)) (node (lf 136901614280873) (lf 117659019165736) (lf 136901614280873) (lf 136901614280873)) (node (lf 1024093) (lf 139653010145376) (lf 1024093) (lf 1024093)) (node (lf 1040507) (lf 1130531063778312272) (lf 1040507) (lf 1040507))) (node (node (lf 18790662164) (lf 13422362659) (lf 18790662164) (lf 18790662164)) (node (lf 12819292335) (lf 9371756733043346669614) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130517865075179532) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 7674737322161552801800) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 1144052856904466556) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 1008905279020630068) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429613) (lf 101165472858134) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244369) (lf 8781587005880947834894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 1134996726899245086) (lf 972891879727824932) (lf 13355786375)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 112155823816780) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 108864000450630) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3422724115) (lf 819754099167117364) (lf 118761215098948) (lf 3422724115)) (node (lf 1548467) (lf 810742496564248620) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1130484879457419272) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227999) (lf 1062977065811017832) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1288081174635470870) (lf 10939433038) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559225) (lf 918829986730311726) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 85221680922638) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 666609715228344332) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 783713201815928862) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 9371810780636921724982) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 90170355744804) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 118759605043220) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 891795194289373206) (lf 1106053)) (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 9371954895824997842998) (lf 52232238784527) (lf 52232238784527)) (node (lf 16443662547) (lf 10402267174) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 1134999476013858856) (lf 118760543928358) (lf 11476787339)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 117653516222542) (lf 778323) (lf 778323)) (node (lf 66528440393833) (lf 16846094404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98966046916740) (lf 1135007172595253302) (lf 9076843028238220197958) (lf 98966046916740)) (node (lf 4094074925) (lf 7896107278036934131756) (lf 4094074925) (lf 4094074925)) (node (lf 1843409) (lf 1044920334828765192) (lf 1843409) (lf 1843409)) (node (lf 139654889996480) (lf 972855593964519432) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 99517413531813) (lf 139648916504660) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 123156980039726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757367775272) (lf 1098963530759962638) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359035) (lf 972891878117212172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 90164517191716) (lf 1409359877)) (node (lf 91277957943850287122169894) (lf 1116979577060179998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 1144019866924728384) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028083) (lf 138004547862566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918828891447050372) (lf 963864889196724268) (lf 118760543928368) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 7896125290236420390952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1135030259721961556) (lf 1663131) (lf 1663131)) (node (lf 16712114393) (lf 1130531063107223622) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615985488007) (lf 1135012667535679552) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1130493675819008012) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 101164196954120) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1144037461594194016) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 118757658886164) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 936826793187655694) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 936849888569327652) (lf 1006706695)) (node (lf 1369129474381414440) (lf 9372080983420424912926) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308438262509879316) (lf 1008916274136907848) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69827109511223) (lf 16846094384) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171597) (lf 918841538044854318) (lf 1062963873617641552) (lf 1171597)) (node (lf 1116994424628740264) (lf 138549740404776) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 138553499295948) (lf 138555109113976) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089211) (lf 1130534362313244752) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 112155823800355) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 819750795330633774) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1130531059214909452) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 972891877848776712) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128457) (lf 756691604454309918) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211819656) (lf 123157382692916) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127639725) (lf 891797948437413910) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 738671705299648532) (lf 3424597) (lf 3424597)))) (node (node (node (lf 891795199122014343) (lf 1144001175226966046) (lf 9002947946860493013028) (lf 891795199122014343)) (node (lf 11363716799950764785684) (lf 783718699374067752) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191327264458147414166) (lf 1135019264605536332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440055) (lf 14497022107) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12013707411) (lf 963869287243235380) (lf 1098992666072973380) (lf 12013707411)) (node (lf 1564851) (lf 7379517379178834346028) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1130493675550572552) (lf 17114587295) (lf 17114587295)) (node (lf 17114783983) (lf 1099005862830047336) (lf 17114783983) (lf 17114783983))) (node (node (lf 1581215) (lf 1597518) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 95663149400110) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 101165472792590) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 738667307924226060) (lf 3227943) (lf 3227943))) (node (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 918834385179476022) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 138001058660388) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539297) (lf 118757188468756) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1044917583901753366) (lf 1597573)) (node (lf 1062944631225090188) (lf 9150449838557864919070) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 7896107289032050409536) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 10402431014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 810742501865848876) (lf 127557845188646) (lf 1155085)) (node (lf 65424633159703) (lf 9298023796645367906344) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 14362001486) (lf 1810643) (lf 1810643)) (node (lf 206716307144808) (lf 138004547862596) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3691175955) (lf 900827140743299136) (lf 1098997070293794896) (lf 3691175955)) (node (lf 8389107757) (lf 112161729380396) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 1071941932593037320) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7674512142180183867400) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 14362632278) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789314) (lf 9298276001523035996206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608430249) (lf 1130493676355878932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375425) (lf 6051198666989325418510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1044925280483065892) (lf 2483134469)) (node (lf 104465350082702) (lf 1116979577060229150) (lf 104465350082702) (lf 104465350082702)) (node (lf 5839167571) (lf 1144019866924777536) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205941) (lf 138005084799014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 43433863667727) (lf 13087637548) (lf 1071971067906097200) (lf 43433863667727)) (node (lf 106115288719541) (lf 9298077839840896450600) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 17046683732) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 1130534361642156102) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 819742003734659206) (lf 918844288233209928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 139649520484396) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 137998104920076) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 118759604944904) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 16912449571) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532530700077006856) (lf 918833285667848244) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726059) (lf 1130533258775068692) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 118756785651726) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543626759) (lf 900827138461597726) (lf 936838887815807012) (lf 1543626759)) (node (lf 7717969971) (lf 7527046293573482151976) (lf 7717969971) (lf 7717969971)) (node (lf 65427317907527) (lf 9371909869724328706120) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260727) (lf 138004547862576) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1712271) (lf 963865988708352046) (lf 134154915610740) (lf 1712271)) (node (lf 499763) (lf 7527055302971760164908) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 90170356359204) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 127557845606504) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 156134677839884) (lf 1008918479804039244) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702576) (lf 9297978763947629002798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 1130534357749841932) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 9002947931467330224136) (lf 3522845) (lf 3522845))) (node (node (lf 128104447385737) (lf 6420241643651337650206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045320) (lf 136351522422836) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307497500845) (lf 1044920335768289302) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490135) (lf 81367081992212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899020805) (lf 810740302842593320) (lf 1108004266595762212) (lf 4899020805)) (node (lf 103916265447589) (lf 95668786282536) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 13690896460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 129754721378412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 130856380121156) (lf 7748434236364146507923)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 137997836484616) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114833121) (lf 1071986464089030764) (lf 17114833121) (lf 17114833121))) (node (node (lf 1335331) (lf 139651063988302) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1135002771931119662) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 891797947900542990) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 972867688861040652) (lf 3506473) (lf 3506473))) (node (node (lf 8633859947400709554314) (lf 7527082316872943042590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 9298077847537477845046) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 891802894427799588) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342691) (lf 8707800032884510294036) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 936831191234412566) (lf 1597575)) (node (lf 1433647) (lf 7896125284738862252062) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 112163071557696) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867109) (lf 114359611818022) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5167751181) (lf 878307491996762156) (lf 114361557975088) (lf 5167751181)) (node (lf 11437512780695877238806) (lf 900812290088566824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 16912449614) (lf 1827027) (lf 1827027)) (node (lf 136905775554745) (lf 138005084799044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 107215269298240) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 94563637772332) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1107970729612066824) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 828752500516749320) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 1135024762163740739) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 7896026217641687826484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835670185) (lf 101165472841748) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 828752500919402510) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 107213658325027) (lf 90164517273636) (lf 9463472261)) (node (lf 130854635823246) (lf 9371909846634584522782) (lf 130854635823246) (lf 130854635823246)) (node (lf 16309215443) (lf 138551351017536) (lf 16309215443) (lf 16309215443)) (node (lf 1135043461982863540) (lf 16845832240) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9961593105864873598982) (lf 810743601377476654) (lf 135254426697776) (lf 9961593105864873598982)) (node (lf 136902151184567) (lf 1008898681950863400) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 138552827412566) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 1130538759688732742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963870386419851398) (lf 109964249645128) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 810743596075876398) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 137998105083916) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 936823494653018120) (lf 3162383) (lf 3162383))) (node (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 98961684283444) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 85222217793558) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 1044913185855406094) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 89620801552414) (lf 972886382169604132) (lf 4764917767)) (node (lf 12282388627) (lf 9150359772062875484200) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 138551887888456) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113039213253971786519593014) (lf 138005084799024) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1712265) (lf 1116988376039227438) (lf 936857579513495620) (lf 1712265)) (node (lf 1007679) (lf 9150368781461153497132) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 1130480481410842632) (lf 6376054815) (lf 6376054815)) (node (lf 16980484317) (lf 130856380489838) (lf 16980484317) (lf 16980484317))) (node (node (lf 1279072875734794252) (lf 1135019267223158860) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223028272) (lf 105564793733166) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 698139315632504846) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1071975467697684488) (lf 3490079) (lf 3490079))) (node (node (lf 127554691563656) (lf 94568603549726) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1098963531296833558) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3490139) (lf 118757188304916) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004103) (lf 918826693899681832) (lf 127550328537126) (lf 13490004103)) (node (lf 134702591025301) (lf 810740297540993064) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 9298122895628379537484) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 138005085356148) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 172037) (lf 1144013272338382900) (lf 8707800060372300988486) (lf 172037)) (node (lf 2056363) (lf 864785691690139692) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 137997836648456) (lf 15101321425) (lf 15101321425)) (node (lf 17114603713) (lf 1099009161364930670) (lf 17114603713) (lf 17114603713))) (node (node (lf 1351843) (lf 123158389325908) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 11677630510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365787996358) (lf 118757658837006) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3359023) (lf 101164465553420) (lf 3359023) (lf 3359023))) (node (node (lf 59926672416805) (lf 98966650126366) (lf 59926672416805) (lf 59926672416805)) (node (lf 990906280989769868) (lf 1144014369366589494) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654017663150) (lf 1044925283906158628) (lf 139654017663150) (lf 139654017663150)) (node (lf 3309929) (lf 1098997066267262996) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 972867689532129302) (lf 286725)) (node (lf 90673421238059478307651596) (lf 8264961087021922041886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 117659958689846) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679251) (lf 1130534359360454692) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 11275624488) (lf 114354578554918) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 9371765736944066543656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 138552156323916) (lf 778333) (lf 778333)) (node (lf 9372063017957162926262) (lf 114359611818052) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 98966046916740) (lf 1008906383028650038) (lf 1071975471858434118) (lf 98966046916740)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 118757658787848) (lf 15101272273) (lf 15101272273)) (node (lf 139654890193120) (lf 639585918440816648) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 88255274378863047984037892) (lf 136352529055828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 9150548926545760272430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004648) (lf 1130533258372415502) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 118756651597836) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 9002947939163911618582) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 86867056377886) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513262256791060552) (lf 963875879145553984) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 112434676557187077582389300) (lf 127553751547942) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13758472325) (lf 107213927071788) (lf 114354578554928) (lf 13758472325)) (node (lf 135802102669463) (lf 9298059825442386935848) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 1144031961552699476) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 118760544624710) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100615985488019) (lf 13087801408) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 891787497707978760) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 1117015863829921888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 864790090139303988) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129196200) (lf 1130512368053829652) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 8560027918612425900046) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 136350381572163) (lf 1071946878650023972) (lf 11074183301)) (node (lf 11215908654132681343016) (lf 138549069316126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045637) (lf 112163608428616) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440377431) (lf 114359611818032) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11745353871) (lf 900815587818102830) (lf 118760544862278) (lf 11745353871)) (node (lf 136902151184553) (lf 123156577386536) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101305037) (lf 9298276029010826690656) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 1062963871671484496) (lf 1007731) (lf 1007731))) (node (node (lf 18790662152) (lf 13423370312) (lf 18790662152) (lf 18790662152)) (node (lf 12819292319) (lf 7379517380278345973806) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 118757658820620) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 972886380290555912) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 6346436652957855711262) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 12080283700) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 138001058545686) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162451) (lf 1044953870336065550) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134610055) (lf 1134993975838007326) (lf 8560226089090658467876) (lf 10134610055)) (node (lf 64324987297813) (lf 7084333443002902364200) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 963882476215320652) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672215) (lf 138001998348358) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5570207763) (lf 864790095440904244) (lf 1044949469739221060) (lf 5570207763)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 698140414741495816) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529118) (lf 1130533264412213352) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1288081174635470862) (lf 13086916686) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581245) (lf 8265060175009817395246) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 137998239055886) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 972858892767887372) (lf 3326245) (lf 3326245))) (node (node (lf 3154485291) (lf 783713202218582046) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 90168208261156) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473761) (lf 1062950677062189076) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 101165136478230) (lf 1138821)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 138550679928886) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880275) (lf 16844718118) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 1135014319756378152) (lf 1044943972181000230) (lf 13624270987)) (node (lf 30239992635415) (lf 8265006128515753967656) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 688206) (lf 1007711) (lf 1007711)) (node (lf 206716307161204) (lf 127553751547972) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12080816260) (lf 1135007169977540662) (lf 1044953874765250640) (lf 12080816260)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 843877) (lf 1130531058946473992) (lf 843877) (lf 843877)) (node (lf 139654621561024) (lf 828743704423596040) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 95119098552453) (lf 139646433132611) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 136351119769646) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757233557544) (lf 1107970730014720014) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391803) (lf 1044953870201847820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 891802890870767652) (lf 2483101701)) (node (lf 91277957880799342247591950) (lf 1134993975838097438) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206729) (lf 1008911876090396736) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320629) (lf 130852286480422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1044943972181000240) (lf 1171471)) (node (lf 1107986675685277846) (lf 8265060171711282511912) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956932425629850) (lf 1144037459110920276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114361) (lf 1062958374113345606) (lf 16712114361) (lf 16712114361))) (node (node (lf 118208171532423) (lf 1144019869408149568) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 123156845821996) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 85221546704908) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 936823494652854280) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 16643981347) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 138003206012948) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 118756785569806) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 810737553727979550) (lf 1044936279626416164) (lf 1543577607)) (node (lf 1466419) (lf 6420241649148895789096) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 13422461000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440279127) (lf 127553751547952) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 14026924173) (lf 95668451000366) (lf 127557845844072) (lf 14026924173)) (node (lf 1116998273120780456) (lf 139649252048936) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 139654620758136) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 1098992668690514000) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 112161125466188) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 7896026214343152943150) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 1062934733606715404) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 8560226073697495678984) (lf 3440925) (lf 3440925))) (node (node (lf 10920940888539839889416) (lf 92369580261406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044949476249747592) (lf 9150593965840568942644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 1130512368188047382) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539285) (lf 738671705970737172) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 9076734923155465437220) (lf 1122313)) (node (lf 11363716799950764670996) (lf 783718699776720936) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061571222) (lf 1144026463994495052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775308983) (lf 16846094520) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 1107999865461932100) (lf 14161191059)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 85221278269448) (lf 1843297) (lf 1843297)) (node (lf 17114718431) (lf 1130537662458789992) (lf 17114718431) (lf 17114718431))) (node (node (lf 1843359) (lf 136352529055822) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 963865983540903982) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 138001058480142) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 828752500785184780) (lf 3260711) (lf 3260711))) (node (node (lf 15772000427) (lf 9297942726354516951070) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 7896125297933001785398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503584176538450182190) (lf 90170355908644) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3162467) (lf 1044916484390289428) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 936849887629803542) (lf 1138823)) (node (lf 1062952877763674252) (lf 7896107270340352737310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 109964048269376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 16844881958) (lf 2007157) (lf 2007157))) (node (node (lf 3020005387) (lf 878300894926897196) (lf 130856380121126) (lf 3020005387)) (node (lf 11437260579116744491030) (lf 9371810772940340330536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 1144031961552699470) (lf 1810635) (lf 1810635)) (node (lf 16712130805) (lf 130852286480452) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659603) (lf 918841539252813888) (lf 1108004269548552272) (lf 5838659603)) (node (lf 1024061) (lf 9150503889449974857772) (lf 1024061) (lf 1024061)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 675614713446580232) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 9372062977818008420398) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 85222083575828) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 6051207674188580175886) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 1071946878649942052) (lf 4630618117)) (node (lf 130854635823274) (lf 1134993975838146590) (lf 130854635823274) (lf 130854635823274)) (node (lf 5704933395) (lf 117660629778496) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461493) (lf 135250333057062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961448981879698046982) (lf 1116987276527599660) (lf 127557845188656) (lf 9961448981879698046982)) (node (lf 101717107974313) (lf 9371864816135868874792) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 1144052852273938516) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 1098987171132375110) (lf 16712016089) (lf 16712016089))) (node (node (lf 963857191810515078) (lf 109956397858851) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 101165472776204) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1044936277747367944) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 16912769148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 7896125296833490157620) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943787) (lf 1071941933398343700) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 1062927584633159694) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617368583) (lf 918841536971112478) (lf 118758262210596) (lf 2617368583)) (node (lf 12282405043) (lf 774711500119310376) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 123158724870216) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 130852286480432) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1155209) (lf 1008901984982138926) (lf 135254427238518) (lf 1155209)) (node (lf 1007677) (lf 783720898397323308) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 10402881604) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050138345532) (lf 138004280311912) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 156136825323532) (lf 13691543628) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702576) (lf 9371765740242601426990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1098963530625744908) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 9076734907762302648328) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160329) (lf 7527046288075924013086) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 138550545711156) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 1130531059885998102) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359067) (lf 101165002178580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899282953) (lf 819747502097350696) (lf 12348424230) (lf 4899282953)) (node (lf 134702859493557) (lf 9371729708147047514152) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622509769) (lf 1144026463994544204) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 138004548485228) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 1116991674574110772) (lf 135254426697796) (lf 1220629)) (node (lf 1466523) (lf 9297978762848117375020) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 101165472743432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833089) (lf 1130534364192292972) (lf 17114833089) (lf 17114833089))) (node (node (lf 303139) (lf 117658683621460) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1144009971320078382) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 8560027917512914272268) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 810734799580200990) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 12214452278) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663206) (lf 1130512369127571492) (lf 139654017663206) (lf 139654017663206)) (node (lf 3178857) (lf 9002947938064399990804) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 118757322686486) (lf 1204363)) (node (lf 26941189316623) (lf 8265060166213724373022) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 9150503900445091135552) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 138002668584998) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797121270128132100) (lf 918828887084204067) (lf 14497022000) (lf 9887797121270128132100)) (node (lf 11437512784544503480342) (lf 7896107275837910876200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 17046683726) (lf 1827019) (lf 1827019)) (node (lf 16712130793) (lf 135250333057092) (lf 16712130793) (lf 16712130793))) (node (node (lf 30238650327059) (lf 963875884313002048) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 11543363628) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 7674584199774221926408) (lf 3326211) (lf 3326211))) (node (node (lf 6641602578041397330052) (lf 15033172003) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 138001058529300) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 738668408778031118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 95668450910254) (lf 891802890870849572) (lf 10000343173)) (node (lf 1071961176664260750) (lf 123155906297886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 1117027414004498612) (lf 10402431024) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671480971) (lf 819750800632234030) (lf 114361557975108) (lf 10671480971)) (node (lf 136901614297257) (lf 11274977320) (lf 136901614297257) (lf 136901614297257)) (node (lf 761941) (lf 139652339056726) (lf 761941) (lf 761941)) (node (lf 9187586568371679461560) (lf 118761215713360) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1543675913) (lf 109964249694280) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 7896017207143898185774) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 118756383162376) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 1135043456478969976) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 963869282075787316) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 137998775926806) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408207) (lf 972886380693209102) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 107212987596830) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 16308953267) (lf 9297933724652820332584) (lf 16308953267) (lf 16308953267)) (node (lf 135804653084887) (lf 139651399532616) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204444672243) (lf 135250333057072) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114358739894408) (lf 1135002774548742190) (lf 118760543928388) (lf 114358739894408)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 8523604047) (lf 698136016694919176) (lf 8523604047) (lf 8523604047)) (node (lf 16980484285) (lf 138004682965102) (lf 16980484285) (lf 16980484285))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 175926223011888) (lf 7527172397661583638574) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449944167) (lf 698140415144149006) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 1098997065461956616) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962452104) (lf 9297933719155262193694) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 864791189248278582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930401964) (lf 1107970730551590934) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3318163) (lf 1044916484390125588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520453) (lf 918841537642201128) (lf 14497021990) (lf 11342520453)) (node (lf 134702322458773) (lf 7379517376979811090472) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354476007638) (lf 123158993305676) (lf 136354476007638) (lf 136354476007638)) (node (lf 9372063017957968363734) (lf 135252279517302) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 434197) (lf 864791194952532022) (lf 8781587036667273412678) (lf 434197)) (node (lf 2056347) (lf 864785692092792876) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 891797947497889800) (lf 1843423) (lf 1843423)) (node (lf 16980582625) (lf 1130537662861443182) (lf 16980582625) (lf 16980582625))) (node (node (lf 1400995) (lf 1335380) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1116988373153251374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 138003205963790) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 936849886958714892) (lf 3178801) (lf 3178801))) (node (node (lf 33538393350157) (lf 9371756724247253647390) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697804) (lf 1008906378532257846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654017630382) (lf 1130531060825522212) (lf 139654017630382) (lf 139654017630382)) (node (lf 3342697) (lf 738672804811276310) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3162479) (lf 8560027923010472411158) (lf 90119)) (node (lf 95119232770189) (lf 100066161770526) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 9371909859828724056118) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 1098968479434702884) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 13087604776) (lf 14496071718) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7379562412976084877352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 139651667968076) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 138002668585028) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10000416900) (lf 13087719478) (lf 8707908146763358076998) (lf 10000416900)) (node (lf 532541) (lf 7527172396562072010796) (lf 532541) (lf 532541)) (node (lf 15101272273) (lf 118756383612936) (lf 15101272273) (lf 15101272273)) (node (lf 139654890193088) (lf 7305550239107557474312) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 88255274414891845003001860) (lf 138549404860500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 9298122879135705120814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 1071941932995690510) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408183) (lf 972886380558991372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3391869) (lf 90163175014436) (lf 1089541)) (node (lf 34637770711055) (lf 963857187447881758) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 12885540928) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 138004279394342) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13758734477) (lf 94568939421740) (lf 14496071728) (lf 13758734477)) (node (lf 855785096552530070) (lf 9371846801737359360040) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1728667) (lf 15033172052) (lf 1728667) (lf 1728667)) (node (lf 136905775325369) (lf 138003206422598) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118208171532435) (lf 1116998271643877440) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 9150548925446248644652) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 698140415009931276) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 936823494652772360) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1117015865977405536) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 7896071253637961613364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020815994978472) (lf 936833944576983060) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 8781388847497343172622) (lf 3342661) (lf 3342661)))) (node (node (node (lf 738671712145571973) (lf 756694358199435294) (lf 1107975676205858852) (lf 738671712145571973)) (node (lf 1369121227842879528) (lf 139648580960286) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327135043605) (lf 963880277192065096) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440377399) (lf 138002668585008) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 783713206178758790) (lf 900827139535339566) (lf 1044943977549987910) (lf 783713206178758790)) (node (lf 864792845495992488) (lf 9298167911833444024360) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980386013) (lf 9372063005305799114848) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 1130533262801600592) (lf 1007723) (lf 1007723))) (node (node (lf 18790645768) (lf 112161125417036) (lf 18790645768) (lf 18790645768)) (node (lf 17114325175) (lf 7527091332868290822190) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 138003205947404) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 8560181037701221892104) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128485) (lf 6420223629252828135454) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 117659824472116) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 85222218039318) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3375445) (lf 1071975468100337678) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355835527) (lf 1135014319085289502) (lf 8707800041680603316260) (lf 13355835527)) (node (lf 11363464594523139899412) (lf 7379481348182792060968) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116066455) (lf 13690847308) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 114361558589520) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3422740499) (lf 918841538447507508) (lf 1062963868517138500) (lf 3422740499)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130485978969063432) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 1071984265065775208) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 117660831105102) (lf 10671546511) (lf 10671546511)) (node (lf 1581241) (lf 112161863598126) (lf 1581241) (lf 1581241)) (node (lf 7449927719) (lf 85221681004558) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))) (node (node (lf 90068884478223274941366282) (lf 7895990176750040891422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076637231) (lf 137999715532836) (lf 61030076637231) (lf 61030076637231)) (node (lf 3490145) (lf 891794094777991188) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 936831191234248726) (lf 1204357)) (node (lf 846771849111306380) (lf 7527136360068471586846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556295) (lf 139650191573046) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 12349300774) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 783720904101576748) (lf 118761215098918) (lf 13624500363)) (node (lf 65424633258023) (lf 105564391079976) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844770111562) (lf 138546787287118) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693419988264583272) (lf 138004279394372) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1062968273274765392) (lf 1237015)) (node (lf 8389107765) (lf 918828887621337132) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1062934733338279944) (lf 876645) (lf 876645)) (node (lf 138555109933248) (lf 666607516205088776) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 99517145063557) (lf 1008923977362178134) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 138550143057966) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 698140415546802196) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 1062968268711362572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 936838887815561252) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 1144001175227056158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159329734856) (lf 12885590080) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 138004682096678) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 118761215098928) (lf 25840603750411)) (node (lf 1107989974287310998) (lf 112161460944936) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1810525) (lf 16643981396) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1130533262130511942) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118209782210711) (lf 918844280247222307) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 136350985551916) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 137998104838156) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 118756382998536) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553314) (lf 16644333688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1044920335634071572) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 101164599607310) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 1062950678135930916) (lf 2617319431)) (node (lf 3691421747) (lf 6715389554328785485864) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1135017065582329928) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 138004279394352) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1171593) (lf 107214061289518) (lf 129756869099628) (lf 1171593)) (node (lf 1116998273120764072) (lf 9372080988917983051816) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510338135) (lf 139654889193596) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 1130537660848177232) (lf 2056427) (lf 2056427))) (node (node (lf 4093812749) (lf 112163272949836) (lf 4093812749) (lf 4093812749)) (node (lf 9371810785588483047582) (lf 8264961095818015064110) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 1130533258238197772) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 8707800026287440527368) (lf 3473693) (lf 3473693))) (node (node (lf 101716168319113) (lf 9297915704756752678942) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258696) (lf 9298167918430513791028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 936833944711200790) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359063) (lf 7305649324896429572116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751537159) (lf 783718705078321192) (lf 1044953871812460580) (lf 2751537159)) (node (lf 101716973740197) (lf 7895990182247599030312) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 963882476215369804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 127555698122856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 127557845188676) (lf 12013723795)) (node (lf 1564827) (lf 819749695416352812) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 137997836402696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 1108013062084804712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843393) (lf 138549404860494) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 11677581358) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 85221681168398) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 7305649320498383061004) (lf 3309863) (lf 3309863))) (node (node (lf 11745452171) (lf 9371729702649489375262) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 137999715696676) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195235) (lf 1062930883168206868) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 118759605059606) (lf 1204359)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 918839882737614912) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 108862053597222) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167489035) (lf 819749701120606252) (lf 12348588080) (lf 5167489035)) (node (lf 11437512784544503578662) (lf 7527172394363048755240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 15033172046) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 138004682096708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691241495) (lf 105564055650368) (lf 8707908152260916215888) (lf 3691241495)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 1098963530357309448) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 1117010368419266646) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 9372080992216517935150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899561) (lf 137998641709076) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 738668406764765198) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 1107975676205776932) (lf 4630683653)) (node (lf 130853629149326) (lf 1144001175227105310) (lf 130853629149326) (lf 130853629149326)) (node (lf 7718232147) (lf 123158187999296) (lf 7718232147) (lf 7718232147)) (node (lf 1135043461982863588) (lf 138005219033126) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9961593097067773902854) (lf 1135014320024813612) (lf 130856380121136) (lf 9961593097067773902854)) (node (lf 136901614297269) (lf 963862685006020648) (lf 136901614297269) (lf 136901614297269)) (node (lf 794717) (lf 123159664394326) (lf 794717) (lf 794717)) (node (lf 16712016057) (lf 1130537660177088582) (lf 16712016057) (lf 16712016057))) (node (node (lf 963870386419851410) (lf 109962102161480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 7379508373079091216430) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 138001058463756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 1062950676256882696) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 8265060178308352278580) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 1130537656821645332) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 936826793187901454) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 86866653634590) (lf 1044925280483311652) (lf 4764852231)) (node (lf 12148170899) (lf 8264916056523206393896) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 9150593976835685220424) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975162423) (lf 138004682096688) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14026907785) (lf 11678277678) (lf 1099005864776204392) (lf 14026907785)) (node (lf 516147) (lf 783720898799976492) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 129752774959212) (lf 6376054863) (lf 6376054863)) (node (lf 16980549869) (lf 129756868862060) (lf 16980549869) (lf 16980549869))) (node (node (lf 156136825651220) (lf 13691805772) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028284) (lf 864786791604420654) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 1130537656284774412) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 1044953869933412360) (lf 3408159) (lf 3408159))) (node (node (lf 101166412497032) (lf 774706002963824670) (lf 101166412497032) (lf 101166412497032)) (node (lf 99740291179273090748661770) (lf 139650057355316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 1062934734277804054) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391835) (lf 936830091722539028) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 900812295390167080) (lf 114354578391078) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 7379508369780556333096) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 117661435084876) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310323383) (lf 130854233006190) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 172051) (lf 1135006073083625524) (lf 972891882009526342) (lf 172051)) (node (lf 2056371) (lf 9371765739143089799212) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 138001058430984) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114800353) (lf 1099008061853302892) (lf 17114800353) (lf 17114800353))) (node (node (lf 319523) (lf 117660831105108) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 963865983540953134) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 936833944174329870) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 101164465389580) (lf 3375405) (lf 3375405))) (node (node (lf 59926403964941) (lf 7896017198347805163550) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 1116992771199713334) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 118758262923300) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3211625) (lf 9076734914359372414996) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1062931982679834646) (lf 1597579)) (node (lf 61026184060967) (lf 112160789856286) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 9298077853035035983936) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 14496784422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11610988683) (lf 918828892922937388) (lf 127555697705008) (lf 11610988683)) (node (lf 135802102669491) (lf 8265042157312772997160) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 1144052852273938510) (lf 2056415) (lf 2056415)) (node (lf 16712130777) (lf 138005219033156) (lf 16712130777) (lf 16712130777))) (node (node (lf 47830836371475) (lf 1008911880586788928) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 11543412780) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 698136016963354636) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 972867688592605192) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113757855906) (lf 15033720928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 100067638165556) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425576) (lf 85222083821588) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178821) (lf 7305649321597894688782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 105564055560256) (lf 936838887815643172) (lf 11074084997)) (node (lf 35737416622125) (lf 9150593953745941037086) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 9372081002112122585152) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 16844881968) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 14497022020) (lf 11745222795)) (node (lf 106115288703145) (lf 1116985074618368040) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 136354475212896) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 138003206504528) (lf 2056315) (lf 2056315))) (node (node (lf 153933104447496) (lf 963880277192015907) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575583) (lf 8264952088618760306734) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 1044909887320522760) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663433) (lf 1144052854756982908) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 12080234548) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 85222217875478) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178833) (lf 8560181040999756775438) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9002902910864219226148) (lf 9597689991)) (node (lf 16308920467) (lf 9371720700947792756776) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 9298276015816687157320) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 12349300804) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1204243) (lf 1144009971319816227) (lf 1044943972181000260) (lf 1204243)) (node (lf 11585104751533025017898) (lf 9371729710346070769708) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6375989279) (lf 1130481580922486792) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 138005085618292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288063580368977934) (lf 1144026466477916236) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575609) (lf 900815588220796974) (lf 12953575609) (lf 12953575609)) (node (lf 7986815079) (lf 1130485979371716622) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 1108004264716713992) (lf 3195173) (lf 3195173))) (node (node (lf 127555698237576) (lf 9371720695450234617886) (lf 127555698237576) (lf 127555698237576)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 90170355662884) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 101165002424340) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004101) (lf 92369916166184) (lf 127555697704998) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 7527091329569755938856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136354006221000) (lf 9150593979034708475980) (lf 136354006221000) (lf 136354006221000)) (node (lf 9372063017957968363702) (lf 138005219573878) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 696341) (lf 900819991971561526) (lf 9076734941847163109446) (lf 696341)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 1130512367248523272) (lf 15101305049) (lf 15101305049)) (node (lf 16980582593) (lf 1108016360619688046) (lf 16980582593) (lf 16980582593))) (node (node (lf 1466531) (lf 688195) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1135002771931168814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500754985) (lf 1044920335231418382) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 1062950676525318156) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416781) (lf 7379517371482252951582) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 12214501430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1062939682415673380) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3195245) (lf 738672805482364950) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 82466593619990) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 9150404802561591132190) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 123157516910646) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 1107975678689460260) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 1116999921246863400) (lf 936857579513495590) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 864783493069537320) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 9372062994310682837068) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 14496784452) (lf 2039929) (lf 2039929))) (node (node (lf 12080816274) (lf 1116992774085738550) (lf 8781695123058330501190) (lf 12080816274)) (node (lf 8389140541) (lf 900814488709169196) (lf 8389140541) (lf 8389140541)) (node (lf 1843417) (lf 138003205914632) (lf 1843417) (lf 1843417)) (node (lf 1144052860462039232) (lf 7674485120582419595272) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 88255274414894044026257412) (lf 138551552344148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 9371909855430677545006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1130534357884059662) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 8560181039900245147660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3416479) (lf 101166075920420) (lf 872488965)) (node (lf 61026049777679) (lf 10603839518) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 1135012667535769664) (lf 14027432137) (lf 14027432137)) (node (lf 112434676543674628493180980) (lf 129752774836262) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112711552835717) (lf 107213927120940) (lf 936857579513495600) (lf 112711552835717)) (node (lf 1107989974287311026) (lf 918826688598081576) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2056395) (lf 1117015860944044116) (lf 2056395) (lf 2056395)) (node (lf 16712114409) (lf 1044943975603830854) (lf 16712114409) (lf 16712114409))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 9298122878036193493036) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 738675560435449868) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 118756382916616) (lf 3178761) (lf 3178761))) (node (node (lf 30239724199943) (lf 1135030262339436640) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 105565196386356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1130517865612050452) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 9002749776382260445198) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 891813892295540772) (lf 1105927)) (node (lf 1369129474381430824) (lf 9372062969021915398174) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544200348022960848916) (lf 963880277192114248) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69827109511255) (lf 14496784432) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9597722761) (lf 918829992434565166) (lf 118761215950928) (lf 9597722761)) (node (lf 1116998273120780468) (lf 136350717116456) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353229) (lf 9372081019704308629600) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 1071971070926241872) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 112163272900684) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 819750794927980590) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 1044920335097200652) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8707754990291166740488) (lf 3375389) (lf 3375389))) (node (node (lf 57727112224777) (lf 7379454321087469649950) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045382) (lf 9371909858729212428340) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104127639757) (lf 137998776172566) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391829) (lf 7674521155976508391444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 1144003926154002462) (lf 8781587017975575740452) (lf 13355901063)) (node (lf 11363716799950764785700) (lf 7527055300772736909352) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061571270) (lf 1117004865827618892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440087) (lf 138002669437008) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10134659219) (lf 98966985932852) (lf 1071971067906097220) (lf 10134659219)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 738675560167014408) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 1130534363923857512) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140077751713934) (lf 123158389325902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 137998239137806) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 738667307253137420) (lf 3211559) (lf 3211559))) (node (node (lf 11745468587) (lf 8264925058224903012382) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 918834384776822838) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 101166076878884) (lf 69826438291503) (lf 69826438291503)) (node (lf 3514795) (lf 936830091722784788) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 118757322522646) (lf 1335429)) (node (lf 1062952877763674276) (lf 105563719991326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 9372080996614564446262) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 16845832230) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 878297596391964716) (lf 1071971067906097190) (lf 7453250302387237781643)) (node (lf 65424633258007) (lf 9150449844055423057960) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 139646433132622) (lf 1827037) (lf 1827037)) (node (lf 206716307161192) (lf 129752774836292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2080563219) (lf 900825489529700416) (lf 1071975472529522768) (lf 2080563219)) (node (lf 499757) (lf 8265060173910305767468) (lf 499757) (lf 499757)) (node (lf 827427) (lf 1130533257969762312) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 7305577260705321746440) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 14362001443) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 139649654702126) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 738675560972320788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 1098997065730392076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 118758261964836) (lf 1409392645)) (node (lf 131403384971407) (lf 10603888670) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1116998268757901376) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 134150821412902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43432789794827) (lf 11544059948) (lf 1044949469739221040) (lf 43432789794827)) (node (lf 1107989974220161174) (lf 9150503887250951602216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 16912449620) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 1071965573368102982) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118209782145159) (lf 918844286085726280) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 138550008840236) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 85221546786828) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1044909887320358920) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 16644595832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 918833285265195060) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1062934734143586324) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 936826793187737614) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 864780749256523806) (lf 891802890871013412) (lf 4764803079)) (node (lf 3691405331) (lf 7379472340983537303592) (lf 3691405331) (lf 3691405331)) (node (lf 65426781003847) (lf 117661166649416) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260759) (lf 129752774836272) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14026924169) (lf 107214061338670) (lf 130856380727406) (lf 14026924169)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 85221278965768) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701))) (node (node (lf 6241296397) (lf 1008918477656555596) (lf 6241296397) (lf 6241296397)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1071941932861472780) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 8781587002582412951560) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160357) (lf 9371702681051725103134) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 9371954894725486215220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127590573) (lf 1130517865746268182) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424599) (lf 7674584206371291693076) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899020807) (lf 878297596123529256) (lf 1071975469576732708) (lf 4899020807)) (node (lf 134702322573477) (lf 8264925063722461151272) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 1008918473160163404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 138004280049768) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 12080930868) (lf 129756868476996) (lf 14161207443)) (node (lf 2056383) (lf 819749695819005996) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 85221278351368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833145) (lf 1130538761970434152) (lf 17114833145) (lf 17114833145))) (node (node (lf 15033958558) (lf 138551552344142) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 1116988373153202222) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 137998239301646) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 7674584201973245181964) (lf 3326247) (lf 3326247))) (node (node (lf 15772016811) (lf 7084360459103108497438) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 112162400469046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 891802896575283236) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 7674737328758622568468) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1044936278686892054) (lf 1335431)) (node (lf 1062952877763625100) (lf 918821191039942686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 7896125303430559924288) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306159701) (lf 138001997414438) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5167489029) (lf 864785697394393132) (lf 108863999754288) (lf 5167489029)) (node (lf 11437512784544503578646) (lf 900812289685913640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 16643981390) (lf 1810587) (lf 1810587)) (node (lf 136905775554777) (lf 134150821412932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838725143) (lf 105564055699520) (lf 1071984269159415912) (lf 5838725143)) (node (lf 12953559213) (lf 9371864818334892130348) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 738665108900970504) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565637) (lf 1135024764781297750) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 819754093462863924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 85222083657748) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506497) (lf 738668407435853838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 101166076002340) (lf 4630814725)) (node (lf 1071961176664260750) (lf 117658348077086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 136352327729216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513076) (lf 12349300784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961593105863866925062) (lf 1144021519279570988) (lf 134154915053616) (lf 9961593105863866925062)) (node (lf 106115288719529) (lf 11274928168) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 136353804124246) (lf 6241820749) (lf 6241820749)) (node (lf 16711884985) (lf 1107994370387132486) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870385950048390) (lf 109956397858883) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 810743595673223214) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 85221546950668) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 891787497708224520) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 17046986878) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 112162266251316) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 738675561106538518) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 118756785815566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 107212987547678) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 9298167929425630068808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975031351) (lf 134150821412912) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1712269) (lf 13087653934) (lf 1108013064030961768) (lf 1712269)) (node (lf 516139) (lf 95669054717996) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 698134917183275016) (lf 8523604055) (lf 8523604055)) (node (lf 16980549821) (lf 138004548747372) (lf 16980549821) (lf 16980549821))) (node (node (lf 156136825651212) (lf 1117004870861127756) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047702576) (lf 8265006131814288850990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1099008067021611172) (lf 1107970729880502284) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440927) (lf 1062968268442927112) (lf 3440927) (lf 3440927))) (node (node (lf 127555698237604) (lf 7895981169550786134046) (lf 127555698237604) (lf 127555698237604)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 1071941933532561430) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473755) (lf 936830091722620948) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11342520455) (lf 900827139132686376) (lf 14495907878) (lf 11342520455)) (node (lf 134702591025317) (lf 7527082322370501181480) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930377) (lf 9150548943038434689100) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310192311) (lf 138004682702958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704425491) (lf 1135006070465912884) (lf 8560226107782356140102) (lf 5704425491)) (node (lf 1400987) (lf 7527136367765052981292) (lf 1400987) (lf 1400987)) (node (lf 193520556802128) (lf 85221278515208) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114800321) (lf 1130537662727225452) (lf 17114800321) (lf 17114800321))) (node (node (lf 417827) (lf 123156241842260) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 1008901980485746734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 1130517865209397262) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 936825693676109836) (lf 3391789) (lf 3391789))) (node (node (lf 26941055082509) (lf 8264952079822667284510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815690) (lf 1135007169977630774) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131407344877742) (lf 138003206144036) (lf 131407344877742) (lf 131407344877742)) (node (lf 3228009) (lf 1071975468502990868) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 972891878788300822) (lf 1335443)) (node (lf 61026184060943) (lf 9150503881753393463326) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513254010252525640) (lf 9371864829330008408128) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528305913909) (lf 14496522278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13758472331) (lf 918841537910636588) (lf 130854232637488) (lf 13758472331)) (node (lf 105015777091735) (lf 109962437656616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 14362001492) (lf 1826971) (lf 1826971)) (node (lf 16712130745) (lf 936857584546742342) (lf 16712130745) (lf 16712130745))) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1135001672419541036) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1130481581190922252) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 74770012225544) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 15033172035) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 9371765743541136310324) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 137998641954836) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 7674584203072756809742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 13086916643) (lf 118758262046756) (lf 10000375941)) (node (lf 35737416622121) (lf 9298167906335885885470) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089988771729391762) (lf 918844280381472840) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 108862053597232) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10671480967) (lf 900815587817930787) (lf 129754720993348) (lf 10671480967)) (node (lf 136902151184565) (lf 1144006672785244200) (lf 136902151184565) (lf 136902151184565)) (node (lf 761933) (lf 138553498501216) (lf 761933) (lf 761933)) (node (lf 1024123) (lf 1044949473161969744) (lf 1024123) (lf 1024123))) (node (node (lf 153933104447496) (lf 1008916280780783688) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114341567) (lf 98967723868206) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 1062924286098440200) (lf 3277079) (lf 3277079))) (node (node (lf 57727649128487) (lf 1144052852273938499) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 1144013269854961716) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429645) (lf 137998776008726) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211601) (lf 972891878251429902) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 9076689887159191650340) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 6641611585233067819048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 9372062992111659581512) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538359) (lf 16845832260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675923) (lf 1144009973803499566) (lf 1062958370958917700) (lf 1543675923)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 698139315229851656) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 138005219836022) (lf 2089087) (lf 2089087))) (node (node (lf 1288081172555022350) (lf 1144026468625399884) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581247) (lf 109962840309806) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 738675560569667598) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 6051171644292049518604) (lf 3227941) (lf 3227941))) (node (node (lf 1044936279962452104) (lf 6715398556030482104350) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 42336231399437) (lf 105565330604086) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413527748780) (lf 137999715450916) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3408225) (lf 936849887495585812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490266249) (lf 1008898686447255592) (lf 129754720993318) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 819747496795750440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454570696) (lf 9371954907919625748556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9372063017957968232630) (lf 108862053597252) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5704687637) (lf 100066497511478) (lf 1044953874094161990) (lf 5704687637)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 936833943771676680) (lf 15101305041) (lf 15101305041)) (node (lf 16980385985) (lf 1130538762373087342) (lf 16980385985) (lf 16980385985))) (node (node (lf 1351717) (lf 1597524) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1144009971320127534) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 1130531059349127182) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244337) (lf 891789696731480076) (lf 3244337) (lf 3244337))) (node (node (lf 59926403915789) (lf 7527091324072197799966) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1135007169977679926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1990771) (lf 1130533259848810532) (lf 1990771) (lf 1990771)) (node (lf 3244397) (lf 7305649325995941199894) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p34144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d439787db0eda49940d75277a0ae013c93f925500ea40b481e850f0a161cbc3ed876d035e086493b527fa0ca150c82852518f1e1ebc1c3844d08f91fb693e92508f4720843f685168e331c643d14815901e207c40a527da05a49ee0de903ca4cf09e431d5251a0c6499c9285279a4ae1cbc3ed876d035e08642b8903d24ef08749389066a4eb16b42ec5273843a17b2928d063205a49b492852718b5a17da928d05724aa494292dc169059549462b58175009e0da403a91e10e521cc439788210f1e1f6c3f687af0eda0e1c92f81af0432494483586530a2e169c2f2925aa4a315ac0ba81af04320da4928526f889a0a2409b526da09249ae35c9060a4a315bc928852b0bfe145c2f285f720cd49a636a8634a4cf49848305265843a40f2931c7490ea947be0f782fc8f3f47bc3cf52618ae20dbc1dc8394a4bf05d42b581b0a4bb1ba483345eb8b5217aa92dd06724b315b42fb525780ea49560169050a4a7086c0d7525186d205d42b581b1070e0a242268680a49f0864062524d8f5a48fc0d7524b81ba04da924c03f238148ce919876e802b002400a8104a48f141c23d52458a0e11fa921d1730f51490613c8108a47f1f6c3b6523d89360fda91dd1cd0fe548e610e81aea46f175c29586348db71b6c17e446f82ca04d2236c46d093211ba91ac291242d48ce3c787fb0b0548c61cd8587245f14f4828522d8ace114c1c3522b8fb61cba914c05f01010ab62bb8061072d0aae15582e90559489e2a686ad0b4148962a686af0b41488e0288083000d485e0ba9216a44305d410d81af0166487e3b4873d902e1cf290ec45f072d486e0068009026148660048132a42f158402b81b0a42b181c34c868087230dbc1c8428780ca0e52141c28705c20a0a31fd12502c104e622e8390826b04e400a81348c7305e4020819a8bbf18fc28e86388bb7177c28d85daa42710942618400a423157c2c3520f86820a92906c5330045482e0738132a4131e3c3fd52078abe1584843418382e600c40ff8182a40b039c08446838d921b1c383467f8cfe1494341517f867645fa3c3c81b0f0d480e2b986e90cf948061518468a3ff05ec0f48022a3c3013c8f051fd802e14d28fdc56b070b0da41c251f986d2016c1c34811901220428fbc25305f947d617282f7041947ce2fd8726905f0e9441751f180ea1d763ae91ef90421ca28f6c7f70eff205c3bf51eb8b0a47a60d791e78bf61fca8f2c81f0ef520be8ec882f00e9478e8e687bca3c30da41c280750f4e20be40f87268f8b20bc41887c4a3bf0ebc1d18cfca3bb079c11847c990361f228edc5350d96182c25551d986d205d43b287a7036219341c351d78ada16728eac2dd0f2220c43c451d382e645b40c34825864e0d4a38fc8250e3e47463ef84f0a39f0c9c1aa4819860a0d52390c72110310de61b38378a39b207c3d351cb892e12a41fc51c982e6060a8e3c2310bed18263658608a38b0d9c29e83a906f1470e39b875e8c13182425551c181ce0412243c48709e146fe197811502c146f619980b102c5467e193919ea3771b0432386e2a3730c442e186d2a36f13cc243c35707df1f943f3879687d70fac24383eea36b12bc276410b88ae1f3c3ab4107820e003408551b382f200f42aa8277039a068238ac0070e2a1c4a1ccc06707311d0e89187dc88cb206c3a1439986de11942bb8398a3630d2437651af8ab616228d6c53f03051d8e1b78762a3571b5c17e51a988ba0e5a8d3c54d0b39469612d82fca3470dbc1da8571072d468612982a6a33f0c1c1ab519d903e1fca8cdc0e7026d1bb636486eca3270dbc8c9481383ce0832402c81f10091c6638c8812a333361c6c284aaa32f1f6c3d1519590421d728c9c45f07660e4a8c8c3b5231f15c48c5476388be0ecc1cb471d8e3a1d8a047c14b011d46361b78392a3170dbc1ca51818316008a3a9d1810ea546262f08236a30f16b42f9518581da04c28c1c0e70261460641887dca2ff079c11b517d86de0e628bdc4c3084a0fe28bcc7a10e6f205c39b517798f61bc464147b990621ee23ffc8170ffd45d626183f8a2e720843cf47cd90621f328b8c7490fbd1dde4138776a2df44b43ef47d18fce1f423e7c7210f9d45b63d187db0ec145ae26383fea2d30c5c8a451678b320f428b2c78110361d2a8b1c79f10421fd28b0c61d061a1b428afc5ad0bad45763c0881b1051456e2b991550cf945662b985f2a2af079c11945a58ade166a2d1c5a30a3216928aac5250a5617ca8a9c5190a3617ca8a8c35b1055453e04885b9229145362b9867ca28b0c2c8a2514b82f605f417e514983ce084a8a3c6c7063e174c36e51318d7e44c28a2c6bf098218743685143a2660d523b9c7930e93209c3a44711a2660d4a0f2c7110ee607928a0c1890636083289fc37106e612aa89ec43108ad44ee1369136a273094c89bc1e706360bf289ac4c102a944ce8968792a263130436847998eb617ee40f87648bf317e429185fa8e4b1c943cc47eb8e221fac28b477990621de2897c0e7004544b64138824a2571e44894c8310ea5449e0b19125906a1d663f38758a24720c441751218122084a88fc31b041d28a61ab874f905e20c43c84723899e134c514435b8e461d3a1acc35b059e0d6288ec4b5060a055288dc4d30652058288cc3d707ed13de6408419192d13d627b848309e9) (ReplayFast.packedGroup 6 0x1b542a89236901314ac2eb47ed8ad6016c20383848fb3015494e476f80b6497a143c36f050d060e2a281828ed7016c8fd476589ba46f23b1c06723251cfe033876281e3052407846118d9618420f8c17b03e10f6e1b883da834705e40d141a182f206820cec1790339067e0bc819e8b6f1b342db439786de0e5a12fc17d04bd10fe1b9843e833705e40cd4167828e059a36ec6c70db91c4e18991308a1b131c8a3439380aa016c7ca42c985e20bac15340af815e415c3b280550a1902be16480af07764182057c36f059202bc02f839308be4182286d26b1f3d085e28685ec842308441718216815f40048169049015e4182156c53d0b09048624682dd255e1f62057c2c925120b243f680570eca0ab48358561052240f40df92170ede1e3c3fd925d23d21a2483490510d0e499c3b588090e7e1d9c41087350e263dbc7e7803b04f249042ef80dd0daa04840579064a3d347a42c187ec9edf0b240ba80df01a6488c7b7526786ce414292ec2c9077601841b7844d072547ae030918aa3b306fc8f547a78aea462a156c3bb06de117415647658fda415c95a9061207a1d948f487ed20ae157c3d3906b205a06fc8ec881f0fe616128cec5ad0ba91e9e8f490490f4e1d9434387ed20ae157c23082a3205a19fc0df91eb24b91e9e81e87650d0e1e9c1cd925720c11e9e800902d23d2415c3f681bf0abe0da4933878f0ede497c08c83870f5a1f6c3fc87a68363157c0d8919d24211d963b287ed20ae4ad61cf9050a44700bc9114765a07a0b248f4902d02ea1fb482b855f037e48443f9881f0eca06bc10d9288a2730d0489c52af8fce1e323d3c7ed0abe1e9a951c78f0edd49be374867e8f4f06fc2c241b182ea0da43b287a7036249bc1c3522f807647028f4d22f0fd946be0df8175235e08748f4526b819a0b22833c57320cd499e3f6855f0ff616128f5c175043a47aa92ad1e70b09493627291b0a47748ec2c252458d6e491209cc57702711f1e41387c6a48f1dcc1a842c9859240f21bdc36706f548e6358847ca46305d40d8521582ea4a74113924ca0cf1ba433d42c9a0c20b2435b90489e3705d491c42c99e361fb416483ad20a11cbe28c8361802a462a164d24720c23c6c3978fcf0592117c93542c99e36418495b92470e5e3f3c82492c300521fb40e4813b20024914164906b00ea419c39842c980ce15dc94182a306c20b2409b921501da0a12833c78f0ff6419a397d24720c24adc78d87ed03924124397845d08be41ac800855d0096495455092b5246149563f6868920d209e41b282cc8e5f418482492471e361fb40e4872f2002019c073813705120a8c816906b02ea158402681b10ede1e3c3fd847d20cf1fb40e492ae8e5f1fb40e4804b205a1cbc29285190aee15d4933906b20ce41a4344923523ce46ba397c7ed0392495403a87ed0ac21cbc3ed876d257e4a8a961c04d20594b062b09252a57f01948be52bd8a7a156c2c25247a0c23c6c82b92472092013c352906b0fda0e9c0e486b120d24aec95ad2b520a14a8e9298f9ea48f3c6c82b804f0fda0e9c2af8369256e07248169049248e11341c387ad0fb61db4951925ea57714ec3449210a57316b437485f2a56f1fb42bd81d8a56b00b43f681c925671fe4958c7db0e5e01d2957c7ed20a214f41cd92ad8aba1612955c6d50ba9482639892090b094aa69048730a54f1dbc28b878f0fe14876033921ca4db15c41cac36f07360e52831c5a90bd91ff641087fc8fdb418c93687eca54b151c22286248fdb1fb48304739903e1ce2403c817100d4a5e0fe854307d24a023f6c7ed0736495a93dd1e5048949ae09d9000848f05d4123525b80760202057c0d324b63dbc057803303fa0fa404d52578a0e12023c4c8310f120b723f6d0630fda49ac0328f9f00c23c6c81680470032418481e83b90ae206f492b872f0fb61db49298569027241aa935c7ed20c6415c824927b24d64184816805d1f3e40f410d80470ad605d40e983c5252e06cc951c28906ca0b2a94cc0df005e4a6293dc7ed20ae40b42b58f1b24f640f40318f9f008e06f49298765103e1c9c92b525382ea06f4929527b9e36400492a9057205a011c93d80750ad60da4398872f0f1e1f6c3d7876d070e046492f52a18c0e19ea94fc54b24e94a762b184110709494629585f68fdb1fb478d906324a24a6e1b78571077a0e5292dc17501a603347b78f9f0106086c02981b3243e02da928d06324da415c3f68f1b20c6412494e929b2002418481681d30102074c2b5805b02ea496c0668289207a3e7c10d925103654a6e94d929d878a418294dc1d30102009401d80391f9e3dbc06f80cd207a3e7c94c902ca4b7496c90d52998ad6016c0ba83690106086c911871b0e2e1c4c3c787db10421ebc3b6873b070e06cc08f80b2a52f15ac02d9250a52b0e14949c0b70e7a1eaa948c51b0bed4a3e2b7859ca51b128424d8466a5170bc41185289819a3e7a123c1af048e47968f28764a50f0b8c118528588c20a8c09a528385460b2a940c5a90b8949fe1e485a2a43b15c41b783b9243949f62938529004549961b48291245a497c91fd23f0f5949461b492510edd46a61b7856f077246a23f6d0630fda49f493252778cb614d2932c50f0a1649fc93b9264a4f31b543825277a05a013493c52658a1e142c82b804f24ee15b4816906724aa)) (q (ReplayFast.packedGroup 6 0x162e21080e31eda3e4c7ca8fa300ae15847cb81bf1ed62a6c8f4811902d648c47d0847f0bf61a1c2c54f6b9eda3dac0eb4f9182320e1a7b6c42101c602bc6f890351f9a034c7c8840720b640ac81d8f6d20ba15840418a9b022e206a7c8cfcd00a22a5c82e8f9120623d9c2af8083070a1eac39e80b5022e313a7c8c051237a1fb482f87af022a045c95181b3043641047b48f91207140d66f8842101c602bc0da9035080e416c815903b0ac248842fd87f3055a413a81acfcd00a2075c0da80d323f640d489890311ece3e448145131a372045482f503580a2114c8989215206240d42af86a5070a11fc3d584eb243d48568dc811f20bd47ee82d902b20763db42b08fff810645827e6cfff080e3f328f4ca9b022e271a8f3c53d102d478e10d81ae904f074c7cc4421884246b441344219be2108405751bd8ac215ac82d516184364002413c827015d41c62b786a30b4141563d681170711401635985a29f9f114c8384fcd9ff6014c7ff90051ffa06fc8354fc996d6047c5a346958ade1a549504fa7a096409c0df9036988311146204fa58a160de27c8c0330abe451c921838690631f043d04827906201844139053075241b22c5c7f30b13162c28585889be71fcc2c04df180c2463249bc061104d24ce274816688130f6404741fb9bde37cc255414d85e20aba090c7170ed9038e057805f03f6003401280390076038c0908133026e056c1449055029a05a42048f5f1f363e447cb83e507263e54499856b1f4a15b449b8f99244a3e9c2a383790f3a17ec0d9823f182524de91880fd0ece45cc1bb49339f2a1dac49b87aa8813101c82f84088a270f941bc440980aa101c7b3902920a2020c05a873b0e7a45cc3d5840386f2142c1c2414d83f6003402f813301c6209c0b5847920b1048602f80e3104e02bc8d6883081c707ec006805f1f9e04cc09b82890a26056c01d8039004a02bc0718fa31f3a3d7c7cd8f95228e1e742fd876f037e3e5a071c4070806102482d8df11eda413c7e6902b01060d9c8a3817500a61e74003873901c60384059814f029a088411281208a2702bc0fd80390a2600944998fa31ebe3e6c1f291470f4224de3e0841e9267415402f81fb001a04cc0ad8fcf015e00e4289803b004a24cc49b8a9720ba015482f8f6720523f248188083228e03d4003879ca0bf01543f687ab0e7a02d405c808304363da282ed05b205606fc81d451380be144a82ac07b03f541467b383e520513f3e02f918c9ee7458c156471ba3ce0ab2289d18d0843415482d83a9209d07ee02f80af231a07ec04081b503a640dc8138f99208e15ac029821b080e144a0fdc05f0102017c8c680af0e36034c0da810d03ae10840fd84071ed749147d041fba0b63e74815903b1eda158420480530436488404182470ed2206c194877f02c2091489481fb0f220d523fbc2ad0a7a00d43fa917306f51c6e0da805f231a02bc7e791fb242a478c0698f73080e416c8158f6d2442158404185fb103648e43f9815b20ba4a1429d91e920bd144e0d787690e7a02dc04180d31ed510860da85130e3610843fb84eb0d0e11fc898471ba04a1c6c8dc90510512466a3fbd1610fee3e8a8b0c39320d61fdc818471b87260da47cb90251ed205d43b591b9010600bc3d7828924961c6a7b9d1fb23c6144c1d18393206245847b9442188423e747ca91bd0ed5108621087bd0bf64734911905b0ed640c2911d22120560e4c2af8384a443014c10d8561035d487e3e08420a42b412c1d19046a3f73e8c1d18f9ca3d31a242c151e3a0760e8c82051d98abe0e148ded1e3084146ee0b6847ea3731dac8d7d23f0edd46b628391938d6611fa8b0c21b010615ac80045139f3a3db4041902b2076086c0298513016e039c39e81370ed20a240d5514787ca471282ac3a3073a4152898c3931f4240fc817906b8ad6086c7cfcf9f0ed51fde2af85890fe61fdc8e687c1070a107c02a8f5f07ca3e6a834c02f0e2941962ca90618d421ab43088534a0af0d041534513a0763e748158fcd1eda05d410d8053005e020c05b873b0e7a1da40d581af0512144c09b80dd0e2941461c98fcb1f223f24824c7ed0ad6086c7cf503da2aa419a816c2890d093e9620384051f49400605b921f035d3f3e82c83a320d93e7e3d792a3035d20c682c839d20a520be1448134904f15c41cb48218ad220ba40fc4b509e1206e0299220902f15848ec480d8ac246ba3f8c56324291fbe02492c08fcf013492947e580b649923edc36924591f5e34490ca8fab05cc8d647d38d7e46e23e1c4d72375061e0b98186830b05cc0c2437786ce0dda1bec36706f906ce0ba81b2835705d40d5438786d20e1a0d7c175035d06b60ba81ac8dcb1b0437246e38d821b8a3cdc6bf22c11b4635f86d087070da41c1438986d20e22369c6bf0da51b9e36086e68ea31e6c3a8478f8fce1f923a2c7e70e891c6e3c7871a8e631e3c39847178fb61c5a3d6c7db0f591ede40687b68f6320343d8478190361e023c5c8270f151c3e413870e8f6b209c3da478d90621e323c1c8310f051f0640b87c08e6b208439a4437903e10da1eac81f07a9001e40f80068a2f1fc428b47b38fde145a246c7d709191e363e9848c8f171f5424644378f8610da1eac7b307a90b763c682dc8e1f1e2c16e40078e1e001a38bc717000d1c6e38d80069edf) (ReplayFast.packedGroup 6 0x20a298ac33709be1b9a135c309030209aa989c553033d4b9e07992e6a62302ac8c4530f8aa60672986c2e305be0b84119930b8dd20a9a133c24d04cd4b2e26892caa61312f43e945b58c4216d21f6c3d307d94c1e3e48448a60b1c5c3d952f389ae4bca981c32b0dc94b4e41692d2861b0c3431086d08fa31f4422b47c58862191c22487c50dc94bfe05092fea603062413e52ff813a008a97ec18903a94bee24d83fc8d1b19042bd868c8e231c4436852cd89be4b321a9c35322661b4a2dac30d0b6a1b4297cd1230dcd41e60dc9078a5ef030411847cb8ea21f2a40ec72510394bd689686d0a5e7191c37252f18aa60682977c313098216e436952ed83124ba4975c6d5041d4ba60c4827ea5cf184c14052e587a6104a971c82b25c31e3c27652df814a084a96ec2790bbd4b6e19b91270dc94b662f486e6a2bb03ec0aa45b5a2ba09a2046c213011a16d41ed52d7850a0bc410752d58972186c36852d38c361c4a1f5c09907d54b4632b86e4a59f046414b52cd86624b2e32486e487d70dd496592c907d54b2e18484b7013204040ac413d8e8204f2964c7b70e991f463e888348d2320a43908690a58f0f6c25547418e921d02962c20d03d617520cdc04303354026086864105513c8e04c89d89e2b0adc15c85a29e27153c0ce4ab7956e02c45384059a0123c5402d80591e253c568048f2300ae3c52804c04b009a013c80452c38a9240d2960c54f256f00f40cf512f80c644ba95ac56b035d4ac68f89034a55f00b403a52a182321dba94ec02b23e2497294dc04b00e94a4e2b092898a7e1612937c0650f4d49ae13a81069edb03ec53b4775888a3db2112d2b10ed9088622287f68237020c0d580b38166046c38a42038a7e00ac2b080490e521c9c8ca85fb0faa06143f78401246209341848221044a1e243ba8202a4a3149492852678082067a911c043244524de49b8184a4cb010c2aa827b0341497e343850308f5497629f9034a4a71c3c3c98354a4971dfc12252458abe0e9c01592438a7e48ea2d9c5b303e14906295851b0c7548fe013804900e948ee9048074a4730f741bc523784ea040a81dc55b080a40ea246c37b06f212dc21883ed0f6e123278dc5651e3548b615782c6a44b14142405223839e153c90fc275034148562b287e6a3f71534353859aa3db019c8c751d987ba46f62a48378a09f15c4827506f8aca009c83745138a92144a82ec563004e41722dbc3d70b6d46e612982a8a2f30dec8a3c7a50e6201d2898c565009a41be113906b80ea41a68f981aea0bf158c82ec40523c1414635c83bf0b45413e1da8286a09315c435c83b90b41411e1d18584a07748ec1c2503986f2458c2c24fff80a63ffa81ac03103ee4722819c555034140c612291ed0b1140ae28c918aa05300f40405003814a0fea7e7c54f033d3e8e8ca87f50b093e8620391d89f3f016c2b58f1a9f3b014c10d8561048d3e6e2b6859a9f2b0bac1094f7380c24a6a7b5c03d0335124e8ca8184839715840e544018ac207040d743fb87f6124c2004f698dd240f27b3c56b00b608742028f9e9ecb3f3c8014f5f9ee6038a49bc261020d1cf60ad816e822700cc1f281128a2b13c4201c78b0fbd044e20f87bf0f7a45cc8e68402821f01543ec821f252503760f7853481731fd42c040b78a46175205ac0b71f2a02bc05a80dd1f3a15ac7cb839b1f420f147d180b91f3503767cb839b077a3e8c7cd8561017306fc15687f522e6038c0698f5e816f02d41cd80af0226101c02a80b7205e0f14818855f070a1eac3e080d320a2107a05bc11300aa02d41cd80af0fda1ebc951856b01ba086c0d984070f561cf405c81150226015405a839b015e1fb43d792a30ad6037410d84070f561cf405b80830a2a3d9206ec113015e02d41cd80dd1ffa40e406987ed0f5205d402a840706d2417c7b480830066043c38a40dd8fda1ea40ba8055080e0da402f80d320be3da40ad8083241604cc7e580dd20d114567b580b8822702d41cd80af0a2a40ac1de8061022640c4069902920a23d9c20f883101c5145605a80af0a2a24dc1e290589ff7150c041803303fa026c8bc83789ee31ad46224937a0760e6c82d905d237a48842fd87f3055a24da28ac05307760ef40698f7120da40fc28a80830ac206fc8b04fcd81c645cc3fa853d0b013e66275816e9f27454c8eb4f6b82b620bc0d94c458ada284e2a5859c8a2b41640308514927b0f8c8e24937a0a60eec82748278d4e3dba3b8c34505f91d163a4911c8e7714e42c0471b80be482a2c5c57522f91456205917d0aea41ba210c05320910e0e34f926e83971c6c910411d89860fda089c40b22fa15d481940e38066451a05ac58b016a209c7cc8fa10d72168a05ac58b0af61084071806b015e284c49b8369080e015408e8ffb152e034c7b3808303961dc43a2893d016a1cec39e87ab070a0e0c28a81130e2a00bc0a2493d810601542038369021e045c49e83830f521c540199028823b24dc057840701c610843f687a90f5e4a8c7b580d320be31142b5817500aa0da408e811f0366086c0568f690e2a00cc81c4f6d8a8e0dea7b5c7ed0f561cf402a84071ffa086c05b80831ecb034c7b249378b1624dc8d6905897c71ad42d14a13836a074c5098407204e015483590369427074c49b904693fb27f4509811517c527f608c811713f9))) (q (q (ReplayFast.packedGroup 6 0x3972702c1fd00d6009417282f70426125c6ee81d5009a4dac36e8e0526b612a424b83ff162a1ad4589861b16194dae0da854d0d5e4d6c2b6859b1bd60e6c2a19369a28e0de29adc3e91bd5492e0fe806b05ca0bdc109924b2692295a925c1fd096e0b9417b82130952125c021854f07fe492c9a08a57037a38446c98e2f07d24d1e2228b0ca49707f47068e5d037a4d6a7fdc3e91ff502b617b82ed046602b2400c801232e0de2570c44504c62b828f2d1950ef92b4667b803d1bd5200e925875e815b12dc17282f704264d1c9a180ad10062b44673934923ca3772991c4d326452b46401934726922b429b3c0d119b52b4656882e505ee084c25b9347015a16a49a1854503061d7c3ff85c507ce1dfc9b18245043a35840688e1895a3200c17282f7042612dc9a380ad268600946938cd70a8a070c8e4875b0bf634ac0268f1a90070b9417b8213096e4d1c05693431006349c56881b71a552b462a285a9004a47243af87ff0efe171445180cf26c63472401c497095212dc1ff82e505ee084c9a380ad0b524d0c4018ad10a8a060c3af87ff0efe4a5c2e288a326c6033c6b65363843e0912568cdeb07d201ec5284803900637ac1f48ad1043a3772401c1b710060fa47084803836e151401d85a9004a1714401871d030e03ec6c940ada68612a424b8d4f1c0202b41ff8e9307d229440db8e2aa6b70fa452840ad8a8a353c0da81830ebe1d8439b919701594d3e0629198815b353c01284a9092e051c1ff8e9307d22b444e9837906fa02b4688803b01fa36ca056c4a9093e125c25283a107560eb404d8eaf1d8e3b94056904f23314d1e25b82e505ee084c2548497007a010c1ff93471d26353c6888db307d207f49a7818d26ab03ec56f534f94a206f47155347892e12a41ff84b7008600f417282f7042616a49a7935519ae348469581bd268d4d560a5814703fa4d6c1f4935515a14d6e0fe8cf71c2208740de8a4aa69f010c01e8025036a06349a781fd26b633dc70891e5843a1594026824523ca06ba9adc1fd07d2150c94b8ad115be200410e919706fa04046c9534f836a16a4021803d19ae348469593478296051c10e8565009a06bc3b488070bda350c0628d1d0822102c69d813b1a7e1d8c69244b785ee0524176814b096e4d3c0bc934700464d6c9b181fd1a9e34ac1199365843a235a9b1c49709520ffc17b82ed1a963bc41198e27043a02644645361809e4d7e03a92a905594d760688236a6b70b9417b8213269e4d1c25b82ed04664d140a5814726ab03149ac5343a6b64d0c6a5534fa6aa12dc17282f704260bb4119935726b24d149ad934f1a954d6e0fb81fd1bf94d669ac821f043638aa9acc4a9093e125c2528d61043a46629abc14b028e03129aac4b705ca0bdc10982ed0296051c7278d2f1ca637840ff82331c124d141139353818a359225bc2e505ee084c2548497096e393c697934707fe37840ff934b07d238ea9a3cd2f1c9e0b9417b82130952052424b814b02f2211c01183ff1c7606d41b783e90a8600cc71f935312620de403f87a519de1cc49a35353873e0e8472581d119dd4d46708821b1ad94d3e6958d1d1a4e086c0fc9344908f05240a5934e896f12dc17282f7042612a40a484970296211c0fc81fd1a4e05e401183ff0a3e067c0da9351114625529a8c1fd06de34ec69b8d2b26a2016c2b580cf19ae00b41d0906aa6a314b429391c785ee0bb48e3506b8296051c062821920d54d3e0cf81790a3e008a423c2e505ee084c25b849709520ffc423934b01a2228a9a6c32906a94d2e0a4814b113a227c01148a391460f9c1f18d36914734fc1f48e82908f0bdc0a482ed0296051c11893451146008c450884726962272451c1471146227c424934b816235b41f48d1ca6934d240db81c319d54d266ee81bd19cd335666a81c5037e377266acdf9036e388a447c2f705da17dc0688230896f05240a58d4b096e008c0bc8dfd03ee0b9417b8213115d12de17282f70426389c6a585e10296051c1b78e8f1d5600cc2b5805b096e37f40fb8549036e4724447875a896f389c1b78eab00b615ac74780330a3e052c0a3819f034606d425b8ee103a234341d080750e4e223e2fd91e30f7706bc9278d80896f06d4713836f1d56016c2b58e8f0066335417b82ed073e14f49a4934b232e1eb41bd837901c60e141c384b707be10c426a878b0f76104c055821b04620264447534b8ad61db43fc9221208e36040678ec2a6933a3c1b78eab073e15ec0da8e2700b600cc68681dd04ea09dc03a8daf1dea1ca48b98774a68f013c03a4fa3838a3e8c3ea53458292052c447888d00454d0e0fc8d2682bf045c0af534184ee067299fc09902ad4b2620c84b10132055c96483eca67b12cc8a186d2a67705ec1185339896a457299bc1250256008a13dc48108d908e613d8238a66b07b411b533386e20fda1f6c4b107d94cc631686330a69191626892cb0e8613c230bc6450c2e1a2a997c5250a3218ea996c3d1079215c48be52cb86624b2a995d17109e14ca68b884f2a64f0e2c1e353258942126c235532382c64c863a984f0867b0cf41a5870a9e97438c7a583a121ed4c7e2188448a5c70b8c16f92f6847315540d1423584720bac11a47d389624b8c3e9531d859208ca98dc54f0345313630e861f18994c66259879aa62f10ec0785307a60e) (ReplayFast.packedGroup 6 0x226a25bc3ab20ba144c71f87a5243a1cc494d8dbc84f3152c25484970b5a09e42ec83bf07f102b671d802500da152c6978d97015a16b413c839b07720efc1e28e3f1c86472c6778045009e0f942ec80750326062c3948a7722e604041bb40ad9b2e38ec0368d2f1ca612dc01e8cef0d66226c72183ab20ba02b471f489b8a960efc2cd44b780da152c02283c507ab1acc2cd4279801e00442a582f3094a06762d6859b20ca167a0c3c149028e04ca036c00500da38ea056d21d027636f2036c0051a5e393c25b82e505ee084c25484970a860fa41ff80ad03fe378472380431b2e00f4677802500da061c1bc879d0bf609e40ce85551cae111407d8bb084f3010c6cb803d19de05240a381b5027636f490d81330512117c704876f1c7d061e1cd83ad0742061c725406d807a33bc02182e505e606340cc806d075a0e847258e3f0ae241241ea828080db06340218d97007a33bc1b3802506f21e7413c892d152a01b4049924a84f3010c6cb803d19de05240a3813b1b7a38dc90d8133056211cc0b740ad892e12a41ff80051a5e393c1f484b705ca0bdc10980ad008609e471b43d58736489c723427984f2365c13b935484f3365c9a38e56815b125c25483ff000a34bc72783e90a8612dc17282f7042602b40228e37020e09e458686dd1cae2c5430d8b130d6e391a0c3d18f1c7d02b66f080250076365c07d81870ec2465c07e837c800b12dc17282f7042612a424b80051a960ffc74780ad1a1a00f49a183d500fa3aac44d8d81019e3b0c1f2839d1609226e06c8eab1d860e742038b0687ab001425b80ad1a1a0f5403e87a687ab001425b80ad1a1a00f46fe93431d1e352c0128ef111364b0c1ea875f0efe228c77083a91d864d8c0678d809147001425b80ad1a1a00f46fe8e8f1a96226c012926d07a9226e0db8e2687ab4b0c3b091970a26036476140ad800a12dc7478d4b004a02b46fe804307aa3b840e483ad11364dd4713489b800a12dc74780251a9602b46fe804307aa3b841d681c91b0248fc39385fb2442389a3ddc3b30f4d0f5674787bb07aa0e6c1d0918f1d551eee0de8e2687ab3a3c0568dfd1b5e226c394872722e617ec3ba8ef507aa228c7558e270296051c2b587e70f75228e2a785711daa1ab41dc85a1039e39c244dc13b00ea3b546ea804f243a3aaa056c1c325861d84915889b1dc202b4755804f074201d244dc1c325861d8491583ad00ea0f560268e26815b070c9618761232e48ac936923f0a2636048278ec2800b12dc17282f7042602b400283d51136125c01d84a907fe2b840fe8e8707d22c3407e8da891370f540028d028b57020c04d43d585ca0bdc10984b7015a001457081fd0952125c45183d508670ff467f83e716210f5600282e505ee084c25b80ad1146333c57081fd004a12a424b8147082a354c1b3854307d20ffc44d89d30a0a03445878cdb09a612d427780831ff61f7404d839b0e661cdc3d387a119f60df4568800708661e342d5840f07a9354e17282f7042612dc0568005114633da568c05526cd228e57084a9092e0ffc6c78ad101b200ec6ce81fd114601ec52881c500fa354c7454d8f892e12a41ff803b007a07f41f4937d1b1e01ec52881b71b254df607e8b0c9aa700f401d937d0ada354c913537d85ca0bcc14293549aa700ec01e82e505e6074c13e935495c3009466b803d007634dc9a18d2726fa351c2b68ae11a860f1491381d31a652b866908d271a6e0b941798d53050a2b829bec543038a1f543b09195232e1fd449e8d3f1a860f043d38d3b073e157c2c24005815a12dc002937d1a764e246a381c90aea00949c5857523160ecc6a1538b9a6e0eb429c8d3f127a45cc3fa85850aba45f46a1845d1aad4e26056800526fa34ec2ba918b270f0ee46a1537d800a12dc9be8d1d270a4e1c1d08d36a70f009402780750e4e17ec695856b23c54e160de8d2aa6fb00940688d3f074a4dee0278d2b26ef06f4904c56b20d5001605684b7004a0b9417b8213000a4ddc9bd804f24124df46be8e23037a15ac835938387423a2a9bec04f0a7207241d3855f247548269048e8b07423fea904c53903920e9c2af9209247d4dee012937b03fa3a9c0e4937d0ece1df4122821926ae35c49c0d2211c294df629c91731cfe0fa41d68378a6f712a424b857523160e6c1ff937b01a24df29bfce8b1c2207249ba537d83fa35b41f48b10a6f701247fd8e8b1c22072410d840123e648fa9bbc8a326ed4de6122821926ae036a9bbc4a9092e0ff417282f704264dba9bac04d0ac241aa9b7c1fd162138161cd83af24de3a9a002c0ad096e0094702854503864dbc002804f25620e849b5c3a51d05492e07a8006800b492c0358025000a0e6c06d926f26d500160e18545206a1d7c39b81fd25620014451809aa6df38140e18545015a12dc012919126de4ac49b9c04f26e3013470a536fa4960e6c9b583a11d0e125c25483ff26db140c216536b892e0b9436e81c30a8a40d43b0919703fa009417b82131d663a8c35984a9092e0ffc73f83e906fa2c4c30d8b14a497070c2a290350ebe1cdc2b681fd004a492c04d800525620e6c8fd535b9d460e9475d524b804a0fa42a2856d114647ec0e1839b076a4ac40278e7e9c0b02b40fe84b705ca0bdc10984a9092e492c7028043031a073c1ff935b15be03ec6cc535b87d2)) (q (ReplayFast.packedGroup 6 0x2b46c08d8f1d1e009c2a981c90abe013c03a87290e4e1cac9158735239a1dfc3fc8bb1089a10b47438eab0a763a5c0a581470a061aa436a85d70baa1c340f983dd069e16ac121924f1ad93aae2af8149028e161c3438f691d361f6c0998dc4885b36bc0568d811b1e3a3c0e480270abe013c03a8727239a2ec4226922b0ff21ca48b9837f0af614f41bc858707ba497c1e6850908593a3e6a18ec30159363e6c080ad1b5e07242bd8d8f004e3a3c9348eab244e37d2755c3b326853a3e2af804f1c9e01d491587f9055a37aa6c7c0ad0392350c693853f0056395c05681c90f76353c2ad858525523aaa6c0c0ad1b5e07247708d431d1e3b0c693853f00563aac91587f90b0a15642ae8d8f1b013b860568daf1dc2491425484970296052477083f900da154c0bc8daf015a07241b780231dea16b42ec81f303164834778872b0efe4de4056527d84324d5a906c57b07a22a7a77ac4a9092e3b841fc80ad1b5e15ec77a920d1d0e0f441f28c42a41b02b46d7920d1dc13bd675d8ef51d053b860568daf24fa49a49568ee1244d4d0e0ec8a9ea55b02b40578df51b5e49f493481c91de21ca48b980e31bd54aae93780daa4fb009c0e4855f009e478494e80af080e357c8358ddca4d30724254849f092e12940fd93712539492e73f8e4f1bd5491601381c90af612a424b83f90796491473f8e830abe4784203937f1ad9491601392451d3e157c9b0524582f205240a583e51ebe24c454a855f004606340218ba901f63682913c1c9253a013470e520d86de05240a581790046010c77a90619b3a3bf643a813b1b893bd61b781c91dfa1fd48b98ef501c604ec43a8dcc9dfb4af415685590aba363c77e4ef58292052c0bc8023008636940718d9c9de3009c03a804d009621d46dc4ee1839207dc92e929d0ebe0124025877f048a086443a93571ab53aae03a804b1d553b0e0e48e8f06de05240a581790046010c690813b1d5721d46924e8f9a76157c0278d37005a4d7a72bcd271a76393e02792449b5f393c6d78d110ab602b467b8d0319ae395c67f8dfd1ebd395e1d980d11a220bdc1768cdb046e087c5af4e4f815a36bc6888cd70af633ec0878cdb01a233ec6888cf719ae12a424b8cff07f20f2c1f28405187d043e0418411021d36be0568daf1bfb06fc6754daf80da33dc6818cd7015a37f467f8daf1ebd37f62d687bb19f6157c6ea8d191bfa393c02d8cea9c9f05240a387db070e338c713c44d026537f6019853d0f521eb48b991950ff20de458792bb07ba339c68a8553255537562b992b880ab015494a4daf8ab215742af8d1919f6363e22e917c961f071492e414f80da154c0bc85ad02920bcc252814b029e0f3401185750a6a4ae430886ab161d36060e48d571c0e4a740268e329aa738ac2b98e329763013c1c349378292010c082473f81b20f1a0a7c36f079902b639f80ad1c96053c5d88cee829f1cfc0a780ad1c9600f425b473f815a392c39f893719de352e1d68e3a926f38ec1d480d91c8521d60a4814708be04ca39fc0ad1c96053c6a580251a5e1cfc01e803b01b238ec6f08d971c86038c3d2871d01f6061239fc0ad1c96053c6a5873f004a391c677887500ea24dc71b4d4b8a7a38ea49bc729232a45cc0128d4b1cb61a9471d89370086365c3ba8e570c0e09dc31d4937804a378449b80449a9748ac3fc92ac961f1b5417b82e51ede177c583c193041921d60268e088e7f053c0128e47015a392c697806d0a6e14642a985511c7612dc43a80451c9633bc1d68de10e7e1d8449b473fa456465c2898e4300ea013c0258e3f0e7e36f243ace571bc238ec17282f30076365c142844504c601ec53c44b79bc206ec704414f8292052c43a80230a3e391c25b80ad1c9601b471d814b029221d401180d919de2c1c6978b0f1cae053c5d8c1c11c11053e1b78e3f073e157c1b78e3f1c8e0364677804f006610540a3850510f2365c222877510b625e43ce87a5029e134c27791cd0e621f741c3923f2252057a43cc149020921d625b8e3b015a392c69782f705ca05e41068875075a036467748759c9605e46f08e09037603640ec887510d602642138878961f49a43588e36960f05240a58531241912de0568e4b0292052c25b802302f23784704856103762c1a586c50706ca05ba583ce431a5e38ec568c3a91ebd12de72180ad1c9634bc254849706de38ec1fc8e3f07520f9449883cb01c61e843e083e50752033420f84071ac902b62548149092e052c05684b700462b4472183f91a5e38ec1f2895495a302b4089806d1146391a25bc0ad022601b472388a305ca0bdc0bc820d0a5e01b42a584a9092e0fe42ec41138292052c93e40ad9c8e12dc67780ad036a38ec00780111a5e01b417b82ed15a2390c8e583e507562c341dc8e3f009e044c2b68b071ca638241198d65080a089c5b041138a960bcc25281131ca616b48308c44822710140894b0d896e01b40568ad1036a152c06d859f160f0bdc176814b028e15b4570c23301892b460da90511c6d12de05681b51c8e0f1480240ad815a391a13cc6d50bb502b671d8d2f05ee0bb4056856d0ae2394c70482331c7e09e467780d9078a390c8e583e5073a01ec54a427980b6052c0a383a120de4d4a056ce3b004a01b469782f705ca02b401d804319de08346f082791ca612dc72188a38d66) (q (ReplayFast.packedGroup 6 0x35e46be83950226010c7458dfd1bf10e561ca923e81bf02b40a781e51a120fac2168d791de2351c6be8ee51b5a3a2c71183670106012401381751e361d9c76887150ec6037c6e843eb829e07941f58ea68b4b0524021923687d7053c0f28d09085a3b946a380ad1d160e8408780d11af9079621680ad00da0bdc17282ed0a96079410683eb19ae34442d385a519f608cc3dd810f26ae336a2d3c1130316340c1df900487d70fac05680d105ee10b4176823710de15c49ac88c50b4e06f4538486f87d602b406882f7085a0bb411b814b02920b940f2820d04f205e4036854b0b4a169c9ac886f0046064c02188c5037a013452f807514d61c9c08085fb1b6648546ac48c59a5638ac70a810f1ac121be9ac886f119a06f47158e15082235822d3c42d01a202b417b82ed046e052c0a482e503ca08340bc818b00464d6446b45a582f205240a5836f076a16921f5c14b02920b9417b81e5041a05e4036854b07360fac770836f0ae21696011818b0b3d0fae17282f703ca0834036839b0a9627441f5859f0ae211fe73083a11cb90fae03682e505ee0794106854b031609ee08983d484f3009c0168d3683cb10b417b82ed26ba0fac13c9357085a079421380ad08fe4d6413d447f836a06f49a485a31e260afc706427b80da079413c842d084e10a48c893570b4e169423f86b904f6226c022811288ff0754802427b828e1ae478a889b08fe460c2b7827a8b4b01b42a580ad0292052c77088c51182299401181d50586169466745a78292052c0bc85a71dc223145328023031a010c59a80fb1b5127460e790508b4f1acc24043eb84f2051c214816e84f301b42a5814902961764296852f0a46008c13c86b50b3a166c0e7804507d60af408343eb828e10ac0b7427984f2079405683eb036a169c68a43eb80da09e40a581490a961764296852f004600940f2842d082a02b42dc82f705da274402185a7031a08cc6c480d126b22d7c56b8b3f16ca0fac5bc4d8987360efc1da93571dea1ca43939173239a36246f38e869b133acc77c87d91b113bd603a804f1cc1379e3ba8da893a30b94179827904fe01b40a581490a961764296852f13a2008a6d7ce011bde158c8f04d158386379a13cc27900d9333e252849f08ce00940a48147039e4d640b78133069e016403a872b0efe090c6a181f71c02357c8378ddc93a3041c02241e5885a335c03681e50159026e8e1809a83cb33dc688854b05ee0bb40f28ceb0466087467981cf2682488c68a8cdf088a2de22d3c2e505e63c4c423804305010796688854b19ce3bd46d783dd0bb2169c673854903ee05cc1b38d11199e0bdc176814719d608cc9a4821d0aca4b0c4e8875b0ebe02542fd87eb0efe090c0f281ad04a20ca418292529deb339c2ac857119d64d2467d821d00b64b0c3cc81ae9b5f36bc96181b519e6389e35a859c9b5f15240198761232e0de43ddc39b1b5d10b603685ad0f76389c2164ee19d460e847434ec38056009c6934e278a9649d42eb856d0be6109c377859a9bfb070c961442d80da1eec0a780ad1a8e342474580271de210b46fc85491bfa4ac40268e229bfb0e6c1d087a71d4d10b66848553085a154c93a8ef11bf908e602182389bfb388c213804d0f4e01d4753872701a215ac447c5fb0fce35f23ddc06d029e02b417b82e503e608342a9842d1bfa223c6a38ed1004e1eec753804f1c4e156408980431c4636b40de813b00ea37443938187239a11345d84e278f763a9c0138ec31dda3bc42b3804f0292051c03a8727239a1f6c5d88e271ba13b0e3dd8ea71d863bc4770834f0dd2140c3854ef1837a388a770c04f004e01d4938872b04321dfc1214ec38d4a39b2755c56d0be53a5e379816e911f01b42d6856d111d37f60a7806d1a1237f46814e8f839e33ca6fec56d114510b61cd87a7085a34242b68daf8b361acc681442d873610b41d08ea71d4636062b683d4885b0e6c745856d0b361acc743414f829e10b46c0839b0f4e363c1d683a71d2d363e67d839f19ed3606216814f0736360467f83a3255633ea6c0c14f085a0e6c1d783a725563a7a3fdc7fb075a0ebc74147fb99fe0ea467b442d829e02b421687fb075a34dc7498d79039237ac6b681f724ba47949b147fb885a02b466b8d1119ce07dc0e2925d0ebe1dfc9b18d7919b510b60a780ad05ee0bb43fd8d1119ee0e7c67d8d7919b608dc10f8dfd029605240bc836f0046010c2168cde8ff7052c0a48179015a07241d683a71cfe0dbc01187fb1af30bdc176814b028e2b823fdc0431b3a3a4c17b82ed046e35b410f842d94e2063407d8b3e829f02b46d781c91b02363c7478027029e1fec216855f009e01d4393922b239a1fe45d88eab089a03446bc8e930a7a497c2c34d79a57a1f646b647fb829e36bc0568d811b1e3a3c0e48ec31d561fec39880d11af13b0e05682f705da052c0a383b3046603149ac8b5e9d573b6495e8e869af3009c91f80751af2012c43a8d5a885b009c0e48eaf1cfe4af43fc922b1d55053e6c08d8f085a3a5c6d780ad1d1e009c03685530392053c3dd8ec30ab23854026906b00ea35c439385fb0fdd3b0e29e85ad004e4ae475b855d1d861ca491591730ff20de42c383dd0d12175436a8eb29d87009c755d37100e9053e6c7842d0af63a8c3d3814f1cd13a5e74387bb1cfd10b603685ad1b5e) (ReplayFast.packedGroup 6 0xbdc395820d00da12a424b83f901be02b41768231042e10b49ac929f19aa1c547118e110abe0e8c7af472b81be001c056806d09520bdc0a482ed092e052c0bc803d07f2044c011814f03ca08c410b842d24e24d6238ac56b043635b41ce8d7d037e3d7a216c8c9119a0f941bbc4071ad9085e6958d1d080e086c46641e5819a001a0a7c36f000e02b469d8e7f07ca03341b78e1505ee0bb41188d710436232206fc0070292052c06f8e9f06de053c0bc803d0045053e70c8d3f000e02b417b82e505da083405781f7036e03341188d750436292c03d934481bf386400380ad0292052c06f814f037e06dc75f80af1cca05e401e92232366008c7418da51d961114467821b019a35d20a7cd3f000e02b4036856b00b6052c0a380c51aea020c8f191610ece10448ca8ec70b5a17dc2b681131d7e00f492e80ae81bf0bdc17680cd0461001e17b82ed0296051c06f842d01be001c67f80ad029e06f470c414f842e01b42d680ad029e037c0f287150ada17dc0038cff1d3e013c13c82f705da08c49048e18842f037c0f2800719fe02b40a7871500da0e6c11c935a81ef06f42b591e0800f085c13c8007015a07941bb84170e560f9407b8d3a8e5739fc02784071ada4ddc7084377842e07941bb8d3b074a02b406f937b01b50dde10b800707ba02b40a780df03ca1c5403683e51cfe0e941bb929f0e550dde00383e506ed1cae749905d037a38421bbc2e505ee08340bc8149029625a401180430326367407d8bbc842f001c66b83e519ed001e03680ad029e037c0f287150952125c0038cd706ee339c1fc8cf7042e4a7c2b681790292052c4aa8023031621bc679421799f60e74019814b028e34442028563021e1cac66d87bf0f7a03148b988050432085c1bc437785ee037c176814b028e0ddc216cae101b50dde17282f702fe0834056806d029e037c0f2871523964a7a11cc54b1b01001e0f28007074a0eac73f4007815a07940038d3b270a013c05682791a6e01d4394917306f2142c8f080f7880e4dec68e4007815a053c06f81e50e2a01b425482f705ca125c013800702fe070c216820d07f239fc94f905d1d25001e05681e50952127c24b84a5000e07ec9a4804f004e01d439391cd0471001e00380ad01be053c0f287150952125c1fc80f706ee143e0e78e6086ef052c0a4817906ee294443d80230086064c7b68da086ef06f470a40f7804e02b402780f70f521ebc8b9873100ea06f4708837701fa24dc6c940f78952037c24b83f9000e02b40a781e50e2a01b4027802701ee143c423892d0ed60e147d28e10925b10142038f7109520bdc24f82ed092e12940a5814704664d3a423d223009e1e943988075037a05240a38d93027636e470e9285026638cc22685671761143e02780270a1e06f4706472b880a107a287c14b029239740bc807514a221ec394802322e6010c0c983771b32040453b40f7809e06d40e78e0d0fda15ac8358d68800f009c05680df00da053c0f287150a9612a424b81f303ee001c39487270e5645cc8e687c10a1e0fe494f8847036a073c730804f01ed211e4238043125a107c2028e611cfe36849a087751d6524b6749892d1cea1dd49a08ef88a1f12a424f8497094a07ec11cc04f269237743f6856b20d6357a07bd05d06d245cc0f980270952125c1fc929f1d260de428785471df208e46d9809301ed001e0f29373015a009c0f28075037a38541b48949083e1ef48e683850ac6001a4a4c369080a001e05681f703e6053c06f81e50e2a01b4254849707f24a7c7498007125b380473a92231b65001e013809301fa03d41bb879d1292001a38ac4a90292125c0a58d471a123afc7538027074a0da40278a6b15ae07dc6fc817907f20f2c745892d1262024c01180431b5a03dc3948ef100e903de8b9871501ee0dda56bcd471a123afc7538a6b074a12a40a4849702962b5c6fc817907f20f2c58289310046010c0c98dad01f62ea256bca6b009e0e9401381c300ea4ac4394850b0e6a16ac6be906b1c4529ae1f28e8a885b0eac2168dfc94bf3a1c1d58eba8b4f051c0b743eb841a176a0f2c0df07d607942b8836f0952125c52f83f90b4e0ee46814a5f87d633ac06f80ad05ee0bb41198d11043a33fc66b84a9092e0fe467b83e516c921be2a582f3094a16b462285350d5e1a8c30843eb80da07942a580ad07d606d40de8e0d209238721f5c0ad01be07942b8836f0952125c1f58d2b009a21bc1fc827900ea1c9c2fd8f1b1a9e4e1c2d349d180ea47cc78d486f87d6037c69f83ab1a6d0fae0f2926d07d51eee70c83ab1c2118a676383ab1d25169e036854b05ee0524172814b0b5a17642cf820d031605e401143eb815a037c0f2857100da152c1b784a905ee0524172849705e612940a583f907d616b42ec85d5041a05e4011853503163114314869b0c210fae01383eb009a01d439385fb1e36498476c43eb87d6052c0a4836f02f2008c02185139b2604ec6dc921d1c390fae01383eb1c3238446ee92c3085b45b428943eb804e013403a87290e4e46542fd8f1b1c024b0c74943959c3238446ee83e503ee2c120f2c0df029e02b46a38d091d7e388c745804d037a009c1f283ab00ea1ca439391730bf60de428587e7035e49f46be40df829e02b421681e51a8e3b9468483eb01be388c0de804d1e361d9c3b691952456))))) (q (q (q (ReplayFast.packedGroup 6 0x36146be8d6123ce35b26eccdd90e4e48ac2fd87f91c1a1fbc90a8ee49c1b388c71592bd1c21169670683ad1b8a169409d8d9c9cd335f41d68d6c9cc3019406d4e0d9ba2169409d8dac9bb301d491f87309b8337647258d2f000e01946b28e09008e12dc6a5906f1b82394a6ecc00705da019417b8231096e37049ac8a709b830bb4003806505ee08c46fe87bd8b5a15d42fb44b79bfa37043de8dc1096e06d42198cef1a1221e40e28ce69b8306d46e08879096e10cc6ec8e0d0ade06d46db4e37918a3822706c1b51b8221e425b84331bb22c3470682ed093e15b43768e371b8206d443c84b7086637642b885a306ca1c2c28483c89c6f37040da8879096e10cc35a8dd89c1b06d46db81b51b8221e425b84331bb338340de8e3690f3010443c4dc1896e36626dbc54b1c4d36669a48e091bc206e46774d698cee0aba53bc719254921e62a9820b033d12de25b805f00d912de25b803b10f11cae03c806c896f36dc25b81b514ee376406c83c50102017403080d30e5636647328d691c1a39846998e5d073a4a646e04dd9896e39a26dbcdb7096e39b26dbc4b71c6e06fc7064d8d818e001a66ac227082221be7e489e0896f06d417b82ed096e01b402e806100be08c46dc8dbd1ab637240df81b7043637446db886f244646cc6eb8d8d1bb210446e28b69888a2da261fc41100a92f8e1e2846695c30b3436a8284896f12dc53bc0090072001a528c1050509169e0a4814b0a5a14bc01144b78b4e036408681b5093e0bb417984a500da017403084b70a96294453b83c50d7241c4157847123760b2a53bc10d093e12942348e1d036e02d2528c86f0a96018402e8a5100f241c2036c0d901a601b2528c49f021a129423882ed05ee08c47218d651c7e38247298e5b15c2089c2298b6a896f335425b8e4a8b4f03640da85530342169c0cf49fd8ae617da2d3c20b000e09d40da85a700f22f8a2d3c00700f21cac003806100ba169a395c4a9092e0fe4003805d00c2390c6b28d2f1c7638fc2038c3e8b4f0bb417b8231000e011c53b85a709d629422d3c10d093e12940a385a705620afc24084690e5627f2738c2250fcd395e3cc91c89c0b035c0034dfd9ce23b54586c1471619379e2a4803723e2472261fc3e5073a01e461f4db3844e159420590009b5306e41d785612485369606080069b13137c0b14d8180ca4d5a6acc3a51c0934fe41883789a6f14e40e085849a4f1fec9af8e829a3b390c7638f1b1c31345626083130da5343672184051c7d047e08f86571bb533ce3b28cd7a2560d52667ce4b074e38fa622c3ad1d0d271e54b8a650162271a5d4cd7d074635c259acad315c3102c2038eae95af13043694ad38952127c24b84a51aea46642028d7094a3294470a81bf1d4d29de6be81bf1ac129465288ebf080e29da528c1bf14a2386253bc3951b5a29ae07e8b6894a30e8c7d047bd94a21ef47044a51837a0704725494582aa24b63a8882d0da5233e26f92cd224a46fa423ce571a8d1ef60e48e22886733bc4238cdb05ca0bdc3de821301a2335c68681fd0952125c21947bd925a001c4238cdb00ca018c66b8cef0012233c4a281f70f7a3a3c67348cf8a9633ac67782f705da06d4679886f1a2208cc10e88cf138715bc351859c90df005c00c856d10dd25164968007108e336c6758cef008e2524688856d1289252610e927b1e3506762a5801700320bcc252856d033925162d680c10bed24b6003884719b6019467d8ceb0ad6335c6778d09037e24b467f83a31ebe33da496c84726cd233e6718ceb19f6127c17682f3094a3464157847108a60a445a548c98b3615c424f84a507221a6c359846a918f270c0588a52911b0f7c3c647bd83e61ef2436c0ab01b5211e68180ab01b6051c282816f06ca33ca3dfc54b0b3d1ef60fb931319cd1ea633184668e6305240148ec3246e348238ac0370a921c54961472b9d0e3b441cf8ea2800f01b406c80068e2b45b41bc442d87460ea473f41e59a8e07dc6fc414f8202061206fc42d1a6d01b60f2806c815b12a424f8497094a34ec0fb81fa80db0bdc39580df015a01b417682310e2a053c9ac821707260e545878761232e038c9a843959afa086c71143939bba086c6af42178b5a49620a7c71505da0bdc11882e50e5608340a7888d0132472c463414f81be02b438a82ed05ee08c410b82e50e56083400384a90292125c0a583f9072a053c1cd80230726335439881f71bd60ea46fc473180f6292a1c9c4a9093e125c2528393231e1ea21cac0df015a1c5417682f70462085c172872b041a001c2548149093e125c252814b07f2053c011873119aa0e541de87a98f5238521caccd50952127c24b84a5231e0e543d4c1b703f51cc603e807b14c91c5617682f70462085c39580df000e02b469d8d2b1a3a349c0db821b06de05240a583930226008c8c5807f10d90e4e254849707f201f403d8a6914ca105c53342178e56037c00380ad05ee0524176814b042e079411883931a56347469381b7080e086c53488cb00f6008a1c9c2ed05ee079411884a9042e0b94395820d01be001c05684970e620fe438a83e50f520e4c0fb807d16090e4e6ee83931abe15ac203808304364a523d4c1490296008c9a5894503ee101c6af4731873a1c566f58d6d1c2207dc203821b15a5085e0f28216885b07dc6f5421785ca) (ReplayFast.packedGroup 6 0x8a0fdc0690096388c25b804d1d1600b403a8729232a45cc2a4817306f6061401f80ff1b5905ce7458549005a12dc0a580751bce1ca40f99173247202a2025c06900d637f40fd804b02e601a46fe8377040621d4034804b06ee12dc708848d009a01d471d93590eb9080e6fe8731012212dc0a58009008e0194054820b1bd601d46698e11040635b21bbc04b02e601a425b8dfd05ee0bb40a583770012011c03282310fde0fd43de80a903e6082c03a8de71bc20e4c3ae47ef9c861fbc70c4377809605cc0348dfd06ee21d64638e19009a21d2463c2f705da1ef4065823090eb158443a47ef9aea08943f74875896e37f417b82ed0f7a41ac11843778a7a012c0b9836f00d201ac25b82f705da08cc1bb8e091c86394c02688750082076472383b31af234bc53248759bfa0fd425b81490296008c054817903e6379c6f04377891a4d641bb804900ea1d76393922b0bf61fe42008e0c86ef35841bb804d102d123603580ab06ee032c2ad8e19009a349a1bbc4a9093e125c252919901963b1a025c377001212340b984b70eba01d4026804b1b7221d470e475d80d20ddc020803f001e12340b984b724561fe43ae88c7009a36a2463d22b0ff21ca48b9836f096e37f47088e0d1b2616b42ba8775055a38bc2ae85511c66181c29a475d9bd63774362c53d0d8715842c24377891a05cc1b78069096e37f40a4814b06ee0f7436186c500ea1ca439391730bf6231c8e28deb1c2205e43f7802300ca35b2362c1490296011c026802302f23772361c069091a0ddc25b86c307ba12dc394922b22e61fe48e292931c210dde0b9848d00d212dc0a580a903e60ddc3ea876124561b0e03a804d009203246b043779bfa052c054820b096e37846ee804d0ac201d4393922b0bf61fe43f78401055a0dda246c06900d637f40fdc025005a00ac01481fa86ef35b410c8d8083f737ac6ce855310f2082c0d1827503b905ce03484b71bfa05cc012802d0052492c6ce85530416068c13a8e5c82e707ec24684b71bfa0ddc02780750e5245cc0b983dd14ce1cc20b9c4b7009e01d4394919522e637f4048814b015207cc10587d502e637aa1bbc4b71bfa052c74f83f5019602a46b881f3041601246f780750eba1f520fdc48d096e07ec3948075009e01240648d7083f7024425b8dfd0952127c24b84a5029645cc8ca8377238a0f7405481f304161f540b981fa86ef12dc73f855f23c203241bb448d808200fc04884b7091a1ca49b98074891b12dc925919522e612dc29e837b02e636840a78dee82e714f41b384b7009e157c03a91e10e4e48ac8e687f9070e123436186c519a205cc3f548c787ba0fd472191c51c7523160f980a8891b13542af853d208e0de41e9848c8e630fd47414589841602a206fc04d001200948354069896e001c02380df00d2231c2c48d2b004e01d491587f91c19162625b806901be231c2c482790ac2001c02384b700ea1c9c91585fb0ff21004398821d055a38ea398ced9161a39d22c4c007008e392c6a38e231dca009c4e8406980d203446fe85ad000e01a403180df096e23146d285891d4e388c6e887e513fa3bb22c4c0df00d223140038047001212dc2c4876d24561cc403a4589896e037c0348da51bfa16b4003806324e227f42c48e151b9248d475b4589800e01a403180470b11292e6de87db1cb523166ac8ebf074e3a7a2c4c4b7118a009c2c48a531c4637443f28eec8b1315641d38e4f00ea1c9c91591cd0ff216242c286870a76292c6dc8dcd1042376a525c7db1c0e3c0473d8277265d23166a38d251a56355c1d387e48e63009c3988d32908f3e443b7406981be12dc0348ea71c7e35c469d8847247e1c9c2fd9380905f292c0f2c2f3094a1b5430840699bfa07942a980df14ae09e4035800700d2157c1d38047096e051c03a87270bf647341c3844d118a20bc6b04a6f9b1615cc52548c5874e157c0038047096e01d439391cd070e113491587f90bf61ca48b982ed05ee08c40358069028e1f644628e09105f20bc3b748c5896e0e9c6fe9221118a16b42fb8d53257638bc36a85d51c220f74533c53d06f1295e0038047096e392c6a38d7d004e294c03a87270bf6388c2b587e6949716b437485f483cb0bdc176823103ca01ac0ec48c794a63a9c423c3ad1cfd079676191f501be12dc0a381e514ae211c52980ad1ae2231c5254a53874e4e0a423c4b701be3b0c0f28a570952127c03580db23ea001c0238497094a01d439391cd14a6299c4238ab703f5299e5258a650856109c1878a6f2592299a423cec314ae47d40038047028e211c94e81f7118e35f255bcd5f0fb23802529cec314a636bc0fb884694af333c71f8d651c96394c2ad85a5882247820f2c0df1d8647d40038047096e37f42d681e5199e392c71d80750a7a1ca48b983790bee0f7428c927483cb037c25b91f5028e211c52b89cb03ee2adc6af40df80d6001c2d281d905da019417b8231008e12dc6fe87bd01be388c6ee8e091a56079470840df800e011c06f8e531dca38046a78e9303cb0eb494e40df9d8647d400380470aca1db491580751cd2089c5258d4b01be0eb40f24d4b9a96392a2b2c5651e3606bc697c2271ac91696176800700ca0bdc1188067008e002403584b71bfa37040ee87bd0b4a394c71d8e091aca392c69783ad20dd169625b85a51bb2)) (q (ReplayFast.packedGroup 6 0xbdc1189359117e230c17980750e521c9c2fd8739023615946958d611b7202cc35a82a51685046e254849f092e12946a78e2b2332046c6eb40f79bfa012c034822504f203dc053854b096e39fc1bb80070032005c02380750e521c9c8b985fb1c2a3c6c75785ad0ada17cc29a85f7030e08642ea8203035d0dde25b8dfd02960fd406580a91ae2082c024848d1bdd089607b822506ee37f4025850b0a1e21e2285c22501ee385402680a706ee37f402584b71bde00ac03a87270bf63c6c75785ad0ada1692246c02b00ea1ca48b9814b1bce12348de422586ee0324112804d00923582112c2ed06de01a417b8231014e052c0a4850b004605e42d38377009615c425b85f70449142e1bb804b1bfa01a405384b705ee0bb40a5804700ca08c420f9359044a21e410581cf01520f7472e802d00ea1ca439391730bf6209c01683790a16151c0d78e2e883f15c493842258b12107c7418d1d005a08922c4c14b1c023a4c0158de700ea07cc39480a922e6476220fc14b0b1207cc05483dd0cb63c6c3b4876d0f8248ac20f8075081600b46b6465b9bba38440159147237916264a48ddd1bce38421bbc06b000e398425b80a701ee001c8e58047002e00646fe804b0a9634ec01380750e4e17ec70a8f1b1d5e16b42b6858881ef012c07b802700520ddc7618d21244634ca1bbcdfd00d203dc13c802b005a029c25b8377015e03246b684211bb916262f985d5030e14d21bbcdfd00d203dc01680a7096e052c10580a90e62384421080c91ad909e6015802d029609e46f583f50b1103de0278069096e37f40a580f70cb60ddc1fa80cb015207cc10580750e4e473455b8de71ada1f6474943778cb603dc05384b70192144c1bf91e115a62cd41bb8e188cb7012c2b68dfd0b5a03dc2d2c2f705da17dc1c9c0c90461079600c91fc830f1ba40f240f7800e37f402580f7030e018c2b685ad009e12dc03a8727239a17ec2fb85f304324ad46dc87db0dd238ca0c3c56d0b5a471a059c083016503de0c3804f096e01d439385fb014e012c1c9804f00ea1c9c2fd80f70b4a101478d8e19077e38722d2c04f00ea1c9c8e680070a260e1c03185fb1c564a846eb45138ac615ac7154187809e12dc03a87270bf6001c025806b1bfa061c28980db00c6347482f91cd0bf6013c7158dd70ad6211a289cdfd0096001c0c3804f096e01d439385fb014e03441c9c37f1c6e4d6495a40f781ee47842b18e2a830f005c00c854b0b5a15b429a859b0be60bcc252865b23f61842053c5131c8601a40538e3f0726012c25b8e3b005a061c2b785a50225061e71d802d0a26029c71f8393096e061c704856b0d464ae46fe475d86f245b48e446a39ca634348f04187896e029c71f804f0726144c7218e3b005a169472d85670292051c70487e51b7a061c226838702621ebc14492a30edd169672d8567009e01d48f08727080e47346b280631495144e0258513077e391a289cdfd009638ec01680a71c7e0e4c02784b70a260fd400380750e4e391c8e6819d1ca61f640688d648a274db47234393874238ea053c0a700ce36f40348149027604146cb40a786de01a402585711bfa05240a58023014e0e4c723448d87ba23121c9ce0905da0bcc8d4921d0772396c1578dbd052223f2053c54b07360f547234069809637f40348e3b014e0e841d58e3f1c86391c2b888a2814f01a41c98e3f0012001c012804b096e37f470480a71ca644c40648d64814f15c40048007001e00442a585ad014d0e4e004800700d2003c0088dfd0096152c25b804f091a38247298d790fe235920fdc0c9000d01a60fd80690012001c00780111bfa012c2a584b7091a00247088e15074200947158d790ac616946b041fb80d2002402584b71bfa01340fd8ee1072635e49ac85130e4e17ec78d81af0ad63aba289c02500e90e4e0048007001e00442a5848c83f701a40048007001e00446fe804b0a9601ac25b81fb02e60e4c246c5ad0ada029e29a80a7257207921c9c025001235e41bb8d711aea3d9c6c24377809a01d439385fb239a3c6c68e87ed1d5d05ce00480070082152c1fa83bf02e507ee00480070082152c035839b01be0fd40b9d00503aa1ae444d85230142176206fc0df07420eac74f40dfa6d639fa034c009000e012c0358dfd02e6037c9308571007e00240348a5f009a010401284b71bfa01d4394872722e617ec78d81fb06f237d476c83dd1bce07cc94f41fb808212dc6fe850b0a9206bc7008219001e00442a585ad0a6a20bc053c5d5014e175a034c0691b39068e004918e82e7012c0048007007e144a06fc5710012001c020854b0292127c2528147076a468c3df859b03aa1a8c15d86b9026211aa034cefd1d0d012e0358dfd00d2012c6a580df074e0ebc1d687fb188a1cc473f8173001200fc8304173896e37f40a580a91c22032c0f9820b0ac235b46f587e700561e643ea40df809601a474583ab01ae3afa025c4b70096392c745802d1c4607ec75381730ad6013403a80df111e1c9a0b9c04b1c4601340348e8b005a01ac25b8dfd02e601d46fc87290aa621e410581a322e6077413a82771b5a1dd477441fb8096388c02680691c963a2c01684b71bfa052c0fd800900ca05cc6be80751bf21ca4393820b22e617ec05491e304070f747d241fb86de012c0348149029607ec6fc81790082) (ReplayFast.packedGroup 6 0x29b60a48255226d297e260831314be0552534c46108f5297e8a8871294af1a244664a538c6a0a02525d12b02b927f61948cd705352786895816293a316b410749c78a324a424cec119028124d617882e305ee0372499c2f105c609fa47ec2570c21233653b8564919709fc1408043033d22b645588ad0a6923264ce89a10a69231e331924c918b095401148c3863644dc8a582570a691f0633a87c083e30f5c1ec81f081bb452c06e82fc91470c9c45148c18ee60d6245fc18903b1228e1928b4c9137147428c8680911f095c142487585fa452c0f585348fdb0c6c3f6484799ae46fa417c01b026d182e3058534904f0f441e3806122f91fee0f3831b004a44ec10647f1811207c23f7c19304211fb610787e784da0bf23f2c4e906961bb23edc5f10a691f0633785348f7f07ac2db47bd864a450a3ddc72506a91ebe2f785b68eeb0d0c17e475d89420fda3a1c18f03bd19a632f82a6842b0bc410a465f8cbe19a429a473984960a0239ac18903bd037e35480de80af0e8c02b473180a636ca395c5611a6d1ca6183933c8d7306fc7ce46a38ab61cea053c53b014d0fb620c83ec82bf13640af46a189be4b6a330c30b22b9196e18d92e88c53014c8f1443786da10da23fc30f08fd100626f8400872b0cc41ca42038626080a2d3c0372379169602d92b48b1315549a0430d89720c322b2c0350ee9144e0df922082730dbc09c450f8822158c10f90628a17434c34490d0893f0744960448d866e44a489184df08020584320810d08d511fe25f933e886712fc1aa8773267d10b625a841f861613c48b8933888030cdc37243f5862613043a4912d02aa4b9c38943b5897203f41898154872b135c968438989a213c21bbc4cd103d0bce6a28d430955042e08581608537136408b8160853302ac0b1427b89e21d0c3724279868208c211cc2f105c206241074225860e4b52101c4c102ad072e330927683470d2c499419d85360b5414c4187809a10020b9c56f0d4216820a7c05f2335047e08b8119140d046e22e867e822716b407bc5750be5037e36a80ad8a061c0a053c55d0d12161a02bc05b2075012e92a81ae804b015c02580251a05015e02b805d1b19015e012805700da018406c80699d463a1c1ce8eba80af009425b806d05ee127c17684a5028e018403c805f00ee08c42348a6523d236f46dc821b1ab500e62a480de804b00e4012806100d900fe05285d48073012c25b8039004a33dc1dc8d0919de0e6c675856103960ab466d87f300ca17ec01f85751b0245f410c845f035e015c671403f80ca35e201cc04b086603240258dfd004a00e468480a719fe48746718cef06de0bdc17682f319b608e468882370816087c09c8d19055e046c6754039809610cc01c80d70ff500e60258433004a37f401c8d090192068c66d843301ae33fc677836f05ee0524176814b19d608c410d88c100460674688840b16b900e6025843319ee33bc25b8ceb0192072c66d4025809603dc21980d701ee012c05680390866363c67b853d19f6157c25b8cff208e1fd43f991cd00d246548b9853d004a00fc020837b19be053c6734069809610cc089804700d20e12089c11300d3101c03440f781ee01b2089c149029624d449c802281ef036401c80ad096e0bdc176814700ba08c40898e9f1ae210b407b4113896e02b401c80d902260bb417b805d0462127c254805f1bfa125c252811f1aea35846ad83a31ece1f945379198823f12dc056803901b20bb417b805d0462051c07b839f07463a0a089c2ed05ee017411881471c7e390c6b283a301ef01dc4e340398072012c68480d900723a9c0258d091c9612dc17b82ed1d7e01b402e80f7175208c41ca840700ee29a2056c72b015903de02e8e23084235f206fc0370eb902b601c83cb0096029e06b843280d3032466d4039809600e41e28cef077e37f425b80690b5a15b48e3804b078a032421940399bfa08e46fe854b009612dc17b849f05da0bcc2528233015a00e4004804701be017402f935900ee1efc2d1856f0d721bb41538471014d037e02584b71bfa052c2198d1119d63c6c67b80690ece0fd48ca80a903e6082c67380b3806e15248e44039896e012c6fe854b015a001c059803902e601a2059cdfd0a9609ea056c2f705da08cc17984a519de38fc7298e090a2602b40038d79007235942d381130822089c2cf859b1196233483240ad9c7e016c729814700ba017c6b285651b7a1044113876d20aa2782053c147138a29cc536811f14c101a667d8cff1a2233dc675839d1ecd012e6fe804b016603dc770839b047202cc07b8ee1015a029c0c3821d00d102b670a83a11c2101a605980f701be02cc07b8dfd009601a40538187096e09e410183a11c2a013478d87670e6a0e6c9b680d101ae0f746b886b31a7616ac2d180ad039e11fa101ce7f009e384495a876d0f5a144c0688e7f009e0e6c6b68411071211348d641879d5e0e8474940f7809602cc07b800700ce37f42a585710736232207bc0c91bfa012c17b82ed0462107c059839b009647b41b780a726b20bb417b823101660e6c17980d70f76297c3148139055e03dc1d58d6d1b8a3a6c205811b85222d1a07bcb0d1cc902ce05380691bfa012c2a584b705ee0524176814b044a09e407b836f0ae20ed482782310b361ef49ac88c10046011c03380d705da))) (q (q (ReplayFast.packedGroup 6 0x3f40a0426f863609ba81dc31d26621b7213dc4d104f53cce81f907703723cb26b6cd6d1e6606fc7904f339ada3cca804c4c707ed40163558284a003400479381b71e3940060e181bd205d3f261998f5e9f6705e40ea4fa58146008a7d0c553256d21d618d88749f3b10e4336846a96872d0c8644f978e92055a7c8d0f522160e9c7a44f71868a1bb27b6c31b25ad3ace1a2866f1d651d4e3a981609ebf134c990816093c30ca44f047e78f821bb2138c2710fcd1dc636482530ee13cbe8398f290382427278fc4b309623072462d14b118a0bf278bc21f0436424a78ac22721693c0629285190c69353e0bc817d1a9d1c4618387109a9f14cc2908d4e9dfb089418391429df313cc3a981629deb0a043038a538eea294a75fd00f1e5a04ec7ec482f8f1e13d2009c013105d2d36891912903ce0d045a64639a61e18e41fd4ad786261d24896820315ae024475f4dc5822e371414d4e378c3e38da778c54b22bd3ba62aa863699533ba46548bcc9dd318747744eed85760b2413c4cdb8582336a305d13f0c1612aa12fc60d04bd057608a815c85af0d0416b4181958606045954ee98c362f02772c3070da53b662bb91da8f0f03fc98f42979a1219243ab8787049a0a5a6d4c3371b524bca76ad15f0b5a17d2700ccbf1c022caa768c8c10cc13b2e18f82fc9d8f154c2ea4e37861638dc7294ec38c9a1a2a654c61f19513afe2dc82109c7f0c2c07d8e3f0cc1183e307843b04bd08b619d831704593ade1958e9a9c0f0cdc7034eb384b60a9a373c32b0dcd10f621e86109bd70d1c294852f0be637aa757c5290a5e17ca753d12922462d32751c3011d151a5634a81dc9d3f394c8a8830c9d3736143304e9382f2075a697cd2f198138de0808e369a5f34bc5c445f58a3217d2747c7490cc13a2e19583549d0f0c941958c089cff045c0a04ce3868a338a134c1010c3e09a273dc5710a69364e1a18d929ceb09e411a8e6d85e24c2a090c05b02421692686c59903b91d661a082b71a1a1d6441a8401262a19042f0931c9a1b0adc19b84df1b120584055810d1a1a09e20aec32f22520574734c0ab04613436178920e845f34343a54089845e022272ece5d1cb539961068e618aa600f40d042d7a252448c66782f1169908b60f38e4710661d545a6413d81f604f2115c22d05ae08aa72ec751105a451272dc4c10cc1394e18584bb020205522dac4c1020216d2727c79319f5391e18984c10e9244b47234b4d866e2d32725c7470cc1391e101914f0da5390e3a481549c7f1d2c132c78104c938ee2a686369c6f45941344e3390560d6c3304e2f8426083c020c041206538ae0e281c31e6506a60d4879084030c0c10047db8bde1f6a711c31d1b661b726edd1c11bb5387618e801126623866140804304fd385626f833702c1362619b8d889c23376c01e827c9c1b0e6c2d34e098a4a1672703c35522563422700c5c318f537e62a7854d050537d62f08df3815608d26f7c52b0a461a0241bc5510bad1b9e41b86e69bd705ec1194de7a41e018c11a4de189ca1bb26eed315066e137c89341c7838e3ca26edc27d0eea067a6ecd153033d375e2a985d69acb1b348f745b38a46175a0f0d1231aca1b041979129224636242d980ab0f12078411b4dd18252048c01145b38662137c200828f02c1022604485b29b9b18543f54dc98c9a4b3a1abc30306ad37163ab8d0d88ca05024a8c3431a19253e4a78951004537063ba926704f936f60f883fc999f137c19b91292246333a3bac27d0aaa0a0226cc2530ee9042e26c810a9b731fd42c14db384fe154c4654daf83e20bf26d6cfb303fe3e5a6d4c8350eb20a6a0d4d1230801069e0d481a72609369627381669b4319941544d9da2661c4a225c4bb01fa112a6cbc465027d34de07e8d369b27139c09681669b1f0cb419a8c089b1b0d6c41a4d8b89d244fa6a1c56d1a8536163b983548e831d040a24d538976354a6c0c601119935e66bc904120f23cba6bccd790382071c8124d7d89760c146a9c0fd02a909be178826f041d1fb6363831b0fda083c24b82770db909b618d826d1aa535e678b81bb1e3d35d607e931e9ae3149c29685f29adb07240de907c9acb178498a4d61862644d26afc4390cba18ac47e410b8862042a6adc7e50d3e1c3231fc33709be18fc98a4d59873e3d0268cc3371a31355e12982a4966b0c4c2608b349aa7081c17e4d4f8c6a09fa6a5c05f0261351e8eb859d1a8715bc3764d3b85e2083269bc313226a1d44969443f887e12aa699c33525e534be2f48c94827b0c4c09e91349a5720ac1ad83b49a4f094c692c665054d3486677805f026d34660f3823122ae02ac2f08d191b11347607982849a33449498a48c38692230a688c347226d3436335812d05510a5e08a82969a13137c8df4655897a0f9c36946518ca2195467fc7eb1be519a61298ab70cd133ee192835499ef07ac1074cef84aa039c13e4ceb85e20a12673c3070da1338e33b86ec8cd3094c89c83410d9a19a210ac31b042a09f266fc1890421230e2f885ef1185336e318818f0505334e208896699a31b5414044db89b64b6241bc7bb106d333e200900902c1311624884a107fd2ea60be88c4969b4c549888d8896870fa485d4b358da645441014b0d891e4bea569c6cd03d60bf255bc31b032a18c413f4a778af60772537c24b0f11) (ReplayFast.packedGroup 6 0x1b1c73846c3a48a161c4108561036a14f43618d170b06341c36586c90d0e1a2468d876d073e33f46cfc57708ba19ea3b6c1b505591b0e2c38a77248a1ac4683458794ee49ec4108d9f0bf61fcc2c383a724cd161e6cf85fb0fe620840da85870ac23a241d682ac8b0f29dc3588d9f0bf61fcc41081b52442161c36183af075a3a122c3ca770d62367c2fd87f30eda48ac3b39173009a20842b086cd0d8e161c1cd83b31c823a048f7872b005a299c69e8ead07ba154c10585dc8b0f48840da919b075a161c3439224a33748840da86c70d923a0474c85830d0e1a2474e850302360adc3834d9f809a20840da8d9f07360eb41d38e3d1e363a049348e949dd33b24750926f1aed1ac636586c704ee1ac47744d9f94ee49ec0da8a771042396493387f9245649dc02681b514ee208472c87f924561fcc8e68f1b0a2615849188289030e086474a8d6f248648d46e38063249a3a0483f844d233601d40148d9ea4873a5436686c924863a72933d221036a1b0a72cc561009a38f493d8e5924ce00b4959527b8d961b1c13b86ab1dd1499e29d85848c7b09dc31e52278b0a4aa48f84e7184ee3ba2410d267244e29dc0e792451a1638940268e4d036a1b3417c82ef0d923a340168821046235fc2fe85591ce120860688820a4cf489c53b81cf248a342c712804d1c9a06d49335277805a47c2410d22714ee073c9228d0b1c4a013472681b51042499e7738f1b0eda48ac03a802d1d19208653b81cf248a3b0491392671c4a06d4210882100ca15d4937917d07a211cc93ac3650d0520860e78e4d248a06d4754927524c2208293ac1cf1c9a49140da857310432084777526d851211ba410cea90ad6342c760804d0d923a341e5802d23e220843938c5f0bf64734918865720fd10867128e4d0d9a0be417786c9046235fc2fe84210aea3aa2913ca77039e491409ccd0b1c4a393417c82ef07363a3491383ab1d823b4c93482331dce087471282ef05ea1d8c09c8dd3055e3bbc1488b4ea4d31b3417c82ef0d9215d493782310bf9499e53b81cf24c71adc76952618d961b2433d867d089a0a248d7525f8a123af28d7d1af20fd39ee36686cb06de39ea92ec0d11a012d7e36684a705f6127424a8e9d1d020dbc76c4a779cbe49140ee924519ea29dc73183a11c1e0be417781790a9e38e492e85910ada08cc73b821d16bd497671c8e0f0d9a0be436582ef0a6a497411993651ced49763648d7094ef1b34365817906de29dc737854f1cf529de9228a76a4b30fa41bc52558d9a1b2407b468588ba1a126e1c2911b85493e6838ea507423a22923ce8907523af2922d24f248a07349238e63073e397a923d24f248a07340da80d90d9a0be417786c901a603341189259248e495292cc3a91ccd49567098d391d0a35bc74a80830e61494e92983a307523a02929cea1073e3a12927c1cd03a239ba926c6cd0d92491a925c40b168d49160e681d11cde03340e692451c7217ec70785131ad5491e2ba85fca48b1fcc0e681d1036a1b1473752438ae617f291fc2190bf91b1670786c51cbd48e677992bd1d2148de2af85611c2d35ee7108e490a2635ea913cea91d1a0e8468552218a7a14ec74c4d3f87c6150c69f84228f3315ac0db86290f3202ca90ac1bf00b6012a908c1f92391483e02981bf0436012a906c53d073e4842904c56d0b3d012e2b0804aa3fb0e241f78cfa845f03f41178d52a38f0cac25991c6a36f0ca426991b691871b2446147e786821f9a8fcc0fd1ac247d68b88376a3e700b42a1837aa3a715248e9404184ee01023b4c6290b561cdc3b451ef804e47ba8f8c04d23df06f403a507f8ad647e2400c3e90066200494b504da48e44720c0c18117913cd679a904d037241fa8f4c0d307f5474e8e9837ca3cf029410851e5a652054a2bfc115065e3d7a1d8c57f00e60ec28f1cd6124c605828f0c66124c60a6a8edc4d1060e0cac8ecd1c509e5471e1838389238b1eec3f451c38c5e424a8dec355105e1e5a2dbc5c70b6d46ee1808354a35b133427851a9861a188498351a3866a09ea693c2b51a4d2c061828b008f5f07bc3d744db866a136a21ec30b2671097612e843c85cb0bdc01285b905ca084a8c8c02b015d06c602d81b08f8b135c3e2518386364bb2410c05b1041453e83b81c121654006182914e9e6740047994a83a37e2a0a077c0ef08cd41e6268907909e10e5e22f83969f630cac193832516a53e4682e8f911e2f3cec1d48f549e2b3c547d58fc5043a3ec278acf171e2a41da8b6c30f02ad45860cc8556a2bb134426989ce96030c3c580514f9b0a055a8a3c4d109a6133451c513ba1463cac1d090a6a26b1d241da5131a2a24c22895c3290535449e3a4820301220c6c10982f107e944861fa820305e2448240cc329103143463ef84f2872f019c1cb47538ea613ca827d04f213542d60ca8556a0bf417479d905f1ea9411e8238f55037e3c9a849c31d0db920d69708834a0f34be43ee40eb81d60412831c17920c541c60e08e0aa0d741ac71c4b0186262c02837c3ad21c113660a384d888670c3c219506b99ea07247374f2f87ea1f7a6b6cd6d1e5d41961828156a0bb417487683a121fd418e0bd820ea0c3417479d905f873e3d0a82ec3a7075a436a82ac5530bb941462dc8024a09f3cc40e490caa09315342a7827ea08f06f40e49090a083)) (q (ReplayFast.packedGroup 6 0x21042a985370ace037c0018ee30b021fcc8e687d901a2360a001c10f0172155442085370ace0da406f85a900063a3474c85810c021fd43d181751c25000e08780b91082190420a837f01be039c24e86c70d92128c00184710a0602b435b847518b6316454f8c4b18a61b8425c84ed0fbe44b41868bad033248a483548418d0e02b636386c90159000e2aa85370172043c06f80e70d8e1b2400185030e061d8e35b8e6e800716a42b383690d8e1b242c087f3239a000c3f586010ec6193c62d8acb0782345c0e08e308ec7313c5d883c11a2d000e2b385810fea45cc001898f135625044d8837b08ee47e44cd40b98ace1904087837f06d2037c24e84a31da63a24233853d0172154c2aa8ed71dba16a430086890b021fd43d181751c4102e629e80df01ce1b3425386cb093a125436386c9094605e429a87631dae21e42ea82f307ba00cc1bc89b9132645cc32380b88ec716a442089b91326191c3278cfe821f10542a7810f077e109c21587630b1a1a6c76f8a610d4e3b72530c6c90d9a17cc76d8e8902f21b2c29a86bd0d8e26d44dc897f119225544b484b90dc2110427683d308051d8e08786c908561a16363870288df37343ce41738d961b1c31a410f81a2035c073854f24120bbc17c823701be043c6988d511a3e087c2088b5c821f039c2a7920905de0be411b817301be1b3425386cb05ce127424a84a302f211bc1098fcf002214d42ac810f1caa466474a8ffb1de511be01380e70a9e482417782f9046e037c36684a7093a125436384a310de167c6eb83dd0ab207cc0878e551c5a46640de8768821f043c7058d670106089c61f410f821e358c0de821d14c905ce06c8172871f0be4173838e82e7039c0b985a3077e341a0b9c6b31a0d04e62c6853481bf037c0b98139249e1a14237876290df1b3436385d48ec71d8c1d283a11d091d8e680839d19f11a160b980df0272493c67e8e8107563a84237c5050d8e1b2423745e381ce129c24a83f910f20fda237c6b30e0504e62378173027111be0b9846f074e0e7c67c446f81be05cc67e83ad1d010e3e06a821282e70e3c02e80df01b2017c00c839b01ce1b3417c86cb05de0bd40bc8231070e494c2378ea11ae6385c6e58e411d52086c2a781730a6a0abc75c856d0522492c758446f871e037c06c925300be017400c86cd0d9605e4237849f0a9e07cc29a82ef05f208c436485f90bc61a146dd8dbf1b9e3574203821b16d91a1624e82ef05f208c436485f902ce0bd425186851c9a359c7058e550ade0abc2388cd48d0b1b242fc86851c36358c7168407043e2db2342c49d0d9217e417781670d0a35dc6c3821d080a2db2342c6c90bf2127417782f50946086c3428ee71d9215bc20382af08e221ba342c21b08222db22f1c3a31c8a35dc70d88211d9111be746839d1d810e3e1cd8a60870f3a24752839d1d79037e1cd80df08de039c34240df871e161c746838f075e037c2f183870d87072483845e38d0e1b2c3648e890a26367c74e45138d0e1a2472f876d1d310e1e7428e891c26158402685830fe617ec91882890ec60e1c6e382911d39037e1c786c90a723a14744922101be3a42237ccf9071f0dbc36682f9094e1b2c17d849d05de125436482f502f20d9c237853d075a1b0c76c85350ab215d4289804700ce0194030838f19ca0abc11d8cdd19da346c6898291044e05d45a58b4716a606cc2f1864f254d144e23783ad02f21b0c1cd83a914c233b436586cd06de14d42ba849d092a129c17d8ed91a36340468380e705de0bd43b18ce5055e0a446898ced05f20bbc1198cf1037e144a530c0e7205120860df805312911b0e23783ad0736145e2aa85530a3214f41b382ef05ea0a1c815804700ce01846728ced1a0e343c68b8cdd0ac249a468985a9044e145c68d8109054a0e1a28bc1750c020a4428b92a303651a96073808088df039c2c3846f1a160e6c342c0612051161e0bc854f1cf511be1d5839b01ce0be41778ec11da639bc0848eef0ec6374c2378e25052249a47738e4d046606f4289c21d14c111be08482ef05ea0aba1c3c6cb0d9215dc34242a3805a24f2105c4b323b506b636686c71bae175410583dd19b200cc53340e7a48a06d453b8821035a33b470983ad036248dc15687f522e606b4410924519da384c1d68a77036a38843588e3101ce1fe20d8c3ad1c421ac471881091c6a029c3fa87f922e6039e91580e682131b2c36486a51b3d039e01685651b2a010c13a810901ce4a6c6dd41ada48a161c67c8587248a29dc67888210d861fcc2fd851319ba06d40d68cfd00b63c6c6898e710b4a086415185731a3648d467280630fea45cc29e839f0362341c07386b119c2453468b42a38d9a1b242fe41ad8b0e49146838587248a29dc67888210d861fcc2fd851319ba0a8c0da8561035a0a243528d1b246a339422f846e854749142c38d07104249142c38a77036a158467886c30fe617ec2898cdd035a39c48e682a31a3648d46728b8319fa016c936844d070e477c92e514d873e15925c1c06308be162c67882f905de1b241198d13043a2e4c32b8b82835b06b43b78219043a33f49268d129ce31b0c3f985fb248a29dc2c38cf1104206d4343876d1a2e1a2468d8d07054739c414482a3242e3392738c6cb0d92046c8a68cfd1f3e344a361d2450b0e1b0c67c476d8d96) (q (ReplayFast.packedGroup 6 0xf2c62144ed85f20bbc36482310bf1088602b822109da382c0e480c719d913b602b81c1037e031c67844218d0e024417c82e704261b2c3648ee30a860f040fe879d162e38948e6907f089a191c8338eee870b024417c82e704260dfc1c28ee303fa2c4c5828763078d0e162af8fcc833335fc6b381bf1ac505ce0b9837f000604e402b85e301be1b34365849d0d92128c0bc87c51de60f8c0cc8ee70a9e39544aa8c85188614d42b7858d1dfe38b464081bd0c8e344c5f18c74833305cc02b8e55037e38b20b9c0030bc604e420281990f8a05ca110cd31037e34b20b9c2f905de08cc0b9419987c631920b9ce291ca208745b641398006178c36686c702723a342a781730baa3a420b9c0031d0a108474a840508423a542b1800302e63a142f180df18ca06641f3880b1a721eb41c2804f044110860b985b902723a342a780e70d9a0be436582e702f215b429a8011033e084c70980571c7a06f4110c0c719f1066609c8e8d0a9e05e471e81990ab215b474a8e130b5249ca0ccc6cd0d9625a429a417382723a340018e8501be35bc20381990f5605cc71e41998ed6384a0b9c6cd0d92201c2878eab1d2904e602b8e13037e38f202bc00302e6178c36686c700ae3b1c7484057800605cc2f180df01ce1b1c364817902723a342af85390b0a1fcc02b8aa3152a170c52781990eda08820ccc0df01ce1b1c2aa81950dc23a6202bc17302723a3429c855f01be000c2c287f30bf60dfc36586c9078e015c28c81991d3a384c930876f08ea40b20ccc17302723a3429c855f01be000c2c287f30bc6039c36386c90331015e09c800302e63a3429c855f01be16143f985e301ce1b1c364805704433a740ccce13239a17ec1b481750ede41fc32986570fd62b342dd8ab280af05cc09c8e8d0a72000c74286cd0d9605e40cc85350ae6384c02b8e9483330dfc0018139078e05cc74685390abe037c2c287f30bc60da407386cb0d8e222c41c887b0b761fac34e88870c2a18d474c413982e6000c06f80e70d9a1b2c0bc854f033204e474e856f110a14d20ccce850d9a1b2c43b85350ada3a542028a968273153c07386cd0d9605e409c80e701be05cc3648acb0c92191c8d78e128273221409c8ac682e7000c2f180e7033205cc1f18aac82e708842a781730006039c21086cb0d8e18d43578e6688433b342228aba844306640b980350006178c06f80e708421554276855f0d2e08847664697927a458c34b44ed9d823bac1f18445154d10860cc854302e600d400180df0d961b1c210855f0b0a1fdc3fa844522e624f427644218332150c2dc8173006a000c2f1837f01be039c17c82e71d820f8c54a837907961e8401e87ff033e07cc9408ee70426031c21041998006178c36686c703321a8e7638ec489db3af43518ecc8333000c2f1819909da155436686c70baa3b5a33dced710f20bca276c1730332000c2f1837f01be039c37284ed088a2a641e483c70f8a19ea0ccc1730006178c35886bd0dca13b42a384450f8a3b8c33d81988f8b1b343638ec68dcb039c1f280fd154d1af62af8ad102e61ac42af80df044213b2358c6cb0d8e1554351c6a90c691a5e2af82ac89db039c77b88791aa9066606f80e709da21e4687804f005a45e20b9c19902e649ac0018e66878300cc92c419982e60f040cc467b8a9e037c07386cd0d9605e4728867b0a6a15b47148f671de519ee43b83c51dad13b62a786cd0d8e17546a643c187ca0f8c9358d3501ce21e4739419982e6000c2f180e7154e49ac0b981990006178c07386c71562037c54a83c10c362abc23a8477155247e455543c182e6039c9328e788333039c00185e30d8e2ac425c86c9156621ec06f8a9506fe1b34365849d05de0bd42518179078e153c91185350b1a15bc1538aaf08ce29f430d8aa906621f120b9c0030bc6039c6d381731b362a9c6d580e70d8e2ac43588db50c361adc557417381ce0f8c1f28db110f2348a087c55502e5000e33d8e6b00060f0434b87d90cf6043c06f853b0abe41ac2c287f92456397c0cc8cf480071f6434b867b0006105406f86bd0d8e1b2428188411cfa1a7462a8c5f18ba14ec2af83690966134427687dd0fbe448c89686e50dc60b3c19a86d30b521a8c3f988050bda10343c6860312821faa3ecc10f0cf639ba3b6d1cd0bf61b3436586c910ee2a9429a85731c263a543b585e90b491a5e00186971dbe3b742aa869302e51a5e33d8e790aaa19ec00186cb0d8e39f434b86348cf702b433d46998d6e49d233dc003021e0dfc06f80e70d96127436484a31da63a2476f855f0d323b7434f876d1b5602e428c867b240219f23b6c6c91c42016c2b284450f3a17ec8e6876b20fe113481e867f1db60a240d985e919611a6634c876c8dc32a8c54c862114e9066602792ae8007066400140ad8d6e02b20ccc6c70d920d9428487088007000c08780df01ce03648358a9e8007043c0cc80ad0d6e39bc0cc80ad0d6e1a1c1e080031cbe1b8473b87a38d9217e2370c2191c1e33d40c381c10bf61fcc90641998006043c1bf80df01ce1b247698e891db60f3401e8e6b23663b74300868922a602e40d08dab04c2233205cc043243d000e32085e1021e0dfc2bc80b90006039c0bc86cb0d9a14d400881e5021e1e8c37081988f47210435b89ae8dc30f040404199a0d62212001c10f0172) (ReplayFast.packedGroup 6 0x343c67c887902723364678855b021e33b2053c0cb019e029c76b813986de010407386cd0d9605e443c85530a6a15642ba8d511caa38b4087c1bf15a1033e1b786cd0d9605e47488e950aa615d429a40cb808210542f1800301be05e40658e910aa604e45af8e3d03e6384c28981bf043a40c2065c55b0082037c29e80a7019616043fa917301c6039c253849d092a128c33d40cb8d0e043c1b786cd094e0bec24e849502f23b5c76e85530d123b6476f40a780c200f40738172809700041b78041082a178c06f80e70d9a0be436582ef02f23b8c7468d0b10f2154c6a485351c9a0f9471285751dce08cc10e80a716b5000606f80cb019e000474680cd1afe034c7268ffb1a910006030803d01ce00040b98e88800301041f1803d06de10542f180df01ce1b343658179033215d429a85550002388471880610776496c6208d948003018400081bf02e63922000c5610aea14e436686c90b0a1fd48b9893d000248fc02541999c5a39540df8aac82e70eec04040cf81960dbc02080df0d9a1b2c0bc8d0b1a2633e429c85750a6a155468b80cf02e61cec3fa9173127a00046768cf1037e012c10c924c82e7342c2b08cec819f1a2468d8d07021233d2065c0cb19e201040658cf907c6178420a85e305f20bbc1b4823316c9032e02084150bc6037c07380cb0a72033c0b983e31002310c1dd8199018e35120cccaad0bc20be4177823716ca087c0cc41738a7205cc0cdc0c71ade483c70941738b720be417382131a720f9c9b740cf81be010420a85e31c7a0f8c62183bb1c91032e0208e8d07c6010420a85e301be310c053c3bb1da501060018173014e16e402080cf03363aa40658d0a8337161c67e838f093d033e0208173014e000c06f80e7019e3a0475483670a86153c0cd922324f6368c75a85650f3a389c07bc5590ada15bc7588eb91c2e16a430081750fd5033e0b98041019e161c72692551dce037c07382f905de3894119821d14ca0ecc76940cf8b0e39340de8e248083000c02080cf1d02495474a40cf808205cc06786cd0d920edc06580f71a250ede00180d919f9033e0b98003019e066c0d6c0ad1d49066e0018e62819f01040b980a70a72037c07380cf24f6066c77d802d06ce14e436386c91c5a05d42b081c1009a1cac3fa87f31db645cc2fd83b3021247cc533923115462a9477f861b0b76194206ac1c101a9066e36686c90aea17f410c86c301be06c406ac04d0095033e0208173019e0ecc9348e76819f010436686c901ee3b6a020c173008238e406780df19e2382c0e08e58819f000c0658e40808305cc0678041019700f403083b70d4901060b9855b014e14e406f804119f207242c287f30bf6384c024c21d030d01060b980cf014e14e406f80e71002032c0248cd90082345c06a91730fea06b495e40d581be039c2b28ce10172341c1d985168093037c29c88010b7200b40e492bd0fea1fe48b9922b0092037c07382f905ce084c2c48d550aca348c13a819a819705cc05380df0a72200469a80df0af641ac95e87f3100a05cc067855b014e16a407382f905de03541b485eb0bda032c1d98d0686d3087467640d581be4af43fc922b02e600b402440cb8bc217a41198a648093032c8f880750092358a067c0a70a72000c06f8e81100234f406792bd0fea45cc73180df01ce010475a856524d6368a067c003014e037c29c8e81100234f40e480d519f9029e00180a71d023ab407383c119fa3e840f988791a7a00cc1b48ea901be1f141ee8a670f421cdc2d580cf1ae50f0607388791a7a00cc1b48ea91c82037c3e283dd1c2e299c1c2c79f23e10da672080df06d233f470b86cd0d9206f402691f10e4e17ec78d8eab1d610da607383c30b461ad473140a781be039c36686cb02f20dbc2c380a71d1a3b8c43c85531a9214d472680331c4a15642ba8ee7043a088406c8d0a844306f4026906923e1029e36686c901ee029c0d68e0b0382036467841ad837e072406c8cec814f029c00180df01ce0be417781791d223a5471e855316be384c1198513043a2034532804d076e33e2053c36f01be1b3425382fb093a12540bc81ad24724af42a98ed90d8a3bfc93d80a71df506b63fa91730a7a037c0738a9f07660edc76b85530f8a06b41ee802d06f105ce36686c70bc61a8c70d80031d42161c76081731d9a015c74285871d8214f406f82210fea45cc1e08d411c8a483c0648d76844315842c041738d961b1c2aa863d1ccd04e636686c720a9015e3448ecf1cce042475e400382e6000c02b81391d8239140df8e1a8273000c2f1854f10de153c0b9813900ae000c2f180df0d9a0be436582ef02f23b141108ec90ac616a41c285350ade3b3c70d83691a823914119821d037a340473380c72366488c6bb8ecd1b4e10445b4436982ea150c1b486c907d20f043ce91cd0fd641fc30086430c9e3af476686ad190d0e1607380111f9e05cc0018ec504423b242d485630272150c1b480df05f20b9c36382131cce488c35a80411b4e3b342228565130e20fc237898284431b342b686c90be505ce36686c902e63aac0b98139070a0f8c1f280030bc61f14771822109d90e160b981390006178c1bf80df0f8a143c2768e4d18860f2c0638d4908420e12287c0030bc61f140b9837f01be039c17c82e70d9213b411080910426143c01e8dd88a1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9401080110b423cf40668fb9080e258c08280fd1fd5168604c80730b421716359839b090116c628f839b0a4e0f522d4c0210032004400e84170836253a2d0c3a3074a3cec87681d3217916260698f8280e702641cd8019002202041d8809900e60e6c293851f06de16247a48f391e820e7c2d045898736149c28f836f0b520e741d48f430b123d122d4c39b0a4e147c1b78f3b1e6e0e8c2c48f3c80e70ec404c839b0a4e147c1b785b100e61f7c27a83ab074a0ebc86d858921b901ce04c8749225a16a41018d15012216e41fd807310f516c604c8073110116a604c839b0a4e147c1b7851707e643641d390e10b433d2c2c4c6b30b41161e18d818919d645021e1c3c31ac11606129831b260110de898847e876316044bf4249899e13d43f487250fc61ec43ee86bf07a61f4c3c68603086e1dec4078625076209248e782448b0310542c0856388ea13d2280c7df07ff13d446440998132160417dc50705f6140492f83ff0a123aea23bcd2b1a290ffe27d913e876f0c541bdc25305620fd204cc2fb09ea02641db837b0fbe1d2489682031a2a02442dc83c1884e0fea04cc09907821f7c1f9c749225a080c1f48d1487830bec27a43b785f613d404c87df0782253204cc97f07fe026417d837b09820fcc1db84f308eb44d43ef43ff85f6130426583f309e61f7c3a483b512fd0fce17d84770b010ede1b78373099a133c268896512e211d43d4409985f611dc18984c10b02026410187490ea21f7c41684f3099e25ac96a8962813302441f982fb08ee1604367851f0a6202641ff85630c6a0edc4b1456385f611dc2c083f3012202641ff83130982133c27987df225a345496a85e287ff13044ab896b07f6133c2dc84f322de345204cc9af05f611dc2c084f505f611dc04c84c10fbe44b43cd912d1a2a16e4367870d116223c41b2912687e70bec23b858106f6130436783f30ac60244213870d07fe02644588969062e133c8a484f311ae1f74894876502d2217a1ffc2fb0d9e13241ff456385f611dc2c082030a731d243ef84f487e70bec26086cf0a5a147c2dc8d150baa1c0c41583f30d921e3c27984cb09a6133c89f814710ad0ffe1b883ff12ae14e4417882a8a730c4c96a894c88ef14247428e830ae50ede30d90e885f70dec18984c10ac616c41db84770a72161c2c482fa8b0f13041898563076e11dc2d4897888ef11d423b898d0b0e25e229cc517076e158c29c85a912f225d42e2816d123117163aa912b02d6216a2d4c563076e14e418984c11a6e26542c3c4311aa603f42b2c74b0f92111a29cc4730b0d0ede2b184c10aca0f7420c85170fbe14e423a83b71a6e258a2b2c563098215943ef85c50a7211d42d44565882a1d241018091225a159468a45b1884210542d882fb12f213042e287df225a34543a482030122178e2dc83fb1299171627884cf12c50bee20a82fb129916c6210837b0ac6130429685270a3e14c41e087df0b1216a423a8539119116a62c484c11a6e269427884cf12d514e629c84f08b13158c20a847705f634dc4ab4587934a34dc4bc458580fe16722b1c563082a0dbc1e485810b0a0bee26182fa8b0b008400881050d9e14b428f85d512aa25fc21080fd1fda034c1f38f608b0314b4293851f0a6223222b9c4fb0a0244fa2b1c4150ac614443ef8749225a145c1018d15012215962dc83fb076a25322b1c4cb06e60dbc29c8467082a0f1c1e485270a3e01fc2afc69b0b3914e626784cd12c9145e18985138e9244b432a82028a231304278446f92d210644aa43b792ae10644b5437b876e24fc1bd83b7127e130423787df1272143e26784f088df10541898749225a080c68a80910caa16e41fd893088430f941f18b348787454468a43c18e9244b46b084450e250ede49d831302da05ac4888851065236141da438f8c2603cc52f43858d92138c89f437b862613d41b4c7df0e92354c49d42fb86e24ccc1fc85b901222cd2151c44506f908de85c8453201d06c606c80d31f1202bc0fb90ac833316b42d8823682e7146429185d8827318a428885c4821f1a6c2cd40f781fa29e2073c3e50e29037e2d685f50ba9035601b837a819f0c4c8a18d14819738e40df8e0e8097141c34c404189d61c0a001cd8d09b5000602580030b0e000402080df019614e40678e3d1c26013406a88170432493474a40cf8082012c06f80010006161c06582a322e61fd43958e0b039206c436240cb9d1a3934712802d0a860f8c1c283788097000c2c3800101be012c7488ee3005a14f47148e51014f07042b09226800700040358041082a178c00180df01ce3a040538ea90796032c75688791a7a39041f281c91529032e0018e81014e3aa40208415000201ac1e585e301be039c1f18a9503923902053c00100063a040168041082a178c06f81790a9e012c756854307c60de43d087ff014e07cc94080cb1d61029e0018e810082012c75683e3000200b406f854306f21e742a7836701ce1b3436581791e263f3c008853501ee3ad413b8e628003010420a85e300060be417381790002153c2c38e8119fa127c0258ead04260f8c0658eb118ca031c05340cb8d9a1b2c2b689550a69012e02084150bc61f12000c0030002012c67e40a7881635ca025c00300823a047548e410096034c69e404b9c2e48dc08740018082039c000804b014e) (ReplayFast.packedGroup 6 0x16a61b7841d215e428c1cf90a68a73133c4b844ff92be11fc45b44fd896a1984361444189a210b2209c53908790e16358895b138222d4268876c86e714f401b81c5207100161b88d71000a105422089a106e61d8c26390090d320fe42e9807381221abc039437388822684237800480e712d427887df0e92055c00cc30f116100161c28373082635c403986eb000a13f44d087690e1a131c27a87df0e92006427f847f0b52447227fc8a701fa447200cc89908fe244a002c6c90032004400e8699227e37f427f80a907e6001437889a112461cac42f44ff80320dc43b74385882614b428f85d70b7235c427f89a1004a0e1227fcd710826132434c83731f311326296851f0ed617621b9cd710d92104c37586f90de60dcc296851f0bae13241f984fe86e705a46b886f913421bcc25a84130a5a147c2eb86eb0dd21bdc039836f06e611ec24084f50d4611c421387df021a0fec3a48f5f01220b3c0ab476f9c0a0fda1f9c3f313690e162628384882735c422089a10bc214b429385f712d2133c0f38349096a008427789b50fba17b43dc895507a639a420944418a0e01ce29685270be61104039876f084e250a3b7c2fb1342110425a80d10a5a149c2fb8349082a47744b489551162133c3b6d32908fd161618781fd02ad1106293851f06de35c43b48441079216141e3476b898e175a3b4c6ef0ec700844da473f860a33ea39dc30119f51ab625a86ac8e6f1d2421e4733860a08ba395c4b5060a46da393c69d0fc90a8e1b782a31e960e7c1d38f3885470dbc86c82a321ed1c766a980fd0e811c5608b8f5e8cf70e6c33d46e589e20c1c8e246e1883213ca34cc1470d311b1627784ada2e2354a1b4c4ad0d8a24e4267830506d213c2362c4eb0cf51b0e472847f11251af653481a28d6312cc258895a8d5f133c26988568d5b13bc352d17108791a8e01088648d331b246c546979ca61f2c224467b890201ca329c14508ca1e541aa46518c8246e2321d133269918f61a491568bc70c542f146038c5e17f618e82808beb094c1a28da08bdb0dc42e980a522d517ae3b981548bc7094c15882808b8b0c1c67d45c384a60ac42d8c339054916ae1608189050516a607e894c8b4300844c34573865609ea298c3451a4d140607e91e488570dbc06983c8834307440d042fb85f61bec215445186163ada215c4510a4e147c1b7859b0b3a10ac03f83c889ff37f489f44f98a3e149c2c242fb80e60bec4da445186de1104221c73f0799110603989428823138423343f392aa170c45843b1838a06dc8484237846e42a21c0c33b23b9060e2a2921080e7060c1f983b100e60e040e98410884303347df4411a17a0e74863440d83f21e62201c41112d10ffe0698f8483070dbc86d83b100e60fcc87a83a903050fce06c807287ab0d1473a43b180e60e6c1c3c019002202021c0c38121c20e7c885438187460e74876407380e60e02124d0a5074242a2039c51f06de01cc82e8527073609221c0c07306de430c1d090bc84931ad42cd4099806e474a039c39b0a4e0dbc039906123f63d52039c36f1e860264039838112c501ce7ad8f3b088a0e6c28f852706de41847aa859b01323d0c1c08249082a01cc34d8f5d08a611444b391b51b2e1f8204cc9930a4e0dbc12484151eb63d0c6828f3b00e614b41b9809908ce132c27285f31eb226844bf8441088625a42068403236902661b790611eaa0e6c28f8527021d01ce1b7924f013209241b8837300e509261b782491e763d0c1ce8f4884930dbc12483a50756436a124c36f21c20e8487a409986de3b84681402181320084283836f049215cc284806884930dbc284838680e713fc27c84aa804301cc04c839b0d9e149c28f836f049200841d58421073a0ea41d883f307aa3d121f9c3a9073a06d4296851f06de034c066850107e607447de8f872116020c3988033220e0ffc0f981fd0bae44121ffc21b00a6149c1b785310ed216ac2b48733221217ec374869d03560a2433e43f3873a0ea41ff83f30a030dbc2d890aa87ff0dbc2d8905a87e7033406983a9073a06d41b780370a920fcc0e98fbd1f0e020c0fb809b20690fce1b785b121890ec6124809900420ea41ce83ab00e60dbc7a18183a1fe074c8614021849201cc1d8809906de060c01090f507420e7c7a4910b03a202bc84690ad019a06c43cc8fbe80430ec404c836f0042034c1518f4b0122080c3a8882d06261acc4d292d512f10a8e1d68d5880430ec404c80210032004400e897906ea253c1fd85b908ed060e0da809906de13d43ef8749225a0fcc6b082030e26345401780910a8e16e41fd82a30f4a1c740c180af1cb623940c4889f03fa429c89d839f03a242ba124c3b10b420dbc86c90e101320e6c28f82490122034c06482031e723ed43a483a70fbe438c27a86b31f36334c87342498b4214b4293851f0a6209243a48500849335841d885a10b52439404c90a307fe1c4c2a08f8103fa0fec1b790d900e60c4c2608d530cc203d42e2896912aa0e0412445c58a5a149c28f8531115a337c47643ff8a5a149c28f853110561e3c1ff45a9862616e468a882b06b61e3c27a8d5312f1168604c831306de16842e290dd075e3cdc06985a90b723454415835b1aa625fa2d4c36f1efe0ec404c90df07f60f9c2d489468b8b16841b780990b8a436a2d0c0990746)) (q (ReplayFast.packedGroup 6 0x1b2406a8d01075a00e40f985db1daa0f7410c85a70f3a17ec0734039875a000405780370d8e1b2401c87d507ba1d6c06f85fb0432039e0c38e1a81ab039c00082f9094e0b9c24a86c707d5029e01a800105f2129c17384950d8e029c0cd80d501ce0fae1fc83ea81cf031c27640d58752000406a8e03038a034c1fb40d581aa000432340d58ab60ea436686c7038a039c1b9928907ba1fd48ca80b303e617742a880d30a7a00dc8ca818522e60354253849d092a1b1c2518d550b42187c15682f287ef000470180e71aa1066e2d4819b014d0ab635b8c5c83370ea400081d90336377c0e28a9e83370ea40df8a9e814f00046f6853f033607dc69c8e13055a33e41d7802b014d0ab670980011bda14fc156920f018e35ba156ce130ac200046f6853f038a1b1c929924700c21adc0848e9d018e35bc31485fb0fe6160c3448e991e02462a0cdc0011bda14fc0cd8cf9075e00ac0538e1283370be41738001033608341568e951c26031c4108d6e855b1e8c70980011bda14fc17c82ef043208c49378e8124a648520cdc2ad161500d62d4800105f2129c1738495041e0fdc01a8e851bda3a34748854503f207142ab8b05149e0f9c69c819b03b1155e74682ad8096491a01ac495094e0fdc2d48001055a150c01a85570d321abc35880af1d9a1cac01b81c50bbe1f54929919500ae36e2358c6af07c60ea462146af80020be4173820f1bf63b040fc83e316211a660028495094e0fdc00082f905ce083c36686cb0ab214d434c8dfb1d8207e41f1889c8d3315742b086af1c360f8c49740358b520ab424a84a707ee000417c82e7041e1aac34c80350aba15843578e1b07c62c140fc8dde8d5f0ea4929924702123b3a34cc5a90cf7012c76940358a86125425383f700020be4173820f006a0e7c1d483ad015e1cac6808037038a1f543ad875f0bf61ffc34c83e91a82031c33d8d768d331cac9408ee90cf718a470d40358a8600042ef80af07c62c140fe8d29006a07240698ce8806b00043639039006a4b746c845df8a8600dc0fc8fa2855b00043638ec51bfe3b8c01b8549038a0ea433d86ab0d320ab43fa9195030a09842ef467b9dc63bdc33d86998ac238a233dc0011bfe152401b86c7055a1fd476b9173232a168435b80d5030a187c62e4647809637da2f6c1fd1a5117666488b810bd232ea2d4c6c70d921ad41b287048b4300dc8b9919501aa18840c245398aa218d2296c0fd02a502160028213041e02148c04527867e378228fc2f105c609f227fc005013e3e9207bc0fb01ed13f6006921889f3001475987da8993132427c8f8907c63e0a27cc3e707d24382264d10d1f1a0f9487744ad89b644943b2446f8d521432215c64726050e1625a836f87120fbc12343698e8a1f7a17dc4b30dc90b0e8e284f080e70c142564011866a17a483c400585f60b0c00887690e1a26841618769002219ec4bf816f0d321b6403984f50fc211941c28369000a03440d1810d208100164d0876909ea1f8439080050fca19041b786bd08561dba1b7c36f019a0f2c2bd868f135d0e16008892280e7105403942c385f6004449189a1096a26e44bf8305095a0e22123c3051d1501ce23785ed098e091c34c807280230b0c00889b90de61d8a161c16d096a2682008c16910be0cdc0b689a109a60e14008800509e61f74894912302c602ac8bf82c311ad0e16008816d134211bc2f687628587136c4b44021867213e200ec2b12341006619d9156802305b44d0801912fe12d400880210de622d2008c16d1342004420a8021003a1bcc4b7401d861e133c362401982da00441618427003224ec2d086fd0cf500660b689a1096a004420a801d09de1f7c3a480191aa50b0e0b482c302da2684008841500421bf41c242c382da2684008841509ea1f743ef912922461d2427f84d109920b0c3b5833708020584320810d09fa13e615891b8899305b44d083390585106e19b829a88070d9484e43f39f4e1ac40e281b720f90e1e53782fc858726e44d792cb1209004645880110586091a1b8c4b526450b0e0b689a1012205a435784b505470c3c9958156848f0dc41fc84c907f502a61878d52803b134429c401182da2684008841b0022149c28f80a90b3e02a400885270a3e0074161859a803b0074864852d0a3e1762054c52d0a3e176400e801106de43e48729115073e250a00ec2a3036a02a40088005128600740b689a1069e0dbc4aa85a9240e25fc1ba90e721b2420c02d821d048d0a8e054801112860e1c15140a98022149c28f83f30dfa166a00ec01121c625544a1837512fd004628f836f002202a400e83cb080602bc03f819e880713e40548005080642c40fc88b0880713e41b7801d079602a445881ff03f23ddc85380c708063eba27cc52d0a3e1764054836521910076296851f0bb202a400e84f90eda0fcc35a90c88edb007437e84f986de13e41e4401d878a02a40b689a1003a05a41b280ab09ea1f743ef91290e921dcc379876d09fd1dce296851f0bb20fcc864476f800a438488690ad221e3e242a188008edb36243b5c85308fe2122054c16d08de268200ec011003a02a406d471f8e3e1b4a395c001015e07e472246f980020832361d027206e06f478c46b1a0e606ec84e46a38656400217dc50705f510760618d928837106c4a3841d1271106e20c841b1261) (ReplayFast.packedGroup 6 0x5b401c4049803e003c08185210a661b1c31b88eb0e3e03ec6da4039803e003c08181690a4214cc36386370d920d9406a88f311d623e442584b3066e233c7af88e1021a16c201ac36501ce01b401a80571d26220a01ac52f0a421b1c2eb8035001e14cc0be80df0d36166415380a7007238e4084887110e6035473e9205009104260698108814f05e44358e39014e37a2073c06d05ce0a8c17386c706ca353a02bc17900ae39346f281bb1c15015e0bc80e700ae37ea151c00f003e05f40bc82bf0cd101b60bd817d0ed60c6417e8497004a16e437f86dd0dfa1dbc3b9806d002e001c048814702f236640ec884510fa21fc43584d309760a8a3b9c5290a4216748fd82bd00fe3eca3b7c76b02f605f418c82fd092e00942dc86fd0dba1db629085330c751dae3b5836300db05ec00b817d00da0bf23b5c17b02fa0d8c17e8365002e001c04881791b32051c7d9816d108a2224101887f09a6130499547538ea626ec47a861f13091d4e3a988e70c3623ca3b4c0c304611d8e81781bf20d906e63618f29037241ca3a9c61d0c4226023a7c4c10e8b38cc68a472b82f605f418b906320a20bf238fc9a311d618744d346e58ba60c7c83146e395ae393a366c325064e22ea2d8c17d0b611b16194832b10cd1af60be8343025a19ac15746818d020c32358c6b101fa1ac435cc0fb11cd1ac60b6816b0d621bec473891702d61ae443085ad0dea219a35cc985065216a2358c6fb0dea12ec35888e30b5e23e2358c30b1ca63a7c3a4892710c21e4c9a646af8d5e1ac47f783ab1fc91ac61d083a51fcd1abe7878f0d073a3c4234cc9fd12e51a5e7b290588d13394c48b468386163a6a340c82d0e4a46ea33dc6f502dd19a6082827c87df0fbc1ac43938ae24afa0a5c1490296008c0fd933a85eb0cec0f382f507260b92201c115065e12d47af42f585ea03241c042f585ea0cec89b81e7062a08340c9840307d602f41184403867603048ee41c78cd2100c0e390368cd338ac82581c91e310bd618a816d0cd20bd4000827f0d961b1c31a86a91cd519a617a800104fe1b1c36486310e05197e66b81608c8f1d246be45b783de16da306c23d104917b6339866d018d17ae2f5816b180e12d43a487df180e143c5f945eb82d22f7c6be8bfc8bbf07f41ac43ef87de13c22eec32b25e61d3c1234389896a0e221a9c30706a5157698f855d053516be18285eb048d16b619585a98602169e2608e9a8b4344a43b24583860a36146a945618976040434b410b822e042a2aec7c90ead00ae01581b9009a395c9184209840e082417e455b8ade18340634557837a3c6a29fc02d075601349b4453d9f420fea29cc065231914d62d68575018d13b625784f0893b134c3a944958c0e1a4c34040878b5e021c1ed4005800a44ba22fc0050fcd1016002887487ef001481d43eb800a2ea21d6c00511890dce0028dd085e700143ed42ef800a230a06ec00501b90ab6002893484430014334420b800a1f020e5c0050395076e002865e838b001499b41a1800a4cc20cdc00525fd032e00291fe818f001429a4023800a008a02ec05d1f8a101c881405d880a102c7dd404b807a0682024cdc31c1d00d602e804b006a012406380cd19ea0ebc73340c781a2017601a804905f20bbc11880010af6075c0658e0f1ad638e410d8a70809701242bd80350002075c01a80490196012c0e286c9006a01240658aa50d8e2a8c025800105ce0bbc17a84b309a213c43ef912d00ba19041538a7b0c8a2a84354827f0335017636480350092032c55284d10d8e2a8c25984f10fba448c02e82f905de468c371918914c9017636480350092032c2bd800100ba076c55286c71546012c17c82e7019208345278039062216e406381c58a0e2a72063c4b309a21c7a02ec0350092032c025857b00020be436582e70d8e0bd402e81d724b609f453a80d50d5218dc2a8820f149e031c01c41ad897246a20cdca75061a2a620c3c3070f7a1c4a0c2c82b06b610f2084ccf50002070c6f440df8d4e38ea06ac0011bd239e41318d9a815b152c2eb4039800200e46f28d3103fe3942024c04900961acc92b40a7836e383a025c0351cd5012673780358b5200d40249263014d012601a80a7009602b407380350d0e1aac34f86b72442037c06a8edf1c4249a42ae8edb2466012206fc04b000216a4056806b03b2039c01a86c70d922a8c06f8aa4815b012c01a85a9015a49a406c82f905de08cc073800119da0764689821d14e102b6025803502121a1c35586b7244202b491b80e70002129c24e8495094637dc2c187f50fe646542fd8b0f1af6031c1794109814e00d2073c001038a06fc6ef40ad815a341a06fc41506ca142454e820b150903561d381ac814f0d942848682806b00d4025c04b1c91015e0e281b71c4900e600080390bda37fa01cc1f903ee3532013c027044100d62d4867b006a000436686c7014e02bc74280370a92071401c8ec90ab6035402b92bd06e61fd41ee91950bba06142a88ecd189a16841568ebc80af000405781c500723b242ad8e850a9200dc17782f524a6491c1d681090d6e340402b8b0f030a350413080c71aee386c6f886b908be0d3c9164057800202bc2a486cb0d8e46543fa858300ae14e476640d5800202bc0e28e85006e07cc3ea875f0efe386c10e824480733a1400080af0d8e))) (q (q (ReplayFast.packedGroup 6 0xc6018809b23910b764a982a7897e4002146c5290a42389a145c6c3036e070c790427d8e5600d2139c3052099094618284bf02a907660c389a68213024c47140e182fa05e418d827c8127061c18282730ea6024c47588f511ce12d401c882b105a471c3c7872511f246b42768cfb11d2134c47080e11095024e1398187012609444d340938ea60c1425a81d9012638dc16a8e9a812712d41828985228a0424049882b10b20cac192878f131224048d680e112e509ce1828273096a0a344c288f51ca61d243ef8377132e0a2c74d428d851a239c073911d23f21d2447487930fbe171427688e109a61af4425428d9d3e12d4073911d0d061d2419483250fbe216448083770d7a25ca139c187134e23ac128ce9f12ed061e0c381ff8dea09420c3c1ff030e09cc145c32906560c9443089bd01c22422139c583130909464db832b049f160c4bd41ff935a34dc4bd41d9937623cc74f8980830f05ac182899113fa21720b8c2b32341058e3c880d5a252448c06a4121860e4d32084c4b301bf0c1c321879a80931a0416a85b4807312cc673402f805e012401a8039054e24943b682b3120e2604053c3250b05024e6ce8354807300bc3098049006a14842998687007218dc15982730126029c493871311f6208c89491bf09ba2452053c30506520d543c88793225244b43098713121246fc26e896c8127029c427892711f605ac04984c1123a191449540a7860a037c0b58093014d037e43081871099029e06f8cfb0f2644b438989a7070a26f2049c147021100e6343802f009214842998039056618ea01cc0a7012600e422583050b061a6442c40a7806a00e4024802f0d0e05bc27080930d8e14a400b801f0a661b5c37885070d8a029c15981310cfa11ac252914b069a0c141aa87910f2644a489187490242035421441219afa262206acd891bea4c52053c02f0d0e1db2049c039005e012401a8897061e213c34385210a6618ec15982dc80731a1c0178613009200d40be817902d616c401c8897123a22f412782b30686238c21e80fb0e9611943908141028a043403582af0d1a076201cc147005e00e436b8108807300d4024802f02d600e40a386c702f605f406f8343235500e60a3868705120b1c13981090e7e1e4c3cb87490f1e35f44bb8389131100be0b1802f04a205ac2d888ab11a608f41ac87930e9235f44bb402f805e024c18e817d02f200e41424093854e012401a82c704a20b9c18c816302fa05e41a185b1024205c425a8093025a364c15780cd0c8207642bd84eb01aa0c9c053417185ce048407084b5012746b404941218fbe1fa43a4872506aa0c9c21e88b881c30d0c0be812d1ad1024e47488a911a208f4768402f89d6058c0a382a7006a00bc19081090e0d00be0b185b104a20a9c02481b505661b342d8830506aa1e5c3c784b5005e13c426788a0805f0d543cb878f096a40043c98749223a1e4401780cf09e2133c4b6402f812600bc25a91ad02e205e42dc858503ea07fc6f190250f120384288828b051a0d447fe904510762344090839908c242a2288c50f11fd0d460bc90250a660a2c1468ffd208a05949018dad044e410a18cc16304a20a9c024817102fa05e44598843060605ac2d889a311b212d411e81e3064e0d443c887930e9244b488e8157087a03cc07c80f5012623cc1598285120e0c744dd86bf0e52339c3c485c10b7a07fc302831888970ca4192884c82c7058c42e44299afa2162184c4d30a21058e128804902c60acc007801f02fa05e4082828505fe0c221adc115045d0c269a687910f2644a43a48d7d120246fc26e896082c700d40b7825101ce0ca40b18891061222920b1c25105ce0ca4329806b269a1e4c3a4879122520ca421981510122055424184bb129610a44368162861312ec3414251854e012401a800f003e249444b8251109e3e6448e830f06120acc471810301f6245c3448e3709761c7430f874b05aa3fe42ae87c90a0a246c2258ff308e60eac4874309861e213c16ec8fb022a08bc48b421f844e087c83a4251924a05f40bc816b0b62247445e824f05660d0c471843d01f61d2c2328721028a0504035810d03b20abc2bd86410d1d093e25a8925028e23ec16386451256042418e8927049e1e3c184424f8d7e12d419681e3061e20f40b8817910560b7468a8251049e17042de83090fbe1d240aa916d0b0a00bc04981ff0633069c812430989e2133c48a42a7809200d416082bb0d620a9c44b88e311f62474184824d0632213c21e835b0b6222f40f1832d05ba1b0435f892b0dde249a2d8c17b068e1da218cc8fb123a134c8df91290fba134c2768916854f0a9c02482c10d6200d40b742e786020c0c44842a780920b0435882bb054e225444888ab064a12d434142a7854e012437782c10d620aec18182e71bd623ac48189a91d0e234c8dd824d0d82078c8ea42e7860637ac7d883550f261d2421e88ee854f012416081470d6200d419081090e110a8e259871082131b241a5914a81cf03f435c404980923ecc74985290a4201fc2cd40df921a0e1448140d591a60e1446f40a786aa207434740499f6600d40bd80a700920334118823506923aba053ce9300db1acc84d404991aa22bc11e891e8073003c00f8104806b0d7c0b6803501ce01b436386c9009200e44de844111e900e603680e7006a) (ReplayFast.packedGroup 6 0x147c97582828d3306248a082110daa24ca346c8c11af919ee2e785c9004506a60d4873e8cab14744044295864e195205fc0bf0529199e269867a8cc7198c3334689899e308a340c749224119ee2678a248cdf0cac1928c048cd31b2c8d2417586560ca451c40bf817e05d2333c0bf0f65198e05f87168cab0c945a54653887a2f12323c25307e9190e3308b988c6f0ac416b87dc84030c742dc86d50401189616682aa8c170cac18184db047a28a2302d2d522de13b22d8c2bf05e9117e26087471046161468a4201850a05fc100436d85be333a1b5c7551066100470a83678c82043401040658aee019205fc97d06ce02fc490428d8e8e1f7441182030caa13ca05fc5b1096a0db41b5845f051a1afc28a84cf017e05a442a445f8de602fc302816910d10a3605f816910c502fe2d884b509a6182c14680bf09e21afc16c87dd0fbe3d7c8948749021a117c49481170cc246fc4cc88f71216188633b8020851b182c2d884d30c0a12d44df86bf051a1f7c40f445f869e056c22f816e8c1716c425a860b05a602fa305c5b1096a134c27887df0e92056c302845f02de1bcc6a9898a8c0b16c426884b506da0dac3608514873319ac0104065a2fa0e6403281a28bfb199c32e80228beb0ac417a45ed868a19bc37645bd865240022dac43911f909361268e368b63117c4cf45658186068a2b0c4e7007e059a29ac1eb03d24b1a05fc36d06d6134c28a40bb817e02ec00f452f8c261432296c2b505e5117e22f816d124114a698a840b1b1114866a1859a89ff12fc34144f9902a189222fc36712f90dce1b9881887ef187c2b0436786ce0db425d80fd0aca35f21d8c2d11b910dce323879286bb094c4a84291862a47da015c29100550c361d8876285e7094c2fe428d86d60db43c5427d860203ec0a8cd8502a1093e2e38022835b0c340d6882b09121e3c2764221898a1b72105cca91796329c3108cc284130d0415b931c83ff030c11a41db8436014c0d5410f8ade043a007c00f0a59061600781848397003c29a41c5801e17b2042c00f0109068600784fe8337003c27c4005801e00120c3c00f08bd05f600783f682f3003c3054103801e0dca073c00f05e5031e00782208127003c105406d801e072a02bc00f03b500fe00781c4806b003c0d0402f801e066a011c00f018d007e0078022802f08240cf400f806a00bc0da828d005e015c01a827d001e007c01f801702f235e4069800722960c8c127891e803f00d401781b504fa007c166831d030e247a00fc06d006a0ad4358400f802e00bc0078179007e35e402b806d006a09f400f80d3000e05bc1a1914b01260ad408180e70b79024e01a827d005e06d42da870c80db00bc0da800f02f200d413e82cb0d560b1400f817d00da0b7c528406d807e00bc01a81b504fa0b2c04981ff00d9024e01781b5006a09f416586b50126015c34f82c5028e1f948a5831d02d61c22049c52f0b62024c75741ff83fe05ba049c035005e06d413e867b059501b601a827d11f600bc0da82cb0d6a005c00f81790262213c08a8ffd200e06ec808403f806a09f401f4035806a01b401fc093123d00d61ae80350dfa0c5c01f406d805e05e41f9806d06bb00bc0bc83f3036a14a4290859c84fb00bc0da8529006a0c5c13e90631b6e015a13ec35d04f916f601781791f963f440dd8fda812700bc1208092805f220c2de802e8b83198c3f245bd83e6024a2dac31d059900c604180308a5f14bc29485f68b4f0c6c3b8455b83260faa2abc259262d14ce0c181f91005140e0068009026d0efe28183bf232514b60a4819b05c9144626886e6894b47d421e4461899e133455a444b86824772215cfe102763cc2214c5d30a1a499410843f1868a39b2104c00104110fb625d852c87031344215435f828e3442190c2e925150136026855685f305f42ad401d8672007216ec2b50be9076617581d8810f0fc4043404b8a9e012a0d3c5cb0f7d05d60ba81a6852f0cbc14b42ad801e3872136c00104d9088615a822084e3000413841d985f20ab20c2c4e5236216dc2f6417b84b61842084c2d70f21038618f85d325bd024e457817b02fa0764049831720c616e401280e106be0bfa070c17b02f20c5c106809120c616e408480e1166a236a070c31720c616e40bd8179041a024459a817b02f20c5c1068091014a256425f82dd02ae054c16782d101e6038415e82b111120c843c287b503090c8648481a5052604540b488608213042447a830b02f605e418b820d012202944ac84bf02ae0b763a687b7030b05ec0bc8317041a02944ac809120c616e40c2816d134d06161f6896c821305ec0bc8317041a024483185b91669024e457817b02f20614831911f063e024c0bc9063063e249c0bd911f02123a7c48b418583b222bc0bd81790b72247c19082df0646083404881850dca0b72190c5b9004a05ec0be818505ff1b1c7654185807e0bfc18d8109030a0c9c2d389b2830b061c46d88d3030a34520ecc1d9115e05ec0bc891f062e0c841c041d9915e05e418284290652058c9a687930f2e2b5c3c7844b03b212d426984f0889705ec0be81790d8e0c7c3729063041a16e40488025054e0bf41a4895c885316c442e435186920bf2190c0c904190c6618286e285cf0cac067416382c64d3204dc30513f900fe297852102f605e4106803f20c5)) (q (ReplayFast.packedGroup 6 0xa3c8df8b4e851f02fc37b874906720ae4147843d167d0a3e1298223999e2e3a020c051008205de25887ea80831eb40288041017e1e8c406405182ee02fc37b87ad0ff201420bbc4b109a613cc3ee91290eca1eb405f8177093a0c5425884d309e61f7c896828f2612205c111449d817e1eb40bb84b109390a3e2bf8bf6844715fc57641778082134c25884f30fba44a41998161021a19dc1b282aa81cb00845de4097887a27ca028c051057e0c5427a87df0962205418a815b09ea1f7c258857f100a1a046054051896201442bf880880a312c419986e31f92014427a87df225a1d248d190790446179c0bb828f01ca025c60547f9817e0ce415c81690dee1fe2111c4f50fba1b0483c82230f120c4c2098bd2902f0d943404815902a15fc607481589621d24340857f10151fd68968b9517264c2498c8add0d022d0210fc0cd0fea087c7d7821d1f51127627a87dd22521d94199857f093a2e5c72e8bf6901f01ec06d480d88262cfa402c4f50fbe1d2425888050afe11fc5784197805e19ec109821103d6032c0cb8022901711fc57a480988262e7a403c47f13b9201625884d109e6200e3ef87490fcf11fc4ec47ad817e1bf405f87e70f5a1ffe0b487fe900300d447e47ff883212c405f8c9719362db451388cf09a20cd47af8bf3234613c408686410fbe00843a4866117791fe627a87dd224644a43fc47f381fa2dfa3e2c4cf0dc11eb63f380bf0f5a1f1419c836509ea1f7489191290fe61fe63fc84db144e104c667825317791fe6522876519351fce3ef87490fba27a45c78b791ca6333c1298b3e8f8b12c427a87dd2252448c3e287f30eca136c52247f796a615fc4f647f5a162423c10d8fc08fe727a43f5c57f169d1f9e37980be8f5b05a405f40178aa6005a370c4b10dc1071e1b281c68e5710643d6465f86521caa0b8c34102e10bb6194865e82970bb40a547e3864e0c945a247db864e0ca44f445eb864a17aa3ecc7dd09da31c23eac0b126451f1651387c18afe2fca373c4cf0c2d16ee18286e6817f02fc2dd87c116c20c9c2c18c608f8316ec26787c48e5312d430b47138b06323205fc0bf0b7610645b68663864e160c64545bf81f6478a289c3130a261f7a2ddc0bf0b433064277c41918491276269849d09de04543ee85a117e9025e3898601012b080c68a8097012a16ec2df86628e3b0c6c56b871d0d011c7e33089ee817f02fc7cc471d83120b2a273c25501420412123c31b0d0102fe27380bf048e1c745b084cf096a13cc3f487250e511c7619384b50f8212d426784f30fba1f7c891874909b61c7488e42478962139c05f82470e3e1f02039c07309d91f063e084d10b06323a3e0c30523b1091e25884e7017e133c37087df0fd21d2439287c1048d1f4e3308b38848f091c6be8b7e89cf139c05f8b6d064e1f2e27a87bb8fd20c143dd44e789ce133c05f87c596ca12d43da44e7817e1f1425884cf0dc21f743dc84e70fd21c943ef87490e7e35f45a447c5817e1f0626784b10f6b0c9c30bc305058502fe05f86170d17309c2b18c208a03133c37087df0e92140230bc0bf1e3e133c27785e58fbe1d241da4501960211fc6a98afa89cf139c6718d930bc21ed2096c4eb0e1902fe60c8b59184a02fc37784cf09621b843ee9123025902fe5ac80bf05a313ac385412d984a136c61d40bf984a0d2c267842d174e02fc088c12d0cee1b1205fc4b1099e1b843ef8749186e1f8439084650fba1e0c5ef832d0f8217842f287e50c821a2c347853b185a03f42808d530c2e050404b809505a2044405f47c1899e12c437087e108ca1f743dc87ad0156068c08681410f7f03f461647bd88fe050407e8afa8c1b0c0c30647b7906a136a3dac0ab0f5918c66af863100451ece6fc859c8d0344b43404291862e094c1488ad3019604bc0f291b88d034bbc34047b1821a18823b9c66b0ee500ae2b4802a853b19c433c829c8f5b133c97245518aa20a123d5cfe7027640623d4c1eb13a11e9627286e908e11b6636c85c9258d018e03191848ec709c4106429d853a1d8a3d1c67700391e8655f864514fd1e7e1c5856f08d9123e247923c8f3b0bc407880ca8f2b095c33d46b1a4e21ac23c2c4e519c51dce33b87028dcb07a404746b18dca17da186c4390619155e0c486b08947049c2ab430d8ce205ea042c0cb010906ee186903f20ee06ec859425f85fa128c12f846a8edf357c2c640b78a3202da2eac33b03ce0c5c8b48769033217523b6d2c504211dae0c4893322811da610985530419183e33485ca8947128c30782fc8ec72b4c011475d974e30dc616824d17bd0ed661683b5187111d623a84ec8ea718bc3018e1923810bbe27285c90b9e0bbc0e291b0892312443ae474da43647020d3c6e9034d1cae19583251415122624484ec8e53091c5b3471f86560c9c5b9471d81fa31ca38bc4c702f9069e0d381c48e0f039c0c246e583d6084a1a8c6c903ce0d42371c4d31df11b5e17782328d9b04bc093801e8d9704ec811435d856a0d72362c253055d172e2e885cb0045079633c867103c91b0e62284688d7b18bc28646a9899e3272224c61b08911a4e35486b70501164e349869f050116362c68593004506b621c846a81ff03fc0d646118872184233ec01b08764b1a291c25905fd0f6e1ed852b0a4619f2149c1a505251ae66a18db68d63) (q (ReplayFast.packedGroup 6 0x12c48a384f10fbe1d24330847f05ae2f542fa8b3085af12c465d8a450a022e3a010c4b1008213ac268802102de30cc27887dd22460e545ef84b109a213c43ef874908fe0b5c061878d88962bfa16bc4d116b21e34612402189a212c40b480210c6e13c43ee9123072a281425884d109e21f7c3a487dd224618dc33087490fce27e418b85f5056227a43408d3314861bf4520402182d21ef40b4802102d2134425882d7146d00862588a37170213442788fc923461f7c08686410e920084329428d980646fc894828d19711ef62588c030afe28da356c6ad16751ede33089f48f1b12c420c87b68ebb0e544ef8d33140d1a2e20c8c22889f113c3c640978832025a31bc3370e29145e2668513899e324a280c3330e2913de158868086af1e4422f835685df0c9419489fe83c30ca442340a79e3e15fc5ec404180820bbc0f080a70186364c2f5858318e113be18284b509a60ca416141e1814e078460c44338cc22e82072cc1f15ee305426880e48817133c16144018bd60d52177cf9903c305a405381e10a26029c50e81e109a2010405387d9067644a475391bf05e220145f741e183c2029c50e84b50afe2fbc0538a1d09a6010425a84f10fbe10b45db85f50e9212d417786f3162e02a463942ef8bea0ac418a874909d61c0c17787850c4245b41f8812f0122001c3b841e18082029c0f08a1d09ee233c205840117cd102e25a840a8803134425a842d09e218dc5d741e18082029c20084f5096a1f7c21981e10e92274c0548a168803320427a87dd2252448c70a8401021a13bc467864100422fba277c413176d102e19b907908164c8a219ca1f0c8a27fa16bc4f105ae1f720f0c4d103c21ffa177d12d162a2c4c98c864715bd078626885f5169a10b44f840a78a02029c0f080410186364c0b4841909622fcc2778305064a33ec34184330f262ef458d851705de3262280c50103c201040618d930d161d7418185eb23791d760618d9309ea1f7c3f487490e4a1cfc415468b83c2209402045018eba07840208169014e12c4377868b104a1402345c6ef0d151d7605381e10082030c0d1810d02d220e427a87df0fc21d2423287bd0082030c0b48d9305de1d7241cc1690259077e217878c831b06340ef44f3899e134461440a783c201041a380c31b26369408684f3104a17ac41c80a719620c0c1174839896210cc578830523f913ce0f0816909de07840b48c3b0082078441284b109a213cc3ef874908fe05a457f483581864772417c5831631029e57a80a7164120ae6be8aee904b030c1a391dc904701fc06d481d8fbe1f1240bc279046a07bc16486790be50b5e1b282d6901b0d048fb480b8832289a404c0bd0182007a0a6c14d04f11b5e15d849780fe34320f0c1e11f310bbe18f834903ce0bbc24b80250b72447c36e8233032a18b407342ef8692079c177911f032a1b5a401c47f160635f459047a39402191451841e18f46078402088030dfa290a401c6f710061bf466648038dfa134c19d880322523a9c8df82f1100a302a401c4b10e8e198423f8bd30b622cba3f6c7dd0fbe44a43a491bf10151e8e0f080410f461fb452186f314891fb625887ed0ff729043228a048fdb134425887ed100613c23f6c5f5085a27e2156c12f024e0ab23d1c4d303c2010425888090fda1e8c40b857f09e21f7c3a486f310151e8e26984b10f461bcc27887df0e9211fc59842ad855a007a3d1c4d30962205427887df0e9211fc59987a315cd1fb62698041067612c40f3880d103a1b1c27886f30ff20bd453687ed0b721fec97b802e903b01044068817896215fc605481589a610b2406c1e7062e0cec25885f5101a1bcc22580c1001e0bfc1258259005e08340bf8e3f17a9203626984b109e21f7c3a4866117a52026269833b096220243ee87df2252448c7538749237e385420081e70cc211fc086864115ca0084578480989a61e6a3ffc7dd09e11e6e25884f083c31e6c020843703c227640f086f7093a0c5c72387df03c21b8451341e1862610dc37b833b09a61ffc598828d1d4e07841788af1100b0ae4667428d862612c414647ff89a61bdc18b8e47045a1f7c3708c9a8ff31f743ef91290e9246fc3308b9e8f3701043fc879b0f5b10dc4ec83099cba10dc25883090afe1f7c57283b715e11e6e18b879b0f591fe63ea84b1062e1c8c27b879b09e51f5621b8b2c8f5b12c42788309099e289a3cdce470fbd1a46348879a8dc703ec08691e28ac71d2405440e589da02fe8b880a8808301045b28563008202fc07284b319061bcc64240e58ac6010405f80e50a271bdc64240e5817e01042b186e3066603943ea851281cb0ccc3ea8c6718d60c242bf8f5f0fbe2f9c086912d0cee03922b1c04116ca010405f85630dc705a450e4563808212b4632451398d61bcc63440e580424c645d7404181ca01043d680bf0ac610645b98b710dee05a42898b6e81cb010420c80bf01ca1bdc64d8563808210643d685631931039602087ad017e1b8c20c84b109ee326464d80e502d2289a072cfc9061215fc08687df17e644b433b931901c91b8e36f80410ffe02fa289c4190a26179e69b8a228a2712c426985128ac7134425885138a2613c224ec4cf09a228b2147c5e9144d010602087ad017e05a45218563145d014620989f88083010402884b109a613cc3ef87dd2252) (ReplayFast.packedGroup 6 0x1041848c7886bf0e5408c87d0861311d463642d783da007a149c2b50c8d057e19b8645085a09ec7af8beb06ce2eca028c2b31aad008602880210082057c1bb87df0e9235f423f8b1c82bf2c8c23f87490fbe057a0decd7d178503d618f80f4812f0d2c1184039864a0ec467d402180820084028803905ae12c426684f10fbe1f1c3a487dd0526107c1b78b788073025c36484b100720d7c18481bc86df0d2c41a40f584a62b4c07a4309828e2e0418491390bd50d7e19383098dce324201cc7cb064e0c94194830909ea1f7c3a480390c86133c40386ac8613199c21689f485f30c9c8dd42d7864e12c43fb4293869e3e62146c34f025907262be8ad6837b13bc51b417787c230b204bc419192101460288041012e05dc25884cd09e21f7c3a4847f0962133427887df0f8e1d243ee841f15f505de57e841308fd025e0b4802100a2025c37980210dee05dc52187ad0fa905de25884cd09e21f7c3a4847f165e0c24596409780a2008437980210082199c37087df0e92025c37b847f164e0c24592409788fe275a04ac32d052501460288095012e008425880411f3205dc61984cd09e21f743dc8bdf02320a3418d81bd03120b040e441bd896230cc26684f10fc2119416b8a8d028601ac17c8d6d0d66426c0de907a85f301ac35b86b5208e453a146c1a3015603442d08c25203e1cac2f0872682ef00847cc834b106a01040108f9909d20d2c18d84b1025a30cc26684f10fc211940bb818905ae050c0a0806b01e622fc6a182f90f5200d41468f6c85f30d2c2748d430fca12546f7889b05f20a1216bc11917bd05de25884cd09e21f8439084650fba1e0c1658bdf023205dc5318a8f065a26747618dc901e6184c39c41778286050403580f302ed0a363ca8284839334840ea41779ada350c3d9409782d21f9c04b84b1099a13c40bb8a050232010409a87e108ca202c1b281c91396050c80a901300d60efc39a41c98286402c80a901303920efc80b409782d2025a0afc7c51921025e01080410de60a3451b4095808202542588097099a13c43ef87490a250256028809506be008437981690962133427887df0e921f7489482d70e2a057c16780ab0baa02440ab435f808205a433384b10dc21f743ef91290e92190c8df87b6812b0144020809502ee05a416bc4b1099a13c43ef874906dd05de258850102ed02560b484b10cce0254370428d89a60a3204ac7dd0fbe44a43a482d700721d943db405180421b24275805104a602542fa835f02dd025604a8041186612c426684f10fbe1f1c3a487dd083e30b207ac253068a0acc07a457d8d920c6c26c81e9068a094c0a38ad3032a064c049810382061b1207ac65b006a19d48d0409580a2025415880210de605a407a84b1099a13c43ef87c70e921f7418d8681083e28ca07ac4b1099a13c43ef850105620c6c3408b8c812b0144158802100821bcc0b480f500821f7c18d86811971014604a804100a2025c25884cd09e21f7c3a487dd225215f405580c302be1c7a2bec1f30f19104e3a4881d1845014604a8041082605a401084b1099a13c43ee912903ce0d140288e6902bd014640580508827104c0b4866688271e6c3ef87490ca50b6606481a2812b010404a841305b1144e21e8ba68827025425884cd09e21f743ef81690f8e1d242098ba3083f10c46a983ed01fa1f62209c4b1099a107a1f0c61f0f0d0b660b48097974a1a2c2094095812a12c426684f10fbe1d2416c809700a10dbe33089f885b312c426684f10fc2119473f850106de12c428084cd09e21c5416c87df0e920f4c28a84310fa50dbe07d8b36812b025407ac6670f3502563ee87df22521d2404a843d13e902562588095083200e204ac4d309621ab43b280398cc22eea010c36f0042010401c80950962133427887df0e920d3c40140959652144c23f87490fbe13b46514039896200e404a84cd09e21f7c3a483051aa6185c1928c00812b19bc3fc403989621fb43ff84cd09e21f743ef91290e9244ac3da80390d8e094c18281571aa6024404a835f16fd02564f682e5227100e625884cd09e21f74894912b0f6a1f7c3a4825306360c140ab8091007220ac04a8253172a20145394039860a12c426684f10fbe1d240ab80910fba44a489587b504a60c6c41c8095172a00e415a83f4812b0c6c0f386f906bd00e618d84b1099a13c43ef87dd225244ac3da87e90e4a20e4182874902ae0244172835505b20c8c88e80f501e61f84390912d172a23743fa8b9300721b4c56b861507c2064c138851503d210bc081879d008e0254325857d0d1d20e65248e4713d920ae1298a49139e201615983f48fff13bc51c87ff100e2e1a3ffc3270ff3160c651405784a60d0c0a382ff03d20c6c56980568fdb12c43f687f9099a13c43ee87df22521d2489587ff100a201e061844a900b19844fd47ff887a2d023fcc4b1178e19843a487df0f8a324a3f6c4b1064e1fb43fbc4cd0c2d1fb63418bc686df0dbc01046e18dc213b4644436f89620dba296c62f0a591f6622382d311191f4632b87d087bf0f7c22342d7969646fc4f2402180420b5c61d47bd81fa30c202bc2b50c5e2adc70c8057020646e216bc041096205a48a384f10fbe1d2416b87bd0fb21f9c3f688068fcf0d9417a47d98fbe1d2433087f913f51ef60b484b119761fdc2808a4485af))))) (q (q (q (ReplayFast.packedGroup 6 0x51c1a180f50e1503960b780e50dfa1bcc6038a3b086633021b3c2bd0d32034c97e42ffa2820b042d584e70cb50a5e2c18bfa849b450412882f11a3903960b786f31476057413582b10dfa039418f853919820dac3a4824d0daa0a5c9328c7b05fe0fb465242ff85fe03f465242ff9fc60fa47ee429784d6084404880d307da071c55c424d8562094c2f18e192382170a072c25301ca460c1b3865a833b30d45c4823f1585057629d81690dfa14ec0ce815d17362f2c4fb88cf0de62f3a0aec573033a14ec2d0833b04d6079c12682ff052e31f451e84bf02ba392a14bc29714750bfe5f68a03097e3a9c725419d8a76168419d826b03ce086418f86c70896104c060800f033a116468c8bce833b09ac29d85a108260cec0f3844b0182003c17f824b063e0674017820d02fe173c68c85c51435173e63f85c5897e38fa126c24d1989168629d8169086a33042b9c6f30a7709ac29d882502dd023625586d9011914ee61a853b065631ec27f8bc88a7714ec3778cc08a7730d465e8c7b0ae62cf427f82d50a7515ce2b9832709fd15ce5e08b3d0aa30c9c2c1453b9c6e2dda296c32b0b050a6605e9334849b30241268caa82c70c040b1426b8a7633045958299186a14b4135853b19820a6461a8b2b194a0ac4129833902d228ec0548ccf0e8d14b660381691476342429687548867233c65e426b853230d413586fd197909ae2198ac317922cac1358ca488670a6461a8bc90a7633042198c07052e05a451d4433853230d429d8cc102d228ec3ac84328a770a643798c348a730ac412990490b3a15bc00e4495861e08ba135c61f0202394c8b2826a88a3131c0b882b3091a1254849429985323304195845085330a64603832508a3160c65243038a7648520f0c4dd03c10a6629c8b2b06060a642288a3a85332cac29c8c9509ba0c0c4fe8329196a19dc9a682ed0f2204348948299029914e65c48b2b0c1a1e4c296c74901523292291c4271045147e06182791dda07fc0f791588a27131c84987170c6617c40c343fd83e2131c0d187f1019203442e383fc8963470c3854495869218cc24a41c5a4a217b20c2c1850b8e173438381c50c5a16d20c2c4c721261ebc38b86330be2061224ad1a10dd216dc049448d8b8e173404944858b9a1c5a22cc9e7101a27da228c0c3034604341178ca4829b0d040a6410982120d52224c6d51b6510d651d8433971212b464a4269861609a220fc74904a110661a291a08827079c1a4831f0896032406081fb0ed219a4073863c87c307142da43b1886211220efc4df0d82077c246438f9c3203aa1b4c18922821dac1c7851e838307041c8436783d600d21afc0930dd906a625f9064811719240d44087810e022c06d433184de38ba184c08701b50bbe18f85cf0a9a1b7213dc2cd101a0b2a0e0c539028506760f383410a45050e2ba823481f30f442b883c881cb062497e81d701a615bc164914080eb0024062404f8eda0bc42a8402180520394377827b0762029c01486cf066209840108119099a0ddc3ee87e10fd21e0c3e684650e421c9439f8c1b0c9a3b0c89e899d08b21a3c22b819d028603e402781c10a760e9c21a80750c4e2044396427b8762029c13d802117b20c141bb87df0e92354c5f440a786ce00a201cc7df059e390a014c039096a00a401091ad0fd21c9405382ef0e7e3072177d1ad0fd21c9401085c51831029e010827b005200e425a91ad0fba44a43f48725014e1f7c8968749099a2fc45ec8ee504f603940108729083e0d62053c0a707c20d7c88d85c513fd00e6014827b004201045f58c17064a160c636402980521bdc072402984f60084020830906d20bbc08c84b5235a1fa439287e10e4211943ee87cd0f0613340a081430052104c76180390c9a307422c868f033a186420c44138826306a177c02104f612d4184804101ca0da417791ad0fbe44b43a484cd17e22f64772872907de107e3f1858506de2baa177d1ad0fba44a4266835f014e0c1c17782c286d32fac60b832506d21ca2184c169096a0104010827b061246b43f0872108ca1f7c89687490fba1f343c184cd07c22fbc2bf8a21143e0c4c6b086d10c9a03e430c819d08b21a3c0a184198ad6016c1d381c124750c265f5857f0611104e192872887c3046408b89fe814f029c50643bf89663b9213dc0e50042010413d8c7506ee1f7c3a483bf1afa31c21dfc6f318310da62678c6286cf1bcc072427b896a010401080e504f631d48d683670662320c3ef81c918321f7c8968d150e92080c3f487250bbe2c42198c4b5008200841988c7486cf09ec7cc435f944244ac60e427b8082008413d835f0562094c18a84b5235a1f7c1fa8c8286bf12d4020802104f60cc68d687df0e9212d43308bb684f731e413d830982d2286213dc4d3061103960728021190903960728021008231d45f7815f89a20cc432b835f090a09ea072c3b1077e057c1b3802106d20d0c1f0831d04a60ad402b80e5096a1d4c328857287c3008425a91ad0fbe1fa43a4872508663a8c5db436987c214b407984b50c6e46b41b48a0c87c312d431b8a0d08a227c21dfc15f004230642ee8c80876300840208c7482bf05a41b3802102be28741cac4b50c6d057e01084d1008212d450c815f0dfa31da1b3c02106ce0e1460c436782d212d401083670c6e28721b3c4d10042) (ReplayFast.packedGroup 6 0x12cc99142058de60ccc25a932301623d7c2bf810d0c422fda0f1ca270bd229120d3c1110022078c37e81a71485078e08880a70022078c100ca41148634dc51741e38de6291419a84b5051e41e20e4cc8d095a32ca0e2cc8b095a32c20d3ca27099e069623a8a2e833b12cc2578a32817f0a4c1b540a7967e004405381110dfa06745c684b309a613c405f87df062a0a4a0cec6f713da134437e89eb08ea278a05fc4b30fd502ee14987de814f00440888b8b09d627a40ce870309a6029c05d85d30a1a03848f3826f05d609dc05f84b509e2088c3ee40bf896a1faa05dc4d301760ce412982b1096a13c43ee87df199e1d2456e80a916fd02ee26984b50afe13c405d80bf169106764f486f309a60c540ce857f09e21f7c0d281a709ee34dc5a441a789a6067427887df0e9215fc5be8b511aa60b3c38a8f5f0f622e120d2c4d3033a13c43ef87490afe0c545a7825305620fd45be80a915b5067625984af16f9055e33c801c822300447cc4029840e08141fd4011805200440b48b5881772b7456c8645159d00460b4801100522e9a032c3f31ed635b201fc0650b161f92008c011005200fa04aca87151247e4548403f817602542758169004200fc38680a50ba60804275870d0042143430981a50fc21c8461b8c331d862f7a01fc03f0e1902ee37780bb099e05a425a85e509e1025601081a709d207140b4811104a60d2c3648147033a0c74263877102ae02541fe41a7804205a425a819d063a069c57f84cf09e21f7c3a480a91859069e0b484b506961b240a38bdb18422be419680a903c60c3c3a38749045e1f7c08684f107fa122c1c3419d833a30e20d2c4b506ee1a24278419d984a0934616415d8232193422b41038bd23092008c0290206004401084cf096a13ac0b484f10fba1f7c891874909b630c4054819d1605004608180290021055e2538dae802312d40088169099e30f423a8c30820700a405dc169184900a60148b3f064e12d4182840b064e00a42c18bb880e7160c5e14029805201cc01084b5060a040c0ae81c9034e1f7c3f487490e4a055c04880bb0ba60694100c57d042102ee263831d09d21b240a380bb080107260ae8103096a069c3ef87e90e9244b4392911d0e7e29ac2678201077e08941f785851692072456a420181fa2df20aec10302ba0e145c3410382060d3c34382d080e700a403981a70fbe1d2488e80fd16f106961008377034a1f7a100c2950b062dd20d3c4b509e20ddc2678b6a834b1fa43a48725034a4472039c02900e6040e08884b502061d2488e8a6b099e13c43f48725034b03f439f8b48820712d43c987df0a1e040a039c07306ba2e2a081c73f168d01ce0398fb10f7501ce25a838909e2133c5b9402980e600a205dc771038a0ff40f88095824610fa039c021012a02ec18e8073098e0c1425a834b0d920c9c1a78147007e1ca424584cf20020d5404887910f261e5c3a487770f1e447427a80f3082a20bc11e81e30f12092c17e82011b7902ee343828c812b0c1425a832708160c1425a832705860c9c2668583191101ce18284b5064e0e142c182c3099e323a014c029017500fe28680a50ba6337c03986330dde13a41a58111034e0b2c01f87e480e70294214403f814a174c18e82150326038435881e90aea00fa014c0290dde15446564029805208e41a784eb0e1a01cc29880a5034a0254114823f1582040c5404229864e09cc8cf80fd0f2e1e3c1bb8c9e834b0b041b440958b8217842988327012a08fc2c18bfd1576062418c40958a620c9c13982a3233e03cc07e86130f222ff42d587790f062aec0d2822b045202ac16d81a3021a025211cc0730472133c3314239860a12d41938475090e08f458e4073864e01cc267871280e701cc65741118696044205dc0bb0471067626385d3096102ee05d834f09d61c2c35e8020817706741938b31047a02ea0cec305052e182c0ce4297864e2c6c11e827304d703f46454239870a0c9c11c8c9b196209362678474817709cc07e8cb0807f158401f8471087602ea11cc305096a1aa4161419d8a2217a458d415d86ee1f743ef91230e920e043f9911c8207133419282fa81eb3c5c7a440df897a037a03ac00b00e9039603e8079003d015e135831f00ae02942e9914901ca1bcc0b484351981039613580570a1a02942e980e5063e452407a846f0d5617e469790ce81eb1c2c072c26b02de015c18f80a50ba64524286821101ca337c2be8277033a0932072c26b063e015c052850d0ba645240b786ef04221554997863b0d62181c3f2405784d6039441280e502d209ac0ae80f50206039402b819d0dde0a9c6c78239052e069483986b720ed08e611c8a8a85b302843f7410381ea067408182cb049b41cc1538297034a2a2c3468ab882070394385833d028e0574135831f0d8e094c26c857d15a607a412682850daa18cc10880930142040a126c0f301ea067461a8359049a1e4c20f8b62849b0c9c1ac85830f26107c63742398b062ae207ac26b02ba062407a862f058224cc17f40f584d603940ae80f5052e0a9c38584e9067a06240a3831f049a337c11c80a115a60b6414280351a86034c45f42d9a3820b62126c6d504990a9e5ab8b771146160a126c26b02ba062418f832d07d230ac637873f054e1e4c048874904990fa62c18c34852f2f74451829681eb)) (q (ReplayFast.packedGroup 6 0x1a7c6ad80152382492401d80db084e1e9c0a0401384c2038409187af0186068c00b84eb00260b04036869b0d4e163c2ca81ff0046095c6af88fd0a0604dc07592e3050101b616080c30346009c03687e501ce18ac6af825d0d7604dc971814e804f0b0466d922f0e85004e13080e10186048c0d18825002e0d1c11882e300260bc435a86a71c32376a009c26101c20d1c0618123034608c4171810d002e1bbc41281690d0e13ac0928503007e004c01391c1025211e413985930d5648a482f812b208e02543998a98825707247ec4129884e0f2c069823101ca14f4171900519dd04963d781a3068e357c463812b024a17c407381650c624582091c4eb02d21c2426384b10b9a098407080170c5e0c7441280c30d0e0d1c94581430472067435b82c10d6a1a7c111827b02ce126c265812301b2034c1fc412382460a14079814520be057411b869706ee070c09487de82bb30441c28c508247098413a88791d7e417c1fc81ef082a13d43ef874902ba0a8c08c812304822ba213dc5032382067c1424223884e0f1a0a2c14508ca1f8440f419d84c2038427581690e12131c0a18239068e12c42e680c32516171c00b862f063a209422486031c3204140ce81ff8d36163c12e8022833b067427584790d7637540ff419d884e166403f83ca82870984070834709d605a438486c7028e0c7426384b10b9a030c94582fd03da171c00b862f0d0e357c6d285fd0ac2076408681250ea6028c35b82c10d6a06740a1928d03de028c06c83f883df036c0a0c41509ea417c3ef87e10e9211941518141208e072685290b71b0242e20cec0e507160f320a7c2c1004e068c23c8693029e3432020c1d1008105ee8b68203163d059616b823082b7407c22990f482531d24151412382322f5a06bc171207a08d204bc5910b2e008a02ac1c90469005e00b8020804f0bc404b401784c203840618017089a13ac23d81690e1a131c13080e10e16048c0a38347063a11440d1928b1aca05ec84985cd0a0600fc0868129099a08648e08285039e07340ff83830be2039c2ff8801085e0ddc3ee87e90f9a1c9422b8455004e1054111905f17ca1cfc609402789d611ec0b2802701ae42348888f910606442a013c56709d611ec0da84e902b6148c013819d1f8601547c541659e5a42cc8568359074e109c60940278ace13ac23d81b509d2056c291819d03de01547d580271e11015604180551036103c0b28f2683df3d8c7c18a571f1d059601384b51c3e1452094c26101c213ac0b4870b0aca059400b844d04c2038427581690e1a1c2c0918451068e4a2c281812882f718cc31680e7046904a618e91c119a205ea091c26101c2030c13080e109d605a438584e90e1a0c741488017089a051c0d1803f052e0b2c941827b04a6048c09487e503da07bc00f85f10a2600d46db847b03420a9c0dd828500760f3482f8a9e854f00f406d83cd20be105427a87df0fd21d2439282a3208e0d6460942a3950a35f454c429789d61c2c0d1870d063a0d1c412817b04e6094c224429585e2095c073823285231b24342428fa1e6114c80d428d8b22077213bd0491a8d09ce281928b1bb509be827853d037509361b28d6c802f05a400b423d8fc21194820423b847603f43d08abc847705541878a59149a191452e423981860d1c0ff81c9846245548a9857503b1061e0cc8836825b079c18d8b06802f005c0964041926608c200bc02109d61c2c020826101c213ac23d81c9002e05ee26390930c6618b407381fe802f030c0d1803f06de0c742748347028e1b542e685c7047205ec2f88d43030e140c11d82f1002d05ee18e86d50b9a171c11c80c3034600fc1b784c7068e051c011859b04ae005c0518503091a05ec25083f8802f04348e082850502005c0e68f91188e12545844239847217c40ff42398186068c01f84e9068e051c011823904ae088a01fc067007d08e6051880f1a8e209a111d1c1050a0a0400b81cf039a0f3a0e4c4eb08f60984070836f082a036421384f503821f7c3a4815d09d2131c1a3819d21261ebc01a8d4320bd06762e6852120bd057662380a91611010613080e109d601040c2870a822307b420440e181c20444053801102ba1bf40ce8501096612bc37b81c8833b044400880a701c2057411182530dfa0afc18a819d235a3cbc52142238222004405380e104561bdc0aec22302b908ae502815f1489057618a822b02ba094c158823909663cbc8d642398456008425a91ad148629043ee87df22461d243e38d33146a02a46ba852f13b905760ae8a3502be28020aec4cd06ee10c43ee91230f9a1d74523815d141508ae18a822b096646b43ef837b089a13ac23d813523f2280408c8365202908ae3798a42845328cc05489da844712d4280421588ea327a070c011014e038451b84b506664c8c0588c90834f15fc60240e1822203840d3416182c246fc08683991815038607080a6840b134c2bf847517f9071626984b509e21f7c3a4857f17fe02a457940e1840a0384259833309a64c8c27880b10fbe0edc3e040e1838a081c0588c990082029417283330d8e14342e980e106ce10a4319826f096a479c16c82eb1ebe09dc086931705221f020e2c2070162134c25a84f10fbe1d2458d80a90389081e1998370840b081410380b109660ccc7af810d0c421f02103c2050666) (q (ReplayFast.packedGroup 6 0x3841a484eb08f60a5446586131e02167401c8055a09e049201cc013006a034c708826f028100d62138152802f13ac385836504c2038419d80070026005c01a817100a2035c27e91c1019a1a542f1403584a60c542e184fd1bb5005e275870302ba0984070811b002e00d4066807f022500d600b811b021e004c003867f09d61c0c0ae870b06ca0984070833b062a451c01a8f9b046a08cc05580c905e20fec7b7828100c603cc25a8038806b0574263815f051a16dc011803504ae20041c78280802f046c08780070cfe13ac381815d098e1c2c1b2826101c20cec18a8013002e077403580cd00ee034c02a811102960fac1fd83f91aca3dbc25088fd0502008c07985790bc2018c25a8013228e098407084f10fba1f8489180d508ca047c0d34063896a018a08dc10f09d60984070800708f6046c2d18f93046a0304066932c8237043c00384eb0e160d94009914708f6046c0a284af09da1f7c3a4823a821f001c275870302ba1c2c1b2826101c2109c06c80d1021e0774089cf9b0469043e13080e1038213ac385836508f6168c827905f025101b63a482031485018e3fd8a44800f13ac148826101c2043c0c2870d062a0d9403187850c420fc4093812f000e2032031c26101c2043c27581850e1a044c1b2831509ca004c031806d0902055c2cd854b209237e412a874d002a463c0d086c282af044c18a84e5030a005c0ee80cd00ee034c8f5811107d6007c21d846708d21d3477a406d80c60984070810f09d606143868365069201fc0ee8597052a01b206ec4b514860c4c4a2406d80c6098407084eb0522043c0c2870d06ca01fc0ee8597084e044c25a831509ca0d2406e866d087219540ab806d08d5055e031826101c213ac148810f030a1c341b2807f03ba165c1a483150226037433685270caa10e421384b507721e94036c3fb021a02440ab84d31ebe13c4167806c82af12d4009815709e2133c39185e71455055e3ef823d07ea28ca06ec63501ba294c49b827e80c70984070810f09d6061438683650026018c24085a302a6046c092c4b50249054e2d184eb090212d406c904f024b272c10281c480c7018c28d84eb04c2038408781850e1a0d9418a8427024a41246fc80ad04aa00540d083fa824b018c213826101c2043c27581850e1a0d94009812304aa04941fd8f6f0aa60a0c079810500fa12d4275870d049a036c05589cb09a600e6991803909e1049621380d303420e341e54123884e1474275870d096a0d9418a801314a603cc0918db307f60244069824d02a61d243ef84f109a6272a091c6130aaa0fcc091406384c2038400984eb021e0614386831506920d94031811309ca351c092852701ce10e4235847109020ecc0ab412586921ba4336812482af09840708013062a0d241b2806309ca061429385ef01ce457c12b843907c211ac238861307760fec1268dc1028303cc091ca5f038a2732089c5f10ce6149a087c4eb0e060574385836504c2038408781230226205c0ab80cd0b360772089c25302ba131c1b2833b1c46044c31680d1003a19e40ec82308247094c26383650676109c089815f02ae014414c85b70559044e129815d098e0c542248e230c5a007433c91190045001e0d08006821f044c275870302ba131c13080e102460504087859b1f3615c411a928d01a203241fc414184c20384275870b06ca044c09181410e06131c18a8013002e0594066807701a6036408883fb07f20fac7b782810e9a08d48ad932482cb13ac385836503b90506009826101c2168c0a0904f01a603641374141a2ba051427687dd0fbe1d244e580d501522972091c11309d61c0c0ae84c70e160d9413080e10026109c091807f051a057c2db8035004616d432083d10af637cc0b24123822613ac381815d0e160d9413080e106760c5400980630282059c236928f02460fca0b3c4270716167408dcd6d01a609ba089c4eb0902109c381815d098e1c2c1b2826101c20a44009811300fe0a340af85b702fa00d401185b904ae1844012845b02f219c432084eb0902046c18483cb015615ec0b2c16502ce1a842018c0082cf12d43d18a3482cb12bc0b284d30d424c8c276832f0fbe158c57a4165893a13b43f087210d1e29020afc07f051a109c0a7d187029d044e27587030226057628c851b0909044e13080e109d61c2c1b284810e06131c089815f06760bc4119411386ca044a0a0c26101c2004c275870b06760d9438184c722ba051427687dd139605740a082f102bf388c21386d507f6032411a415d89d61c0c263870b06ca098407081138676044a0a2ca7f157a2afc46789c882273e4c8aa8427028a067c08983cb019a034c11883fb1ede24ca089c38b0226053e88c85f2828b109c051807d07f6072c1e54063a436376c1788063046100161a4825307aa1dc40b8805103da001477a414389d611ec84d411f827e045c08f81190f86282a0a0d1291d4e2a0a09bce430fbd04a60948a9a8257134428b401380260082094ca7b02be2a92092c1d90465048e21383cb012b034c29e406d9f2e1f7a013c1dd01b247a200bc07b0319004e00b826101c213ac0b480130a620ad412988250e120c7426384b10a3e1122009c01304c2038406181230346043400b86ef104a05a4343834709d6061c0cc85d71bae02b4013823105e20b8c49982850d6e) (ReplayFast.packedGroup 6 0x16e40b28d1510521e0438180070032059c05d816e8333000c386412da0be07746b6812c81430c6c17e83ad0ab602840c640f580ae39740814089a10a0eac1d09086801703d4044800a831b0b8469d414b824a1d9409540738756063202bc14b00ae05ac4fc405780ae2e9c194807280af05b40a540038006015a0c7c003041506360018d3e8303000c0c04187800638020c2c00322ed05ee0018cbe82f3000c2114171800632d20b7c0031405059e00189f682cb000c51e4161800628ea0afc0031869055e0018ae282a7000c5da414b80062f220a4c003179905160018bce8287000c59541418006295209bc003158904ce0018aaa825f000c561412d80062a72095c003192904960018b88823f000c63d411b80063292089c003180d040e0018cbc81ff000c51f40f58006315a06ec0031981035e0018cc6818b000c629400b80062eaa004c00b0012037406240518cee0142058cdc5059e08ba056c2df1f29029e2a781d10b3d02260018e9f189100d601a850b21a900d630987d70a16435a010c0f50042442c1d590ec80430ebc837401389ca044a008c4d7260500160818b588007001400181690026134400880ff174d000e00889f90026134400881370026134425a80210022000c5e9812515ca0c3c5de80891aa62f0a009c011006a2f52008c441002200d425a843d0e921e4c3ef84f1099e2fe439d80a702d2004a053c03509e500462208010813f02948b44011861612d40018035087a03ec3a4809f0fbe13c42678011083a28b2008c0350255000e06b80a7002202b40018ea30e6e1e4a001c0ad09a2000c0538011087a1d243ef84ed16a902b600180a7002200d45b9843d099e1d243ef80b08007029c0b480ad014e004426886a509da0cd425a86830006308206bc169014d02b60538169006a029c008843d0e921e4c3ef82f9186213cc2764003800610f2053c0ad014e035c4fc84d1087a1d243ef84ed145d02b60538035002628d405380d7006a27ec25784ed1d1e1f7a053c0ad102a029a058c4ed16fd02b605680d7095a20545de40ad81ae02b40588206815b00d464780ad177d0146366846a806b00140288035177a133c07fc4b509e21f7c3a481bc80a300d408d8ba6806b008425a843d0ea220b402886831da20b5471f817f006a03fc68a85b903f2479c58e403580a212d43418327087a1d243c9873b09de129401a811f0dde32e4521841d1815047e3778b8c80a3046c0288261023d014601a811b0dde30e201ac051096a325c01a843c80a3014421684cf1915005e19480168237046c0108169025e02940038019025a12d44fc857f173904b6097811b004202940f38317042616e437984b5061610f4496812c80330cfc09985f1003104be379812e826f11d45e1412f8dee0014097816913f22b945e9831109a62f443028bc28267079c18b916905ca183a08dc6f301ae04cc00880a7096a27e4199811b264504ce37b812f825a397474f8cac825b05a407d830b096a027c521405f80be04ca094c0cd0169049e2e99002824b02942e9831f2291048e0f189e8823f30b474f8ba6823702c45de41138dd211aa032c1b500c904461788330821f12e41d8408f8576023a080c4bb1ae9038628e83e081bb028409640d784c2038206ac6c70db10306150829c817f0c6c2ab40bd829219f205dc61d04cd02b618584af0202027e269813709e1023e1a48d2481131d1c3a490d100db44a4891852880c70d141574055a19207e484c40519ca61d243ef848907ed0106207844e80730db41494017864a2822009c4d30939001e364834914da0c6c052800705ca0d42003c0a5002e04b4003801e800b0084275826101c2004c002816f0636079c19d82f5014a0b943b140358e92133c8e84005802613ac002816e804f19940b840058026001437b8315004e00d48a38039008212cc0288cbb06ee15fc3ef82931819014625986370429010665c8395199900e65218a3706ee02ec11540358026001437b8027006a134c01c8ccd08ea32c201cc013000a009c37b8035066e00e400986f7006a010418a80be8083134c23a84b30afe2ff201cc4d3165e05843aa8749015232ba01aca43148a13440d24027800a1bf40098f98800b0014010401783da02f41ec809f011d001e060928a800b001c009826101c2005c1a4802704a600d4228817100a20acc7b484fd261a379c0a58004806b009c12984eb000e11ec00980350e1a0c541b28539096a00e43ef87490082413c06980d90a7a015413f404188c22aec23a80a914b500d600b84eb00263a5a013c26101c2005c1a4801309d600d474b870d06ca010401340559ede0fea020c18f03ae07542a680cd0081009e009800704c2038400b84eb006a3a5c38684b500721f7c3a48365062a0d241488295004e02ac06080d1019a03240fd81dd05fa35940568089161a46c477a80f30286015499182cf02a901563a4801300da03740fe822913ae47e44ea402784c2038400b80350026001c2758e970e1a12d401c87df06ca08d42f8915f004e166c29180910e920fb40bd403986ee199c27840358026005c27580071d2e1c341b28035062a11ec01c851900c6033495f927f00a9018e003801709d6098407080131d2e1c3418a836500720d2423d823504621bac17882770eea048c00a812524b6413a01cc01304c2)))) (q (q (ReplayFast.packedGroup 6 0x11c021805881130f24022808901863cec7a18f27081a3c72044c3c9008a02244a4910f075643c2090c3c9008a43bc886839d2201046e378800281df03f407740758316204c03a41138a0e000a088c16d0005040e18f81cf012e172467b402180420f4402240ff808a168c01040fb808a168c28381fa81af1d0406b40f585ca0c7c36386d5042202b40888555206618b420240ef985a327c65885dd195903760d38c2c81b32b04546819f158d035e08f84bf04a205545078c33059e3712068c3e71685031e08f805703fe12fc18581590e961e043e480c704fa16bc16a8ccb04d232c2063cc3702ee30ca062c4a108761b9400f40c39e0a3c1c1ce8f02814307147bc83e31ef5023e1ba804580920114609404982da001a022c04906520112032c7490f262062024c041142901162c18c4a808305ac003403f8df6000a013c6f5000d004625f87c70e92354c07e843105a60f7c3c5400d801e0282003c007022600440b08115065e0034095819d09ba16fa008c1690021003602b801101f60c540038113007e0d94013800c807f0c4c0ce400d8eaa0032013c19d098244b436987490406001c089832f0d7e0fd4125870f03ea091c0a14011800e044c0af832501ad003607791be800f004402b800702be0c04006816101ea0122003c00d02c200fc06e84df000e04941998011033a015c3718048801b009c006803f8dee0112006c00d024a004402b815f064e16a40ce400d804e004402b800d02be000c0ce80c300920314190810d020616a4260808f027a0b547688e3f038604ba013c0dd002205a40af80d903390046008812902c100460ce84c100ca057c35f825301a2051c08d810312a205c400881250186031c0a180ff0656037416e8665004e04bc095803f0482135484b81211f5a010485040ff80ca057c0ce81470236040c12980d112a205c40088125018e050c26082610512059c36f82dd0cca009c097803f0482425c38883530b0642842b3854102dd0046032815f04a6034419380ff025a1904332801101b904b61a180d1234103fe0ce8833224603fa094c0650e79046e00180c481ff0fd41ab831b02850196001806481f705a40b04049833a015c07d81610092003472d87472252052a024c19d00ae01240af40fb80ae05a40af819d1cb616b43a480dd0f26068c17c80c3024903662d6805681a303640b380d102be036615c80458206000c02240d1833a0c1c068816101b203d608682ed01df137409540d981b2015c0ce80498092046a06cc003069e0b7438640d181a2068c0618125064e035e2c1811a81a306741838003069e04340f1870d00ae0aec09784c11cb616a476880fb027a1d2c16a81c304c903160bd8d3702350116032804500ad01960b48161001a0ac4129831502f60fd43aa814a808b39740bd4043826a04c407f80ee803b074c2d1400d82da001e032800702d2067406e822d02c1001e006812f003a001c006804505721a6c335869d00863dac8274065800e1994022c19d003a03d2021c1c701b20604094400d856e003415b8003000e1c0c36b869b0d3a077406c81fb01890036003833b1d6619d41ea86e9019a08cc0ee81d50a9e0762005c4c50005001e1b2801d00ae05b40018169000e00740058209068205ec0c081610982396c71f874704960b5489482a9053604340b88e150a4e0372005c16d000645fc18b80c9229216e407d83c302f5001e164800b06c6001a005c34125ed001e1648149001a001c022816d000600741a0812d059208c406880cd00ca07740ea856d008606440cd87031a1a0a1c07d86af001501962ed80651ada3c4c0c38f3480cb04dc0a08437026501161a08231029200340d0800702da000c00e80d1019a035c1fd81d50b723bc40328045034a04da06bc63903ba3bc41fd400782da000c0b485e1068200740f3802f22921da48ee85b90336467405580071bba051406b4149a0ae0bc412c880904f104b60a48157086e054a00ec01d040a05b4001816905620d046ab82070dd2082c905871b00ce1c0c34e869b0259082e37480030cd61c0a103c253056205a4102816d0006379c3b9920a840b0c54129801d0b260ac40b68003040904b61e6812c840b094c77a40e387ca038c418817883ff03ec02b41fd8b9a093a0fdd0bd218e0ea4865404f8636013c108419386360b640c9804f809e08320f7c2b30b0105163a7814483830c9c0e041ed8ba2484a0f1c70d0a621c22002c0051875075e1a280930d8a18920e8c34506bd07265438a8f1a6e30e20e2d0bf21920f947be41c1865227120d3cc9f033e32b20c2c2f70a69047e08f818502da30620c2cc71030a14b4642418598e2047c0c286f5190106160d38a1d06523bf40c241bd860a0d6a0d3c16b023d069607983c2833f026c087c19f02d628bc2ee8d7d01fa29143a587c90de2043c521419f8006046c182817b02034b5430d88290f9204020cec00302f504863c8845f06b10066183812105da00643c9417f82fe057c0bd86fd020505fe0bf8c370df630e20bfc7010dfe33220b7c60109f219620b3c0030e11059684290f1044e3eda08cc2491e5903fe23183db095500e615a82530f2200e43c940bb8a3216ca04fc1170232281200cc48325e9001e001809f01fe16e426080070b621d140b3400783ce0c5c052820d02fe000c07f8313013e) (ReplayFast.packedGroup 6 0x1141be847d08ba00ac22286ca80573f547e3802b1fe90266045854f0026074c05780030a9615347a68f511e2207e41318445008a0262026c54f0026074c07a80af0006152c2cb85950a3a06d47a480a1211a44340c1875b0bf60134887926f1f7e076c31482890ad2480c88940a1a1c23d2403c90f4811702842a78013015e06d400181d301ea165c2a5806f8116060c3ad85fb00dd022e04590e480df000c0e980130b2e06d406385950b2e004c0e98003036a01bc077804d01be271c10c81af035615a414480e901a903be8418079210d03a628e804d2406037e07d90e6818f3ce47a08f25018e169410c89c68143165c397400383a6165c0018013215a428c79580a1243a403409d872f1fad000e06f85950a9a42dc28480030e1a0af40c740df8a0a023e2ca808e818f031c7a08f251f3e3d3a063c07901f6013484340a19e5601e4853408f8006031a045d0f900f23d32022c049000e165c04785950af60114159805701161bc40b580a1195a28bc06f8cae814330dc61c84bd0c3a1a42045c2b30116015c003816b185a1f6c27f408b8566015c0208c2d145e058c65840458082001c2cb808f0b2a30b45fe8a2f008a1bc4657830701fd01165fe8cad011632c2021c509000d004e2a58597000e004c08f804307c601140e98104808b001c1f18415020a034c0504043808a165c009811f082a023407480d3008503a62a584c88087001c0808042811b141c00340458026047c003854b008a105428380d3099101162cb85190026047c0468007082a0a1c0b6816b01b63094513826b01220ca40614043808a001a009c54b0a9e15342cb85950a32040c20a800707f60f740da8013005a034c06480e90a0e3c2478e80431e4d004e003841507f6034c00980458a0e3cea009c007082a0fec0b5816d092206d40228101072247b407786cf0192001c0b680e90a0e1c14009905302ca14ca080c0850a0e436a077c0072316005407781ff0a0e3fa2077c05901de0402081c54b082a001c1fd85970a32034c081918b23da0054082901d1fda04ec79f41058112141c7ab40e98a0e034c0744103820601d40428f3e8207437c0448f46820330e45218caf037a302a00ccc2d003232ba07fc1e1191503ee03c808921f503d60579191006e3ce2077c2b30505034661c8c37185a040461940a1838a034405040eba21a43e41cb902081d3429485680891e59038e4f0881881c30b7c94340d782b6444a06ad0eb21fa01e47a940cb8ae20d8205bc009016d031e1b2870c818b4054861845321a5030e18281508183047443c9174817f0c340fe40ad85d6399405640bd851e436a04ec39b02f101c61cd8378808b01c4022408d882e0112044c3ab0089021e1d4804480df01bc0224085874a011203dc3a3008901e61d0804480ef0e7c0224075873a0112028c4e500a101ce1d480e2805b00b403940698a560382005c00b02f90166005909280970cdc08440478cba06b2021c1f90a8a086c122877d0ef61ff42fd8138807715bc2af402f861a19c4304932507b21b3200dc23f16f1002600185090006141c093800309f6002406680d300160c7c363802f003601ec03b807f018a01140c29141041a012c0e681fa803700bc00184fb0012034c0b6803f00160c7c363801b008600ec1658047042607a40f580bd01ca01a2023c03f000605b4004801b008600ec16584fb02d6002c18f86c70b921b5405e8d4b008e398414082570cf60164034c0450b4607ea02cc79f264d011e069820d01f601e406540438012034c001816d007e0c7c03e803d0422063457080fa8077002400d84a3000613ec06680d302da00fc00586c700760bc417581e903d6061406586cd01ca10e403085a308da0a9433c81e5059a19ec07a90b480770b9418f8213041a1da436a8e6105e60304138829f08d611b403080c48037000c27d80d305ca002c18f86c700760414075801b011900be00186f10012000c0b5816d00d600fc07780d6801f10ac80a40098016044c01082ef007e00242b8859d0b36003c9968015005e0c7c0c492fd020618b4447402f801e044c0048021000600fc093839301b6024408886f1018d003e089800b00420bbc001803f001215c42cd81110b3a05ac3788127063e1b1c270838d0086011c00780bd0a5617240818221017e4902007c00f005e04c406d80751012032c1a6914104bd011e089800300160084177803f001215c42cd838d0b3a05ac093831f020e011c017810500ea036a023c00309c2002c36380bd01d214ac0f580468087044c001800b09c20084177803f001215c42cd838d0b3a049c3638043017a128c12c852b03d6041c023c1032305010e08980030016008401f82ef0b3a05ac18f802f032e036c03a830d0daa0212004c11307920114004810703fe1aba004c31f0016010c08983c9008a1b74001802105de00fc2cd856d023203fc0b581f3031213ec0238009046a3c5402c805d80ba2db202cc0af1f7e43d4846879921c1002600480c901d6161a023c11300160f240228069024e1b1c255808701a9010e089802100160bbc01f83c90b3603fc093932f0312010c36a800b00060c7c363820f09f60612021c11307920114005802105de000c01f859b265e03fc97e82b3024e06242b681b500d204640b586f103e61b1c24c86d519be027406481210112)) (q (ReplayFast.packedGroup 6 0x840018097020e03e4042804900824cb403381d5058e07fc01b8f6901260264015403784b60104031814d22aa00ae0298ff68047149400080b28037037c2a583bd007601e2006c05100aa010c04683c7011a013402a804300be01fc35a802b00b642b4024800d138615bc2a5854f00b24434057870503f206dc3748949221d003602a805f0086023487090ad009a00ac02d856b0d6a01fc04d82cb04c20a2400687051f260024887849f043a02bc01181b70a9200dc249400d80aa017c03f86b50596021c04680d500360d1435c91d7001a271a015c08d0231003600680430055017e021805f011a3d2202fc08d008601ac042405180860234863404d811a010c87a40238ece06cc846401d811a125c00e401fa69a0ca45254007811a00040da808700410006003808d000201540638084803703547b8400780820154046800100860f1c02a801f00a201340da804301a60fec07d91cb078a126c1eb858d00be00ec047800107ba006c1b280070e0a174c24f80cd016a018401e401b836a013402183c501a603ec24d803b07ae163400f805107f6472c02f80230b72023c0008049018a01c400487051a860b7c19180ad05d2294c07983c31872328400d868c80e3175c08d8053219d017e0da83d7094e126c021808f026a017c06680ed03a2012402987050ba6127c0f88071016a03fc84f40719b6e0a7c36d80ba80c302f404e80d680a306d4021800100a2023400e804d0076034c94680fa80a3023400e8001088500f66198083193d00d66d48c3080530c4c1828c38803f01540008043001a02341e3400d8086007c00680cd0469007e2a591e8801b039c0454007804e0744165400180aa001c0da800d000202340dd400d8ae203ac1e083d70b1a284a003c08d00aa001c06980c70041001e02a800107723dcc7994005803e0144251870502ba041a000c1b500aa001c00080c7000a14641c580b9001a16e443c84b701d612841ec808d00424adc0728e6100820954078826d053e04d2006c0c7001900160da8055018e001400380230aa600361e0808d013d001605b8004800f031c05b85710a9e008c002c3d7223221e407d40018002015406381b5009202340208095001202940388d6d00c200f4003802920064bc41ec800d0b72172c002909d01123dd40399094800b15dc191803505561064086801b000a30e41e187bd01fa18fc517401b8b06006a01ac34d004e00d4050823f186d025604a802080e3015406380a507f603bc0e580710469001e0638006813f034c010409b83a60b32042c3c9010902260219098810f1474704408382ea160a026c54b0099020624185bc80b304440e991a700b20b3203dccb10b0630ea03bc09f1806045451b4075999a32bc0088a4280bb28dc0878a4080ab023400e40538092048c002809b0bb100c618282ec803b00c400e804300aa03347b981128063010c010801d0842010c010801d019a3f0c0438fb6803b0154021805d00ee018400e8089006200f404081b500a6040c04187310f4e445c04390f080a7034c02a40318112007402e810b043601540298105037601d42ac81af0ece465401880d3020500c60188b0f21d901d6021805d00aa47ac03b405d80aa3dcc02a805d014e0074044804300f601d482990db036e101c2b58fff0b1101d6021807b00aa0174053801d011201d406081b700620ffa02ec01d015615c42b682351e2a017200ec05500860474065801d218d0476044804300aa01dc8f58043015642b488581bf043615d411a910f104229c486381cd0361032e02186b5218d015602a80430042032c042405580860084042857100aa01bc021802123da0212044c043211a42140439091023a42140448f731e4d00c62a481f700610476842811900ea422208cc0432119044e7db8fbb00ea3efa085d0b3010e4292082c10520d900ae069802a821309741868130820b021c829403187ca00c2081cf83010e3e2a050cb9108ee2dea042c0a1010a3cec03a8f42810b0284042808921b5027604e88311c1904060748f9c81ff06dc84040358aee3c0401a407ba15242b403a90a480ef01dc87090db00f643b203bc0ff21ea01dc88540ff80ea021c87f40c1815e01d482c40078182001a07dd175000d03d608e800681df07b400340eba2f6001a074c4e1000d037e239800681ab138c00340c7884a001a05fc4fb000d02de2618006816702dc0b94099a57e08d2047c007098615b410b91190bed022e00384c30ada053a03cc411000d01c60668d6c80df1acc35a800e80ab168c001859a809b034c1e04045851606e2019c3f31cc235b2015c4c9023d004e7b780be802312ec07e843109ae045c19b841b23c2042c2ae87550eae193c3a487c708ca1f3c1f68447027e11540088547006601e403887190c45000e00980430006152c864802b0086000c0099098805706d42a580130006010c2a780af03f200ac3af877f0eb617ec28c859703aa47ac2ca8045043e0912022c9c70432090c1a780450332141c84640458b4a4302015d0bb00aa02ca001c0030a12023a001c00303a6004c2a7854b0b2e06d405780f500de0134045801303a6487401587ab1e7100ae1bf808b0026152c2cb8519013200ac075813b1fe100ae009804d243a0264045854f03a603d405780030a9a165c2ca8537036a060c0fc8761232e) (q (ReplayFast.packedGroup 5 0x37c00180e90002047c25f8d7d00161e440ef83d31915002e40c8002800f00140018305007e0ca4000811f09fe015c0038e07269a160c01c8bfc800f000c70383291816326415a8cf300962e32001c003008228bc00784bb01fa16bc0138a448007001c0078041145e12ec0008009023e3c8c351811b148900060008049001630e400185b90f7e0f0a005c00100920104507801100aa002c01f8003001200040248019119e30945ef8aff185a004c054838b0e8e01b400640198092000c021800b007e015406f811b24f2171c004800118622c0c187835b17c2004c1868023152601fc04b802080231b3c000817e801700040248c3302360004024800b002200d400ac11701fa02c2008c001001f01240208a0e801700040248041001600fc508400b80020124005803f185d002e08b811b00121b3c00080490022125458140018002046c020800b060a0124194858300f6137c2dd8c8b01c6178467980ab046a2de2000c0030b72000401380070652033c00b40018002000c2dc83050092010400a8687007a27f403a82e71489000600080d30031000600185b9009201043828001001e007415d81ff0cbe0f0c00bc583195d000600d8001000616e400b401b80aa037c07480490082010c28e808500420e34382803b008e1a9c084401980aa037c07480030b72009405b804900fe01f438280eb0942006c00b8001005e357c1628032802f2aec23b8ac8800702340014015860a0124020805d01ba354c3a38751225220b48958cb9044a32da007c2c10039002e517852d1489001e0208200800b012402080dd06e60172001c0b700820154021911907820244069808501f2000c005800522ce001c996801500ce003c159801700ee006402e4017809200a40684007809202dc021911900aa0f0406980f90006002c00291670e0a008404b80a3012203d4254848f005e0404034810d0c26005c0034019810200c200bc049008203f400c8a2e800f01240208a5f1872005c0614005816e010c88c80550782034c07c80030016008404280a30192024407a83d909220124020802b071a0fac3b780070b3a0724002802d059603cc82480e10382030a016c0490b3a0b2c6fc402b808601541e080d300420214024932d002a019c037800701b1000e02180550782034c01080850146400c1ee8049020e4c6c001802b005a4cb4033806f059a003a016c055071a128c0d0402b820e010c02482c5008a433485e80f70a863f7c785853f1fa5000e02180550782034c010900301464c6c08380c901ea12a424780b72232012404b9167000600bc16390cd217a07fc7ef802d1e15000e021805522ce) (ReplayFast.packedGroup 3 0xa01246168003002a00140248001004e046c61b8c391a6e30b2000c08d017e001400180010092047c6128c33187612fc1e981df0e8e11fc57f800907690016003800500060ca4024802700f5001600080030652047c27f8057001a35f423f800b0f262c740048049000a1c7400b4005800e00040018329023e13fc02b800d1afa11fc0058791225244ac58e81a9012209440798009009e06541728193060a003c002804900f6094c18d8049068a169c56981e90d9a075a007c00300aa010c03f81ef0566036c59180ab01be10ac00f400d80ca000a003c00306520c146c28055000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34144 : (runProg 6 (evenMask 217) (s34144,get4 s34144 0) p34144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,Z7312,(R u1 Z3 1)⟩,⟨Z1117,(R Z5251 u106 106),Z1117,Z1117⟩,⟨(R Z1976 u98 98),(R Z5692 u106 106),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2895 49),Z6386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4296,(R (R Z7584 u28 28) u83 83),(R Z191 u76 76)⟩,⟨Z1356,(R (R Z5359 u56 56) u120 120),Z1356,Z1356⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5811 u56 56) u120 120),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3049,(R Z6536 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z478 14),(R Z4486 u106 106),(R Z7777 u44 44),(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),Z5462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6000,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3309 128),Z6702,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z894,(R Z4662 u106 106),Z894,Z894⟩,⟨Z1770,(R (R Z5573 u56 56) u120 120),Z1770,Z1770⟩,⟨(R Z2649 u56 56),Z6150,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3566,(R Z6993 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7372,(R u65 Z32 65)⟩,⟨Z1160,Z5283,Z1160,Z1160⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5725 u103 103) u106 106),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2965,(R (R Z6424 u44 44) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),(R Z4338 u103 103),(R (R Z7641 u28 28) u88 88),(R u72 Z285 72)⟩,⟨Z1393,Z5379,Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R Z5841 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨Z538,(R (R Z4539 u56 56) u120 120),Z538,Z538⟩,⟨(R Z1552 u78 78),(R Z5493 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R (R Z6807 u28 28) u83 83),Z3333,Z3333⟩⟩,⟨⟨Z933,(R (R Z4696 u56 56) u120 120),Z933,Z933⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨Z2678,Z6198,Z2678,Z2678⟩,⟨Z3635,(R Z7088 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3958 u56 56) u120 120),(R Z7506 u88 88),(R u65 Z67 65)⟩,⟨Z1212,(R (R Z5307 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2144,(R Z5754 u106 106),Z2144,Z2144⟩,⟨Z2999,(R Z6460 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z332 72),Z4382,(R Z7697 u28 28),(R u72 Z332 72)⟩,⟨Z1454,(R (R Z5404 u56 56) u120 120),Z1454,Z1454⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6608,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4573 u56 56) u120 120),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1590 93),Z5520,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6072,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,Z6848,Z3433,Z3433⟩⟩,⟨⟨Z999,Z4732,Z999,Z999⟩,⟨Z1862,(R Z5633 u106 106),Z1862,Z1862⟩,⟨Z2752,(R Z6250 u28 28),Z2752,Z2752⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4246,(R Z7539 u44 44),(R u65 Z118 65)⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨Z2225,(R (R Z5789 u103 103) u106 106),Z2225,Z2225⟩,⟨Z3030,(R Z6498 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R (R Z7741 u44 44) u98 98),(R u1 Z414 1)⟩,⟨(R u93 Z1485 93),(R Z5436 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z5964,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3228,Z6654,Z3228,Z3228⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4622 u103 103) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),(R Z5551 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),(R Z6118 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z6907 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1042,(R Z5227 u103 103),Z1042,Z1042⟩,⟨Z1934,Z5662,Z1934,Z1934⟩,⟨Z2787,(R Z6354 u88 88),Z2787,Z2787⟩,⟨Z3760,(R (R Z7241 u28 28) u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7323 u83 83),(R u65 Z19 65)⟩,⟨Z1139,Z5256,Z1139,Z1139⟩,⟨Z1986,Z5701,Z1986,Z1986⟩,⟨(R u113 Z2927 113),(R (R Z6402 u83 83) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4306,(R (R Z7598 u44 44) u83 83),(R u65 Z232 65)⟩,⟨Z1360,Z5367,Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3054,(R (R Z6544 u44 44) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4506,Z7785,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1505 29),Z5467,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6006,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z6741 u44 44),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z920,(R Z4670 u106 106),Z920,Z920⟩,⟨Z1791,(R (R Z5577 u56 56) u120 120),Z1791,Z1791⟩,⟨(R Z2653 u56 56),Z6158,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3589,(R Z7009 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R (R Z7491 u83 83) u98 98),(R u1 Z37 1)⟩,⟨Z1170,(R Z5289 u103 103),Z1170,Z1170⟩,⟨(R u72 Z2071 72),(R Z5731 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2973,(R Z6432 u83 83),Z2973,Z2973⟩⟩,⟨⟨(R Z298 u78 78),Z4346,(R (R Z7653 u44 44) u88 88),(R Z298 u78 78)⟩,⟨Z1409,Z5384,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z5845 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3090 128),Z6580,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z555,Z4547,Z555,Z555⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z6048,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R (R Z6818 u28 28) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z954,Z4706,Z954,Z954⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z6206 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,(R Z7099 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R Z7514 u28 28),(R u1 Z89 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5312,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2159 u44 44),(R Z5769 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3006,(R (R Z6468 u44 44) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4388,(R Z7707 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1463 u76 76),(R (R Z5413 u56 56) u120 120),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z5869 u56 56) u120 120),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6616,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4593 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5525 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z6080,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,(R Z6856 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z1008,(R Z5201 u106 106),Z1008,Z1008⟩,⟨(R Z1866 u98 98),(R (R Z5643 u56 56) u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2769,Z6258,Z2769,Z2769⟩,⟨Z3710,(R Z7202 u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4251,Z7543,(R Z139 u83 83)⟩,⟨(R Z1330 u28 28),(R Z5332 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2237,(R Z5794 u103 103),Z2237,Z2237⟩,⟨Z3034,(R (R Z6506 u28 28) u44 44),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R Z7745 u98 98),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5444,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z5976,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3242 128),Z6662,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5559 u103 103) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6126 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,(R Z6947 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5673 u106 106),Z1943,Z1943⟩,⟨Z2807,(R Z6360 u28 28),Z2807,Z2807⟩,⟨Z3764,(R (R Z7250 u44 44) u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R Z7337 u88 88),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),Z5265,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z5711,Z1996,Z1996⟩,⟨Z2942,(R (R Z6410 u83 83) u98 98),Z2942,Z2942⟩⟩,⟨⟨Z247,Z4318,(R (R Z7612 u44 44) u83 83),Z247⟩,⟨Z1380,Z5371,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6552 u98 98),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4516,(R Z7800 u44 44),(R u12 Z515 12)⟩,⟨(R u29 Z1509 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z6014,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨Z925,(R (R Z4678 u56 56) u120 120),Z925,Z925⟩,⟨(R Z1812 u103 103),Z5584,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2664,Z6180,Z2664,Z2664⟩,⟨Z3614,Z7039,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7495 u83 83),(R u1 Z41 1)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z5295 u106 106),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u45 Z2084 45),(R Z5737 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2987,(R Z6440 u83 83),Z2987,Z2987⟩⟩,⟨⟨Z320,(R (R Z4356 u56 56) u120 120),(R Z7663 u88 88),Z320⟩,⟨Z1440,Z5388,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R (R Z5849 u56 56) u106 106) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3094,Z6588,Z3094,Z3094⟩⟩,⟨⟨(R Z559 u76 76),Z4556,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z6056 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R (R Z6832 u28 28) u44 44),Z3359,Z3359⟩⟩,⟨⟨Z960,(R (R Z4713 u56 56) u120 120),Z960,Z960⟩,⟨(R Z1844 u44 44),(R Z5618 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2714 113),Z6216,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3656,(R (R Z7111 u44 44) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4216,(R Z7523 u98 98),(R u1 Z99 1)⟩,⟨(R u29 Z1267 29),Z5318,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2206,Z5778,Z2206,Z2206⟩,⟨Z3012,(R Z6476 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4398,(R (R Z7715 u28 28) u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1469 29),Z5422,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),Z5899,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3181 u64 64),(R Z6630 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4604,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5530,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2553 113),Z6088,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z6860,Z3458,Z3458⟩⟩,⟨⟨Z1031,Z5208,Z1031,Z1031⟩,⟨(R Z1870 u98 98),(R (R Z5647 u56 56) u120 120),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2779,Z6270,Z2779,Z2779⟩,⟨Z3722,(R (R Z7215 u83 83) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4262,(R Z7550 u44 44),(R u12 Z156 12)⟩,⟨Z1344,(R (R Z5336 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2241,(R (R (R Z5798 u56 56) u106 106) u120 120),Z2241,Z2241⟩,⟨Z3041,(R Z6514 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z455,(R (R Z4456 u56 56) u120 120),(R (R Z7750 u44 44) u98 98),Z455⟩,⟨(R u93 Z1493 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5984 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3293 128),Z6674,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z830,(R Z4648 u103 103),Z830,Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6134,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3514,(R Z6952 u44 44),Z3514,Z3514⟩⟩,⟨⟨Z1091,Z5238,Z1091,Z1091⟩,⟨Z1960,Z5678,Z1960,Z1960⟩,⟨Z2831,Z6367,Z2831,Z2831⟩,⟨Z3774,Z7267,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7354 u98 98),(R u65 Z27 65)⟩,⟨Z1148,Z5279,Z1148,Z1148⟩,⟨Z2032,(R (R Z5721 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2957,(R Z6418 u83 83),Z2957,Z2957⟩⟩,⟨⟨(R u14 Z267 14),Z4328,(R (R Z7635 u28 28) u88 88),(R u14 Z267 14)⟩,⟨(R Z1384 u28 28),(R Z5375 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3082,(R Z6560 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u12 Z522 12),(R Z4528 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),(R (R Z5481 u103 103) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6022,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z6795 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z929,Z4687,Z929,Z929⟩,⟨(R Z1817 u103 103),Z5592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2674,(R Z6190 u28 28),Z2674,Z2674⟩,⟨Z3619,(R Z7084 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3910,(R (R Z7502 u88 88) u98 98),(R u65 Z62 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5302,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u106 106),(R (R Z6452 u28 28) u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z325 u8 8),Z4370,(R (R Z7671 u44 44) u88 88),(R Z325 u8 8)⟩,⟨Z1446,(R Z5398 u106 106),Z1446,Z1446⟩,⟨(R u45 Z2335 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3098,Z6596,Z3098,Z3098⟩⟩,⟨⟨(R Z563 u76 76),(R Z4560 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5514 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z6064 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R Z6840 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z992,(R (R Z4720 u56 56) u120 120),Z992,Z992⟩,⟨Z1852,(R (R Z5625 u103 103) u106 106),Z1852,Z1852⟩,⟨Z2734,(R Z6242 u83 83),Z2734,Z2734⟩,⟨Z3680,(R Z7131 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4226 u106 106),(R Z7532 u44 44),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5324,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2214 u44 44),(R (R Z5784 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3021,(R Z6484 u88 88),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4410,(R Z7733 u98 98),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1476 29),Z5428,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),Z5956,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3198 128),(R Z6638 u44 44),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4614,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5538 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2575,Z6102,Z2575,Z2575⟩,⟨Z3465,(R Z6865 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R Z5218 u56 56) u120 120),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z6282,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3739,(R (R Z7231 u44 44) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4278,(R (R Z7572 u83 83) u88 88),(R u72 Z174 72)⟩,⟨Z1349,(R Z5345 u106 106),Z1349,Z1349⟩,⟨(R (R Z2290 u76 76) u106 106),Z5805,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3045,(R Z6524 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4466,Z7771,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1497 93),(R Z5456 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),(R Z5992 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3300 128),Z6690,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1735,Z1735⟩,⟨(R Z2626 u83 83),(R Z6142 u44 44),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3536,(R (R Z6982 u28 28) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z1108,(R (R Z5243 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1972 u98 98),(R Z5686 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6378,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3799,(R Z7275 u44 44),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R Z7313 u44 44),(R u1 Z6 1)⟩,⟨Z1119,Z5253,Z1119,Z1119⟩,⟨Z1981,(R (R Z5694 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2901 49),Z6388,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4298 u56 56) u120 120),(R (R Z7589 u83 83) u98 98),(R u1 Z195 1)⟩,⟨Z1357,Z5362,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3050,(R Z6538 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4494,(R Z7778 u44 44),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u128 Z2478 128),(R Z6002 u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R Z6738 u98 98),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z906,(R Z4664 u106 106),Z906,Z906⟩,⟨Z1787,Z5574,Z1787,Z1787⟩,⟨(R Z2650 u56 56),Z6152,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3572,(R (R Z6994 u44 44) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7374,(R u65 Z34 65)⟩,⟨Z1164,(R (R Z5285 u103 103) u106 106),Z1164,Z1164⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5726 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2968,(R Z6426 u83 83),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z286 72),(R Z4340 u103 103),(R (R Z7644 u88 88) u98 98),(R u72 Z286 72)⟩,⟨Z1396,Z5380,Z1396,Z1396⟩,⟨(R u109 Z2323 109),(R Z5842 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,(R Z6574 u44 44),Z3087,Z3087⟩⟩,⟨⟨Z550,(R (R Z4540 u56 56) u120 120),Z550,Z550⟩,⟨Z1553,(R (R Z5495 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z6809 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z934,Z4698,Z934,Z934⟩,⟨Z1824,(R Z5601 u106 106),Z1824,Z1824⟩,⟨(R Z2679 u120 120),Z6200,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3639,Z7089,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R Z7508 u88 88),(R u65 Z69 65)⟩,⟨(R Z1222 u8 8),(R (R Z5308 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2153,(R (R Z5757 u56 56) u120 120),Z2153,Z2153⟩,⟨Z3002,(R Z6462 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u72 Z334 72),Z4383,(R (R Z7698 u28 28) u44 44),(R u72 Z334 72)⟩,⟨Z1457,(R (R Z5408 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u109 Z2357 109),Z5866,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6610,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4576 u56 56) u120 120),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1591 93),Z5522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6074 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z6849 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z1001,Z5193,Z1001,Z1001⟩,⟨Z1863,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1863,Z1863⟩,⟨Z2754,(R Z6252 u28 28),Z2754,Z2754⟩,⟨Z3697,(R Z7152 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4247,Z7540,(R u65 Z125 65)⟩,⟨Z1327,Z5329,Z1327,Z1327⟩,⟨Z2231,(R Z5790 u103 103),Z2231,Z2231⟩,⟨Z3031,(R Z6500 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R Z7742 u98 98),(R u1 Z415 1)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z5966,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3232 u64 64),Z6656,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4624 u103 103) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5554,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2587 49),(R Z6120 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z6910 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5228 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨Z2801,(R Z6355 u88 88),Z2801,Z2801⟩,⟨Z3761,(R Z7243 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R (R Z7332 u28 28) u88 88),(R u65 Z20 65)⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨Z1987,(R (R Z5703 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2933 113),(R (R Z6404 u83 83) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4308,(R Z7599 u83 83),(R u65 Z233 65)⟩,⟨Z1374,Z5368,Z1374,Z1374⟩,⟨(R u45 Z2304 45),(R (R (R (R Z5819 u56 56) u103 103) u106 106) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6546 u98 98),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4507,(R Z7797 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5469 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),(R Z6753 u28 28),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨Z921,(R Z4671 u106 106),Z921,Z921⟩,⟨Z1799,(R (R Z5581 u56 56) u120 120),Z1799,Z1799⟩,⟨(R Z2654 u56 56),Z6162,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3591,(R Z7016 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7492 u83 83),(R u1 Z38 1)⟩,⟨Z1171,(R Z5290 u103 103),Z1171,Z1171⟩,⟨(R u72 Z2074 72),(R Z5733 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2976,(R Z6434 u83 83),Z2976,Z2976⟩⟩,⟨⟨Z300,Z4350,(R Z7654 u88 88),Z300⟩,⟨(R Z1410 u83 83),Z5385,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2328 109),(R Z5846 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3091 128),Z6582,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z556,Z4550,Z556,Z556⟩,⟨(R u29 Z1557 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z6050 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R Z6821 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z957,(R (R Z4709 u56 56) u120 120),Z957,Z957⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u49 Z2687 49),(R Z6208 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3645,(R (R Z7100 u44 44) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4202,(R Z7516 u28 28),(R u1 Z90 1)⟩,⟨Z1254,Z5313,Z1254,Z1254⟩,⟨(R Z2162 u44 44),(R (R (R Z5770 u56 56) u106 106) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3007,(R Z6470 u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u72 Z383 72),(R Z4390 u103 103),(R (R Z7712 u28 28) u44 44),(R u72 Z383 72)⟩,⟨(R Z1464 u76 76),(R (R Z5414 u56 56) u120 120),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2382,(R (R Z5870 u56 56) u120 120),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4594 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z6082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,Z6857,Z3454,Z3454⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z5204 u56 56) u120 120),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1867 u98 98),Z5644,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2770,Z6260,Z2770,Z2770⟩,⟨Z3715,(R Z7203 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4254,Z7544,Z141⟩,⟨(R Z1333 u28 28),(R Z5333 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2238,(R Z5795 u103 103),Z2238,Z2238⟩,⟨Z3035,(R (R Z6508 u28 28) u44 44),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R Z7746 u98 98),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z5978 u83 83),Z2435,Z2435⟩,⟨(R u128 Z3245 128),Z6664,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4640 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6128 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,(R Z6948 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1077 93),Z5233,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z5674,Z1947,Z1947⟩,⟨(R Z2809 u56 56),(R Z6362 u98 98),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3765,(R Z7251 u98 98),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7345 u28 28),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z5271,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,(R (R Z5713 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2946,(R (R Z6412 u83 83) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z255 14),Z4320,(R (R Z7614 u44 44) u83 83),(R u14 Z255 14)⟩,⟨(R Z1381 u28 28),Z5372,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),(R Z5827 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3079 128),(R Z6554 u98 98),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4520,(R Z7801 u44 44),(R u12 Z516 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5478,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R Z6766 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z926,(R (R Z4680 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1813 u103 103),Z5585,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,(R Z6182 u83 83),Z2668,Z2668⟩,⟨Z3615,Z7054,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7497 u83 83),(R u1 Z42 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5296 u106 106),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u45 Z2090 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2990,(R Z6442 u83 83),Z2990,Z2990⟩⟩,⟨⟨(R Z321 u8 8),Z4358,(R (R Z7667 u44 44) u88 88),(R Z321 u8 8)⟩,⟨Z1441,Z5389,Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R Z5852 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3095 128),Z6590,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4557 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z5508,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z6058 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,(R Z6833 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z962,(R (R Z4714 u56 56) u120 120),Z962,Z962⟩,⟨Z1849,Z5619,Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z6218,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3661,(R Z7113 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R (R Z7524 u44 44) u98 98),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R Z5319 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z5779 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3015,(R Z6478 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4402,(R (R Z7716 u28 28) u44 44),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1472 29),(R Z5423 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R Z5915 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3182 u64 64),(R Z6632 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4606 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5531,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),Z6090,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z6861,Z3460,Z3460⟩⟩,⟨⟨Z1035,Z5213,Z1035,Z1035⟩,⟨(R u45 Z1873 45),(R (R Z5648 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,Z6272,Z2780,Z2780⟩,⟨Z3733,(R (R Z7216 u28 28) u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4266,(R (R (R Z7567 u28 28) u83 83) u88 88),(R u12 Z161 12)⟩,⟨Z1346,Z5339,Z1346,Z1346⟩,⟨Z2273,(R Z5801 u106 106),Z2273,Z2273⟩,⟨Z3042,(R Z6516 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z459,Z4458,(R (R Z7752 u44 44) u98 98),Z459⟩,⟨(R u93 Z1494 93),Z5452,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5986 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3294 128),Z6676,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4650 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5565 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,Z6953,Z3517,Z3517⟩⟩,⟨⟨Z1095,(R Z5239 u103 103),Z1095,Z1095⟩,⟨Z1964,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1964,Z1964⟩,⟨(R (R Z2834 u103 103) u120 120),Z6368,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3793,Z7269,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7355 u44 44) u98 98),(R u65 Z28 65)⟩,⟨Z1154,Z5280,Z1154,Z1154⟩,⟨Z2035,Z5722,Z2035,Z2035⟩,⟨Z2958,(R Z6420 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R Z270 u8 8),Z4333,(R (R (R Z7636 u28 28) u44 44) u88 88),(R Z270 u8 8)⟩,⟨(R Z1385 u28 28),Z5376,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3083 128),(R Z6562 u98 98),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z524,Z4530,Z524,Z524⟩,⟨(R u93 Z1531 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z6798,Z3327,Z3327⟩⟩,⟨⟨Z930,(R (R Z4693 u56 56) u120 120),Z930,Z930⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R Z2675 u120 120),(R Z6192 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3620,(R Z7085 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R Z7503 u88 88),(R u65 Z63 65)⟩,⟨(R Z1200 u83 83),(R (R Z5303 u56 56) u120 120),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2122 109),(R (R Z5749 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u106 106),(R (R Z6454 u88 88) u98 98),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u72 Z328 72),Z4374,(R (R Z7689 u28 28) u98 98),(R u72 Z328 72)⟩,⟨Z1448,(R (R (R Z5399 u56 56) u106 106) u120 120),Z1448,Z1448⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3102,(R Z6602 u44 44),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z567 12),(R Z4564 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),Z5515,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,(R (R Z6841 u44 44) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z993,Z4722,Z993,Z993⟩,⟨Z1853,(R Z5626 u103 103),Z1853,Z1853⟩,⟨Z2742,(R Z6244 u83 83),Z2742,Z2742⟩,⟨Z3682,(R Z7138 u44 44),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4228 u106 106),Z7533,(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z5325,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2221,(R (R Z5785 u56 56) u120 120),Z2221,Z2221⟩,⟨Z3026,(R Z6486 u88 88),Z3026,Z3026⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4414,(R (R Z7734 u44 44) u98 98),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2396 45),Z5958,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3199 128),(R Z6640 u44 44),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5542,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),Z6106,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z6866 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R Z1039 u83 83),Z5220,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R Z1920 u103 103),(R Z5655 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2784 u120 120),Z6286,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3756,(R Z7232 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4280,(R (R (R Z7581 u28 28) u44 44) u83 83),(R u72 Z179 72)⟩,⟨Z1353,Z5353,Z1353,Z1353⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5807 u56 56) u120 120),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3046,(R Z6526 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4470,Z7772,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1498 93),(R Z5457 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5994,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3302 128),Z6692,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4658 u56 56) u106 106) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5569 u106 106),Z1736,Z1736⟩,⟨Z2628,(R Z6144 u44 44),Z2628,Z2628⟩,⟨Z3545,(R Z6984 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z1109,Z5246,Z1109,Z1109⟩,⟨(R Z1973 u98 98),(R Z5688 u106 106),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6380,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3800,(R Z7307 u83 83),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3818,Z7314,(R u1 Z8 1)⟩,⟨Z1127,(R (R Z5254 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1983,Z5697,Z1983,Z1983⟩,⟨(R u49 Z2902 49),Z6390,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4300 u56 56) u120 120),(R (R (R Z7590 u44 44) u83 83) u98 98),(R u65 Z221 65)⟩,⟨Z1358,Z5363,Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,(R Z6540 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4500 u56 56) u120 120),Z7782,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5464,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2479 80),(R Z6003 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z6739,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨Z907,(R Z4666 u106 106),Z907,Z907⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,⟨(R Z2651 u56 56),Z6154,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3574,(R Z7002 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R (R Z7489 u83 83) u88 88),Z35⟩,⟨Z1165,(R Z5286 u103 103),Z1165,Z1165⟩,⟨Z2067,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2067,Z2067⟩,⟨Z2970,(R Z6428 u83 83),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z289 72),(R Z4342 u106 106),(R (R (R Z7645 u44 44) u88 88) u98 98),(R u72 Z289 72)⟩,⟨(R Z1407 u83 83),Z5381,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2324 109),(R (R (R Z5843 u56 56) u106 106) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3088,(R Z6576 u44 44),Z3088,Z3088⟩⟩,⟨⟨Z551,Z4542,Z551,Z551⟩,⟨(R u29 Z1554 29),Z5496,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R Z6810 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4700,Z941,Z941⟩,⟨Z1825,Z5602,Z1825,Z1825⟩,⟨(R Z2680 u120 120),Z6202,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3641,Z7091,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4190,(R Z7510 u88 88),(R Z87 u98 98)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5309 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2156,(R Z5762 u103 103),Z2156,Z2156⟩,⟨Z3003,(R Z6464 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z352 u103 103),Z4384,(R Z7699 u28 28),(R Z352 u103 103)⟩,⟨(R Z1460 u76 76),Z5410,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2358 109),Z5867,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6612,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4590 u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1592 93),Z5523,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6076 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z6850,Z3437,Z3437⟩⟩,⟨⟨Z1002,Z5194,Z1002,Z1002⟩,⟨Z1864,(R (R Z5639 u56 56) u120 120),Z1864,Z1864⟩,⟨(R Z2757 u56 56),(R Z6254 u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3707,(R Z7154 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4248,Z7541,(R u65 Z127 65)⟩,⟨(R Z1328 u28 28),Z5330,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2235,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2235,Z2235⟩,⟨Z3032,(R Z6502 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R u1 Z420 1),Z4436,(R Z7743 u98 98),(R u1 Z420 1)⟩,⟨(R u93 Z1487 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z5968,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),Z6658,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4628 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5555 u56 56) u120 120),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2588 49),(R Z6122 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z6918,Z3498,Z3498⟩⟩,⟨⟨Z1065,Z5229,Z1065,Z1065⟩,⟨Z1937,(R (R Z5668 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2803,(R Z6356 u88 88),Z2803,Z2803⟩,⟨Z3762,(R Z7248 u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7335 u88 88),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),Z5259,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1989,(R (R Z5704 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2934 113),(R (R Z6406 u28 28) u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4314,(R (R Z7605 u44 44) u83 83),(R u65 Z239 65)⟩,⟨Z1375,(R (R Z5369 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5821 u103 103) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6548 u98 98),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z512,Z4510,(R Z7798 u44 44),Z512⟩,⟨(R u29 Z1507 29),(R Z5474 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6010,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z6754 u98 98),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨Z923,Z4676,Z923,Z923⟩,⟨Z1800,(R (R Z5582 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2662,Z6170,Z2662,Z2662⟩,⟨Z3595,(R Z7017 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7493 u83 83),(R u1 Z39 1)⟩,⟨Z1173,(R Z5291 u103 103),Z1173,Z1173⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5734 u56 56) u106 106) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2979,(R Z6436 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z314,Z4352,(R (R Z7660 u44 44) u88 88),Z314⟩,⟨(R Z1411 u83 83),(R (R Z5386 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2329,(R (R (R Z5847 u56 56) u106 106) u120 120),Z2329,Z2329⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨Z557,Z4553,Z557,Z557⟩,⟨(R u29 Z1564 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6052 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3355,(R (R Z6822 u44 44) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z958,(R (R Z4710 u56 56) u120 120),Z958,Z958⟩,⟨Z1834,(R (R Z5613 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6210,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,(R (R Z7107 u28 28) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R Z7517 u28 28),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5315,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z5772 u106 106),Z2189,Z2189⟩,⟨Z3009,(R Z6472 u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4392 u103 103),(R (R Z7713 u28 28) u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1465 u76 76),Z5417,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2383 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6620,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4596 u106 106),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1604,Z5527,Z1604,Z1604⟩,⟨(R u113 Z2550 113),Z6084,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z6858,Z3455,Z3455⟩⟩,⟨⟨Z1029,Z5206,Z1029,Z1029⟩,⟨(R Z1868 u98 98),Z5645,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2777,Z6262,Z2777,Z2777⟩,⟨Z3716,Z7206,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4258,(R Z7546 u44 44),(R u12 Z149 12)⟩,⟨Z1335,Z5334,Z1335,Z1335⟩,⟨Z2239,(R Z5796 u106 106),Z2239,Z2239⟩,⟨Z3037,(R Z6510 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R (R Z7748 u44 44) u98 98),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),(R Z5446 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5980 u83 83),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4642 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6130 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,Z6950,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1082 93),Z5234,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨(R Z2810 u56 56),(R Z6364 u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3767,(R Z7252 u98 98),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R (R Z7346 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z5273 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2030,(R Z5718 u106 106),Z2030,Z2030⟩,⟨Z2947,(R Z6414 u83 83),Z2947,Z2947⟩⟩,⟨⟨(R u14 Z256 14),Z4322,(R (R (R Z7633 u28 28) u88 88) u98 98),(R u14 Z256 14)⟩,⟨(R Z1382 u28 28),Z5373,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,(R Z6556 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u12 Z518 12),(R Z4522 u103 103),Z7803,(R u12 Z518 12)⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z6018,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨Z927,Z4684,Z927,Z927⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2669,(R Z6184 u83 83),Z2669,Z2669⟩,⟨Z3616,(R Z7082 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7499 u83 83),(R u1 Z44 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5297 u106 106),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2993 u106 106),(R Z6444 u83 83),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z322 u8 8),Z4364,(R (R Z7669 u44 44) u88 88),(R Z322 u8 8)⟩,⟨Z1443,(R Z5391 u103 103),Z1443,Z1443⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5853 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 Z3096 128),Z6592,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4558 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),Z5511,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z6060 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,(R Z6834 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z989,(R (R Z4716 u56 56) u120 120),Z989,Z989⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z6224,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3672,(R Z7129 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4223 u103 103),(R Z7525 u98 98),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z5322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),Z5780,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3017,(R Z6480 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4406 u56 56) u120 120),(R Z7720 u28 28),(R u72 Z392 72)⟩,⟨(R u29 Z1473 29),(R Z5424 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z5935,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3195 128),(R Z6634 u44 44),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4608 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5535 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z6863 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R Z5215 u106 106),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1894,(R (R Z5649 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2781 u120 120),Z6274,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3735,(R Z7219 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4274,(R (R Z7570 u83 83) u88 88),(R Z164 u8 8)⟩,⟨Z1347,Z5342,Z1347,Z1347⟩,⟨Z2276,(R (R Z5803 u56 56) u120 120),Z2276,Z2276⟩,⟨Z3043,(R Z6518 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4462,(R Z7769 u44 44),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1495 93),Z5453,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5988 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3296 128),Z6678,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5566 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z6138,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,(R (R Z6971 u28 28) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1105,Z5241,Z1105,Z1105⟩,⟨Z1966,(R Z5684 u103 103),Z1966,Z1966⟩,⟨(R Z2835 u120 120),(R Z6374 u44 44),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3794,Z7270,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7357 u98 98),(R u65 Z30 65)⟩,⟨Z1155,(R (R Z5281 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2041,Z5723,Z2041,Z2041⟩,⟨Z2959,(R (R Z6422 u44 44) u83 83),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z276 72),Z4334,(R (R Z7637 u28 28) u88 88),(R u72 Z276 72)⟩,⟨Z1390,Z5377,Z1390,Z1390⟩,⟨(R u109 Z2320 109),(R Z5837 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3084 128),(R Z6564 u98 98),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z525,Z4534,Z525,Z525⟩,⟨(R u93 Z1533 93),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6030,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6799 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z931,(R (R Z4694 u56 56) u120 120),Z931,Z931⟩,⟨Z1819,(R (R Z5594 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2676 u120 120),(R Z6194 u98 98),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3632,Z7086,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3931,(R Z7504 u88 88),(R u65 Z64 65)⟩,⟨Z1203,Z5304,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5752,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2997 u106 106),(R (R Z6456 u88 88) u98 98),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z329 72),Z4378,(R (R (R Z7690 u28 28) u44 44) u98 98),(R u72 Z329 72)⟩,⟨Z1450,(R Z5400 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2337 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R Z6604 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4565,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),Z5516,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6068,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R Z6842 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z995,Z4730,Z995,Z995⟩,⟨Z1854,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1854,Z1854⟩,⟨Z2743,(R Z6246 u88 88),Z2743,Z2743⟩,⟨Z3689,Z7139,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4238 u56 56) u120 120),Z7536,(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5326,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,Z5786,Z2223,Z2223⟩,⟨Z3028,(R (R Z6494 u28 28) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z406,Z4417,(R Z7735 u98 98),Z406⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5430,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2397 45),Z5960,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,(R Z6644 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4618,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 Z1639 128),(R Z5543 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2577 49),Z6108,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,(R Z6867 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z5221,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨Z2785,(R Z6350 u83 83),Z2785,Z2785⟩,⟨Z3758,(R (R Z7238 u28 28) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4286 u106 106),(R (R Z7582 u28 28) u83 83),(R u72 Z180 72)⟩,⟨Z1354,Z5354,Z1354,Z1354⟩,⟨(R (R Z2292 u76 76) u106 106),Z5808,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3047,(R Z6528 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4474,Z7774,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 Z2473 128),Z5996,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 Z3303 128),Z6694,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5570 u106 106),Z1737,Z1737⟩,⟨Z2637,Z6146,Z2637,Z2637⟩,⟨Z3546,(R Z6987 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z1111,Z5248,Z1111,Z1111⟩,⟨Z1974,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z6382,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3811,(R Z7308 u88 88),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R (R Z7320 u83 83) u88 88),(R u1 Z18 1)⟩,⟨Z1128,Z5255,Z1128,Z1128⟩,⟨Z1984,(R (R Z5698 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2921 113),Z6394,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4304,(R Z7597 u83 83),(R u65 Z227 65)⟩,⟨Z1359,(R Z5366 u106 106),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z5815,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R (R Z6542 u44 44) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4502,Z7783,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1504 29),(R Z5465 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6004 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3313 128),Z6740,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z908,(R Z4668 u106 106),Z908,Z908⟩,⟨Z1789,Z5576,Z1789,Z1789⟩,⟨Z2652,Z6156,Z2652,Z2652⟩,⟨Z3575,Z7003,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z7490 u28 28) u83 83),(R u1 Z36 1)⟩,⟨Z1167,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1167,Z1167⟩,⟨(R u72 Z2069 72),(R Z5730 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2971,(R Z6430 u83 83),Z2971,Z2971⟩⟩,⟨⟨Z292,(R Z4344 u106 106),(R Z7652 u88 88),Z292⟩,⟨(R Z1408 u83 83),(R Z5383 u106 106),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2325 109),(R Z5844 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3089 128),Z6578,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z554,Z4546,Z554,Z554⟩,⟨(R u29 Z1555 29),Z5497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6046,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R (R Z6811 u44 44) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z953,Z4702,Z953,Z953⟩,⟨Z1828,(R (R Z5604 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2681,Z6204,Z2681,Z2681⟩,⟨Z3642,Z7092,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4194,(R Z7513 u28 28),Z88⟩,⟨(R (R Z1226 u8 8) u56 56),Z5311,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2158 u44 44),(R Z5768 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3005,(R (R Z6466 u44 44) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z380 72),Z4386,(R (R Z7705 u28 28) u44 44),(R u72 Z380 72)⟩,⟨(R Z1462 u76 76),(R (R Z5412 u56 56) u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2363 109),Z5868,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6614,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5524 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6078,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,Z6851,Z3451,Z3451⟩⟩,⟨⟨Z1005,Z5198,Z1005,Z1005⟩,⟨(R Z1865 u98 98),Z5642,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2768,(R Z6256 u98 98),Z2768,Z2768⟩,⟨Z3708,Z7180,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,Z7542,(R u65 Z129 65)⟩,⟨(R Z1329 u28 28),Z5331,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2236,(R Z5793 u103 103),Z2236,Z2236⟩,⟨Z3033,(R Z6504 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z434 65),(R Z4442 u106 106),(R Z7744 u98 98),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5974,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3235 u64 64),Z6660,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z776,(R Z4632 u103 103),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6124 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R Z6946 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1070 93),Z5230,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5672 u103 103),Z1940,Z1940⟩,⟨Z2805,(R Z6358 u28 28),Z2805,Z2805⟩,⟨Z3763,(R Z7249 u98 98),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R (R Z7336 u44 44) u88 88),(R u65 Z22 65)⟩,⟨(R Z1143 u88 88),(R (R Z5264 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,Z5707,Z1990,Z1990⟩,⟨(R u113 Z2939 113),(R (R Z6408 u28 28) u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z244,Z4316,(R Z7608 u83 83),Z244⟩,⟨Z1376,Z5370,Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R Z5822 u103 103) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6550 u98 98),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4514,(R Z7799 u44 44),(R u12 Z513 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5476,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2494 49),Z6012,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩,⟨⟨Z924,(R (R Z4677 u56 56) u120 120),Z924,Z924⟩,⟨Z1811,(R (R Z5583 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2663,Z6178,Z2663,Z2663⟩,⟨Z3613,(R Z7019 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R (R Z7494 u44 44) u83 83),(R u1 Z40 1)⟩,⟨Z1190,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1190,Z1190⟩,⟨Z2083,(R Z5735 u106 106),Z2083,Z2083⟩,⟨Z2985,(R Z6438 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z315,(R (R Z4354 u56 56) u120 120),(R Z7661 u88 88),Z315⟩,⟨(R Z1412 u83 83),Z5387,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2330 45),(R (R (R Z5848 u56 56) u106 106) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z6586,Z3093,Z3093⟩⟩,⟨⟨Z558,Z4554,Z558,Z558⟩,⟨(R u29 Z1565 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6054 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z6823 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z959,(R (R Z4712 u56 56) u120 120),Z959,Z959⟩,⟨Z1837,(R Z5617 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6214,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,(R Z7110 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4210,(R Z7522 u98 98),(R u1 Z92 1)⟩,⟨(R u29 Z1266 29),Z5317,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2203,(R (R Z5775 u56 56) u120 120),Z2203,Z2203⟩,⟨Z3011,(R Z6474 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z386 72),(R Z4396 u106 106),(R (R Z7714 u28 28) u44 44),(R u72 Z386 72)⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z5875,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z689 14),Z4602,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1606,(R (R Z5528 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z6859,Z3456,Z3456⟩⟩,⟨⟨Z1030,Z5207,Z1030,Z1030⟩,⟨Z1869,Z5646,Z1869,Z1869⟩,⟨Z2778,Z6264,Z2778,Z2778⟩,⟨Z3719,Z7207,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4260,(R Z7548 u44 44),(R u12 Z150 12)⟩,⟨Z1342,Z5335,Z1342,Z1342⟩,⟨Z2240,(R Z5797 u106 106),Z2240,Z2240⟩,⟨Z3038,(R Z6512 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4454 u56 56) u120 120),(R (R Z7749 u44 44) u98 98),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),(R Z5447 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5982 u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u128 Z3291 128),Z6668,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4644 u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6132 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z6951,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1083 93),Z5236,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R (R Z5676 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2828,Z6366,Z2828,Z2828⟩,⟨Z3773,Z7257,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7347 u28 28),(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),(R Z5278 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,Z5719,Z2031,Z2031⟩,⟨Z2949,(R Z6416 u83 83),Z2949,Z2949⟩⟩,⟨⟨(R u14 Z265 14),Z4326,(R (R Z7634 u28 28) u88 88),(R u14 Z265 14)⟩,⟨(R Z1383 u28 28),(R Z5374 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3081,(R Z6558 u98 98),Z3081,Z3081⟩⟩,⟨⟨(R u12 Z519 12),(R Z4526 u106 106),(R Z7819 u44 44),(R u12 Z519 12)⟩,⟨(R u93 Z1528 93),Z5480,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z6794 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z928,Z4686,Z928,Z928⟩,⟨Z1815,(R Z5590 u103 103),Z1815,Z1815⟩,⟨Z2670,(R Z6186 u88 88),Z2670,Z2670⟩,⟨Z3618,(R Z7083 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R (R Z7501 u28 28) u88 88),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R (R Z5299 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,(R (R Z5747 u56 56) u120 120),Z2107,Z2107⟩,⟨Z2994,(R (R Z6450 u28 28) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z323 u8 8),Z4368,(R (R Z7670 u44 44) u88 88),(R Z323 u8 8)⟩,⟨Z1444,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2334 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3097 128),Z6594,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4559 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5513 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R Z6062 u98 98),Z2522,Z2522⟩,⟨Z3375,(R Z6839 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z990,(R (R Z4718 u56 56) u120 120),Z990,Z990⟩,⟨Z1851,(R (R Z5621 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2731,Z6238,Z2731,Z2731⟩,⟨Z3675,(R (R Z7130 u44 44) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4224 u103 103),Z7531,(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),Z5781,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R Z6482 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4408 u56 56) u120 120),(R Z7721 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z5954,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3197 128),(R Z6636 u44 44),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4612,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5537,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2574 u98 98),Z6094,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3463,(R Z6864 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z5216,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u109 Z1905 109),Z5653,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z6278,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3738,(R Z7230 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4276,(R (R (R Z7571 u44 44) u83 83) u88 88),(R u72 Z173 72)⟩,⟨Z1348,Z5343,Z1348,Z1348⟩,⟨Z2285,Z5804,Z2285,Z2285⟩,⟨Z3044,(R Z6520 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z466 14),Z4463,Z7770,(R u14 Z466 14)⟩,⟨(R u93 Z1496 93),Z5455,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5990 u98 98),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3297 128),Z6680,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4654 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R Z5567 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2615 113),Z6140,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R Z6974 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z1107,Z5242,Z1107,Z1107⟩,⟨(R Z1971 u98 98),(R Z5685 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6376 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3795,(R Z7274 u44 44),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7370 u44 44),(R u65 Z31 65)⟩,⟨Z1158,Z5282,Z1158,Z1158⟩,⟨(R (R Z2053 u8 8) u56 56),Z5724,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2962,(R (R Z6423 u44 44) u83 83),Z2962,Z2962⟩⟩,⟨⟨(R u72 Z277 72),Z4336,(R (R Z7639 u28 28) u88 88),(R u72 Z277 72)⟩,⟨Z1392,(R (R Z5378 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3085 128),Z6570,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z531,(R (R Z4538 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1535 93),(R Z5492 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6032,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R (R Z6806 u83 83) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z932,(R (R Z4695 u56 56) u120 120),Z932,Z932⟩,⟨Z1821,Z5597,Z1821,Z1821⟩,⟨(R Z2677 u120 120),(R Z6196 u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3633,Z7087,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3946 u106 106),(R (R Z7505 u44 44) u88 88),(R u65 Z66 65)⟩,⟨Z1206,Z5305,Z1206,Z1206⟩,⟨(R Z2133 u106 106),(R Z5753 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2998 u106 106),(R Z6458 u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z331 72),Z4381,(R (R Z7692 u28 28) u98 98),(R u72 Z331 72)⟩,⟨Z1452,(R Z5402 u106 106),Z1452,Z1452⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5864 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6606,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4572,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1583 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R Z6843 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z996,Z4731,Z996,Z996⟩,⟨Z1861,(R Z5631 u103 103),Z1861,Z1861⟩,⟨Z2751,(R Z6248 u88 88),Z2751,Z2751⟩,⟨Z3690,(R Z7145 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4240 u56 56) u120 120),Z7537,(R u65 Z116 65)⟩,⟨Z1304,Z5327,Z1304,Z1304⟩,⟨Z2224,Z5787,Z2224,Z2224⟩,⟨Z3029,(R (R Z6496 u28 28) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z408 1),Z4418,(R Z7736 u98 98),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z5962,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z6648 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4620,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5547 u56 56) u120 120),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2578 49),Z6114,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R Z1041 u88 88),Z5223,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1931,(R (R Z5659 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2786 u120 120),(R Z6352 u83 83),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3759,(R Z7240 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4294,(R (R Z7583 u28 28) u83 83),(R u72 Z186 72)⟩,⟨Z1355,(R Z5356 u106 106),Z1355,Z1355⟩,⟨(R Z2293 u76 76),Z5810,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3048,(R Z6534 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z475 12),(R Z4482 u103 103),(R Z7776 u44 44),(R u12 Z475 12)⟩,⟨Z1500,(R (R Z5460 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u80 Z2476 80),Z5998,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3306 128),Z6696,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z883,(R (R (R Z4660 u56 56) u106 106) u120 120),Z883,Z883⟩,⟨Z1765,(R Z5571 u106 106),Z1765,Z1765⟩,⟨Z2648,Z6148,Z2648,Z2648⟩,⟨Z3547,(R Z6992 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z1114,Z5249,Z1114,Z1114⟩,⟨(R Z1975 u98 98),(R Z5691 u106 106),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2893,Z6384,Z2893,Z2893⟩,⟨Z3813,Z7311,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34144 ok34144)
