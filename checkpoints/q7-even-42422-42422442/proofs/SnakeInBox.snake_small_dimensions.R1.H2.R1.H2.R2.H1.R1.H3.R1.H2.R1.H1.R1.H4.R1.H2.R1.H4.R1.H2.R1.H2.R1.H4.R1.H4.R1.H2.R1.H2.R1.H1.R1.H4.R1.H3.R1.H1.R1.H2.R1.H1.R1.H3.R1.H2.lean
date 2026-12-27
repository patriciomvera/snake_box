import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839882200670272) (lf 57349) (lf 57349)) (node (lf 3288653833) (lf 954862082686631988) (lf 3288653833) (lf 3288653833)) (node (lf 114912455598217) (lf 10402922544) (lf 114912455598217) (lf 114912455598217)) (lf 16040927441)) (node (node (lf 2885787659) (lf 8265006119719660945432) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 9371864833728054919240) (lf 4362477615) (lf 4362477615)) (node (lf 5704933445) (lf 134149546344456) (lf 5704933445) (lf 5704933445)) (lf 70927023611969)) (node (node (lf 29139004465157) (lf 7822338307344378200092) (lf 29139004465157) (lf 29139004465157)) (node (lf 516147) (lf 1062934733606715404) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 107764488110136) (lf 2056395) (lf 2056395)) (lf 3473723)) (node (node (lf 1269787) (lf 7379508371979579588652) (lf 1269787) (lf 1269787)) (node (lf 12953551032) (lf 13959913552) (lf 12953551032) (lf 12953551032)) (node (lf 15906676901) (lf 1044949469739221040) (lf 15906676901) (lf 15906676901)) (lf 3342709))) (node (node (node (lf 1089541) (lf 1008922877850550356) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9371864822732938641460) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1044942876092203076) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138)) (node (node (lf 112710479093899) (lf 139648178307096) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 882780302345797640) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795)) (node (node (lf 117108525670533) (lf 7822194193255813709854) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 936833944174329870) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 747687701318516772) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 990895282651873420) (lf 9371810775139363586092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 891802896575283236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 3211649))) (node (node (node (lf 11074183301) (lf 9371648634557661675544) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1144024264971190326) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436432399) (lf 1107994370387132486) (lf 5436432399) (lf 5436432399)) (lf 13798732086116386390102)) (node (node (lf 10671480971) (lf 7895981168451274506268) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508531) (lf 828747552714588168) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 828743699055116308) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391773)) (node (node (lf 87421443301523) (lf 9371756724247253647390) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 936833944576983060) (lf 12684992669) (lf 12684992669)) (node (lf 15101296848) (lf 882795695508586532) (lf 15101296848) (lf 15101296848)) (lf 3424599)) (node (node (lf 417827) (lf 7379508373079091216430) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 1130512369261789222) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 7822203197156533583896) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 9371846814931498893376) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 1130537662458789992) (lf 14027432137) (lf 14027432137)) (lf 16376463544)) (node (node (lf 13959807112) (lf 98966515908636) (lf 13959807112) (lf 13959807112)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054145634328) (lf 127554355527716) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3457327)) (node (node (lf 1677910037) (lf 7822338308443889827870) (lf 1677910037) (lf 1677910037)) (node (lf 12819226783) (lf 1130531059885998102) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 882796795020214310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195235)) (node (node (lf 1026919682161262724) (lf 7896107279136445759534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528713) (lf 108862053597232) (lf 4899528713) (lf 4899528713)) (lf 15906480301) (lf 11677319203)))) (node (node (node (node (lf 1138821) (lf 1008911880586788928) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 7527136372163099492404) (lf 7046750217) (lf 7046750217)) (node (lf 8560226109437932765320) (lf 1130512370469748792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130857723298000)) (node (node (lf 11476787339) (lf 7822320290746845429784) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 9371909869724328706120) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 9002749773083725561864) (lf 7852433477) (lf 7852433477)) (lf 3187075)) (node (node (lf 99516071190675) (lf 7896161312436369653788) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 698140415144149006) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 12349079608) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 221195) (lf 98967589650476) (lf 221195) (lf 221195)) (node (lf 680003) (lf 15838961772) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 135248521117744) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 1071964473856475204) (lf 114912724082885) (lf 114912724082885)) (lf 16443662549)) (node (node (lf 11611119757) (lf 711654506655629340) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 85221278965768) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151175) (lf 1062924287440945160) (lf 5839151175) (lf 5839151175)) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 7084333437505344225310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 1130533258372415502) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 8781397866791225835556) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 10551960965571011592206) (lf 9371846803936382615596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 1062939682415673380) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 10200834072))) (node (node (node (lf 1543626759) (lf 9371657641756916432920) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 1144026463994478646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698319) (lf 1130531063778312272) (lf 7449698319) (lf 7449698319)) (lf 17114783975)) (node (node (lf 11745353871) (lf 7379481341585722294300) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 891797947497889800) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 10067378198) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522845)) (node (node (lf 118207768879239) (lf 963857187447685150) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 1130534358286712852) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1044925282094219300) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 1466531) (lf 954858784151748654) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 1130531060959739942) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726091) (lf 864785697394393132))) (node (node (node (lf 1122313) (lf 7084360455804573614104) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 9371864829330008408128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712329) (lf 1130537662727225452) (lf 1712329) (lf 1712329)) (lf 2056435)) (node (node (lf 5570224147) (lf 963856087936057372) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542169) (lf 738675560435449868) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 101166210285606) (lf 1827037) (lf 1827037)) (lf 3375413)) (node (node (lf 3825410069) (lf 9371900839435329765406) (lf 3825410069) (lf 3825410069)) (node (lf 70922862534705) (lf 11007123492) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 1098969577134391334) (lf 7852630117) (lf 7852630117)) (lf 3309929)) (node (node (lf 3691307015) (lf 7896125293534955274286) (lf 3691307015) (lf 3691307015)) (node (lf 4899512329) (lf 127553751547952) (lf 4899512329) (lf 4899512329)) (lf 8523735147) (lf 864790095440904244)))) (node (node (node (node (lf 1138823) (lf 918844280247222307) (lf 1138823) (lf 1138823)) (node (lf 3825508361) (lf 9371810779537410097204) (lf 3825508361) (lf 3825508361)) (node (lf 630859) (lf 1071957876786708536) (lf 630859) (lf 630859)) (lf 1990771)) (node (node (lf 24740957888523) (lf 7896125281440327368728) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 7231871349203642138632) (lf 134704470319301) (lf 134704470319301)) (lf 3260675)) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 1130494775464869902) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 114362497499206) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 1269899) (lf 954857684640120876) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 16510050422) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 8560226100085774745656) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 918839882200645686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 1130517868967493702) (lf 130305886822541) (lf 130305886822541)) (lf 16443416757)) (node (node (lf 112710479093893) (lf 7895918118056491204636) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460757) (lf 698140414741495816) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839052823) (lf 738668407435853838) (lf 5839052823) (lf 5839052823)) (lf 3195157)) (node (node (lf 17044108140563) (lf 95668115193886) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094074925) (lf 1130538755930636302) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 882795691481890852) (lf 17114587295) (lf 17114587295)) (lf 3359055)) (node (node (lf 855771350710796430) (lf 9371864818334892130348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172896167502018) (lf 91269867372582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1621353597059760200) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 7084324427007554584600) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763625100) (lf 14362001462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407054862) (lf 1130537660848177232) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577896681)) (node (node (lf 9597722761) (lf 95667980976156) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730989123407855654) (lf 1044920334828765192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 1107967979624464406) (lf 5839167513) (lf 5839167513)) (lf 3473695)) (node (node (lf 7895918115861830975622) (lf 7896071241543333707806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 1130494776001740822) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1044926379994775590) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 7379562416274619760686) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 11544059948))) (node (node (node (lf 13490004103) (lf 900803493190090776) (lf 13490004103) (lf 13490004103)) (node (lf 855780147877691534) (lf 9371900858127027437632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 90169080578056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 115457138711704186634616894)) (node (node (lf 14161207443) (lf 7822284264148849655836) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 137998104920076) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 11141120038) (lf 1810587) (lf 1810587)) (lf 3359031)) (node (node (lf 101715094462601) (lf 139648580960286) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705601584) (lf 1269808) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564517) (lf 1098979471933243440) (lf 7852564517) (lf 7852564517)) (lf 3309933)) (node (node (lf 126455515504802) (lf 116559910174766) (lf 126455515504802) (lf 126455515504802)) (node (lf 7047028745) (lf 130849266073627) (lf 7047028745) (lf 7047028745)) (lf 16040943791) (lf 105564055535670)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 7046897713) (lf 9371846808334429126708) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 891820486613844036) (lf 1679437) (lf 1679437)) (lf 16577896691)) (node (node (lf 10537246859) (lf 116558433779736) (lf 10537246859) (lf 10537246859)) (node (lf 93089501971846011145191444) (lf 117661971955796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 936823494652854280) (lf 134704470204565) (lf 134704470204565)) (lf 3326211)) (node (node (lf 99516071190661) (lf 774706000950558750) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 882790748645785614) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 130855843250256) (lf 8523620447) (lf 8523620447)) (lf 3227973)) (node (node (lf 1279055281468424204) (lf 7527136367765052981292) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 55531042086981) (lf 747687706351681572) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 8560226106682844512324) (lf 16040927463) (lf 16040927463)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 6641530511643681980440) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1144019866924613686) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1130533262130511942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975260727)) (node (node (lf 1171471) (lf 774704901438930972) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 747682759421771784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 9933160468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326231)) (node (node (lf 47832447000599) (lf 7527082316872943042590) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 137998641790996) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 1098968476816900132) (lf 123709958095056) (lf 123709958095056)) (lf 3539279)) (node (node (lf 8191210140077751713934) (lf 117659287601196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 882796796832153638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908965) (lf 783713201077731358))) (node (node (node (lf 11208302727) (lf 783709901670432792) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 7527172407557188288576) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 1062977065811017832) (lf 6510223437) (lf 6510223437)) (lf 16510779624)) (node (node (lf 9530605704) (lf 7379508363183486566428) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 1130534357481406472) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 11006246948) (lf 6510256201) (lf 6510256201)) (lf 3424553)) (node (node (lf 963857191810515078) (lf 7822320294045380313118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 891797948437413910) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 91268055433254) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 125906229436549) (lf 105564793733166) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416071) (lf 101165472088112) (lf 5436416071) (lf 5436416071)) (lf 15906726061) (lf 864786790463569966))) (node (node (node (lf 110511187370117) (lf 7379562404179991855128) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 107761266884616) (lf 16309215443) (lf 16309215443)) (lf 1148555360443678910)) (node (node (lf 46731190509587) (lf 7527172387765978988572) (lf 46731190509587) (lf 46731190509587)) (node (lf 516157) (lf 1130512367516958732) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 13959299120) (lf 1826971) (lf 1826971)) (lf 3506487)) (node (node (lf 101165338640532) (lf 7895990184446622285868) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115624304824) (lf 13154607172) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 936856480001851440) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 3825524773) (lf 123156980039726) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035271) (lf 134150821412912) (lf 128107132035271) (lf 128107132035271)) (lf 140203773485231) (lf 548918))))) (node (node (node (node (node (lf 155655) (lf 954868679756505152) (lf 155655) (lf 155655)) (node (lf 7046832167) (lf 963869282075590708) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 882806692436803640) (lf 128106595131529) (lf 128106595131529)) (lf 15906709713)) (node (node (lf 5033271307) (lf 105563317338136) (lf 5033271307) (lf 5033271307)) (node (lf 4362477613) (lf 116561655005256) (lf 4362477613) (lf 4362477613)) (node (lf 7852433491) (lf 9127854088) (lf 7852433491) (lf 7852433491)) (lf 211114890608736)) (node (node (lf 46732801187861) (lf 7896125283639350624284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007679) (lf 1130533258238197772) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 108863999754296) (lf 1663131) (lf 1663131)) (lf 3506491)) (node (node (lf 237595) (lf 7527082324569524437036) (lf 237595) (lf 237595)) (node (lf 565315) (lf 16846028880) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 114357799878704) (lf 16443547845) (lf 16443547845)) (lf 3211639))) (node (node (node (lf 872488965) (lf 14227767363) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 7896161325630509187124) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1130531062973005892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2007157)) (node (node (lf 10537246853) (lf 6346391615862070296604) (lf 10537246853) (lf 10537246853)) (node (lf 134702322573477) (lf 9371954913417183887446) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 891787501600555016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 117110136348821) (lf 94568603549726) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 1130517865209397262) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 6789149506826970382372) (lf 1040479) (lf 1040479)) (lf 3211591)) (node (node (lf 8117414155484147122316) (lf 7527172396562072010796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 891802894427799588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047) (lf 864774695835664408))) (node (node (node (lf 13221666949) (lf 6346391613663047041048) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 954875276826345526) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 1130538759688732742) (lf 7449747527) (lf 7449747527)) (lf 13798700558169410289718)) (node (node (lf 11745222795) (lf 94568469331996) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1130504670667014152) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 81372450783252) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440925)) (node (node (lf 118207768879251) (lf 864777994169139230) (lf 118207768879251) (lf 118207768879251)) (node (lf 864795044384964764) (lf 1130517865612050452) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942183) (lf 8560181053094384680996) (lf 942183) (lf 942183)) (lf 3178841)) (node (node (lf 1351843) (lf 98967723868206) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 936839992360697894) (lf 118210990497927) (lf 118210990497927)) (lf 7315742763) (lf 783720904101576748))) (node (node (node (lf 11208417415) (lf 7895990173451506008088) (lf 11208417415) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 7822338327135587500096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206733) (lf 1130538761970434152) (lf 15101206733) (lf 15101206733)) (lf 1040507)) (node (node (lf 13959790728) (lf 9371756723147742019612) (lf 13959790728) (lf 13959790728)) (node (lf 35737953558553) (lf 1130481581190922252) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549285556453179416) (lf 134151425392676) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3506479)) (node (node (lf 1677910025) (lf 112160789856286) (lf 1677910025) (lf 1677910025)) (node (lf 17114325167) (lf 1071941933532561430) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 891803994274971686) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 8412526040113556504708) (lf 109962840309806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 138001997414448) (lf 5436416069) (lf 5436416069)) (lf 130307497500845) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (node (lf 3825606693) (lf 7822284277342989189172) (lf 3825606693) (lf 3825606693)) (node (lf 1044945627757707400) (lf 936849887965347896) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15973843152)) (node (node (lf 13624270987) (lf 109961363914776) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 123158724870216) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 738665114269679624) (lf 5704818709) (lf 5704818709)) (lf 3195139)) (node (node (lf 117108257235091) (lf 116558702215196) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 1130485979371716622) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 108864805060676) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 1286299) (lf 9371756731943835041836) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 16846258284) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7305793459875714990136) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1144031966183538774) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 9371909858729212428340) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 1130534361507938372) (lf 114912724082829) (lf 114912724082829)) (lf 16443662517)) (node (node (lf 13758603405) (lf 7084261378811794538524) (lf 13758603405) (lf 13758603405)) (node (lf 101716973625493) (lf 108862054031430) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667603) (lf 1071931486695702536) (lf 7986667603) (lf 7986667603)) (lf 3178765)) (node (node (lf 7822230218758660702340) (lf 7379481342685233922078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575925) (lf 1071941932995690510) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 9002758795676143108132) (lf 15101321375) (lf 15101321375)) (lf 3375437)) (node (node (lf 10551960982613777399830) (lf 7822338316140471222316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 1071946881670430756) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 10939990040))) (node (node (node (lf 2617368583) (lf 6420241640352802766872) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 963886874261880886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 1062963871671484496) (lf 7449665551) (lf 7449665551)) (lf 17114783959)) (node (node (lf 96217938911371) (lf 7527055294175667142684) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 1130512367248523272) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 738672805482364950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359007)) (node (node (lf 118208171532435) (lf 10603642910) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 10403102742) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1098968477622763556) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 1351717) (lf 963865983540707374) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1062940781927301158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943819) (lf 918828887084204067))) (node (node (node (lf 4899151881) (lf 7379508360984463310872) (lf 4899151881) (lf 4899151881)) (node (lf 131403384971431) (lf 7896161332227578953792) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843409) (lf 630578723212591112) (lf 1843409) (lf 1843409)) (lf 2056427)) (node (node (lf 10134659219) (lf 10469425180) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 747682759690207244) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 114360350015526) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 10330428896601853558792) (lf 117658348077086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238779568176) (lf 11141341222) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 891813885987192880) (lf 7315693637) (lf 7315693637)) (lf 3391851)) (node (node (lf 30239724199943) (lf 112161863598126) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 138004279394352) (lf 57729259970569) (lf 57729259970569)) (lf 8523735087) (lf 864790088998453300)))) (node (node (node (node (lf 1204359) (lf 918844288233209928) (lf 1204359) (lf 1204359)) (node (lf 7046897701) (lf 7527172400960118521908) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 1130534360702631992) (lf 15772262603) (lf 15772262603)) (lf 7986913395)) (node (node (lf 42334217805837) (lf 112160387203096) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 9371909871923351961676) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 7674593206973476683784) (lf 117112149942421) (lf 117112149942421)) (lf 3285391)) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 85221681004558) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 127556637229126) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3547567)) (node (node (lf 1286173) (lf 963864884029079596) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1048699) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7674737355146901635140) (lf 7449927751) (lf 7449927751)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 954868679756480566) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1044943975603830854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134705544077493)) (node (node (lf 112711552835717) (lf 86871887822876) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 10402988040) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 747675606690611214) (lf 7986667543) (lf 7986667543)) (lf 3277077)) (node (node (lf 17044108140551) (lf 9371729702649489375262) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094074909) (lf 10403086356) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 891802890870849572) (lf 1843297) (lf 1843297)) (lf 3408207)) (node (node (lf 999886538786652302) (lf 7896161321232462676012) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7822338331541218279556) (lf 137999849750566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908967) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 7527046284777389129752) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1144031961552699446) (lf 1433647) (lf 1433647)) (node (lf 12322920488879004368910) (lf 1107999867945271376) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577896633)) (node (node (lf 14026924173) (lf 9371729701549977747484) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730989123407855638) (lf 1130531058946473992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 82471962411030) (lf 6510272585) (lf 6510272585)) (lf 3490079)) (node (node (lf 963857191877664914) (lf 105563719991326) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341879) (lf 85222217875478) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1071947978161651750) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 99517413499013) (lf 7527136368864564609070) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 1098969578946330662) (lf 4899528773) (lf 4899528773)) (lf 59930162339885) (lf 13087637548))) (node (node (node (lf 110511187370119) (lf 918817891968008216) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260774) (lf 8265105220901695832128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 91268592222216) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186097745982)) (node (node (lf 7748434236364146507923) (lf 7896071240443822080028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 828747552983023628) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 12348489776) (lf 1827027) (lf 1827027)) (lf 3408183)) (node (node (lf 101715094446217) (lf 7084333445201925619756) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568816) (lf 1007664) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 1107986671322202160) (lf 6778560549) (lf 6778560549)) (lf 3342701)) (node (node (lf 126455045701766) (lf 9371900848231422787630) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754491495030974873608) (lf 130852286480432) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 17114718439) (lf 109955995164726)))) (node (node (node (node (lf 1335435) (lf 954875284275494988) (lf 1335435) (lf 1335435)) (node (lf 7046832137) (lf 7822338320538517733428) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 1130512371275055172) (lf 59928820162629) (lf 59928820162629)) (lf 16443662547)) (node (node (lf 11610988683) (lf 117657945423896) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 9371909876321398472788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 1044909887320358920) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3350935)) (node (node (lf 117108257235077) (lf 7084324430306089467934) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 1130511268139532302) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 13959692368) (lf 6510338079) (lf 6510338079)) (lf 3260741)) (node (node (lf 846763051944411276) (lf 7822284272944942678060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412128261) (lf 90170355744804) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 936856483223175236) (lf 16577798375) (lf 16577798375)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 7084252369413516525592) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 918844280247222326) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1071965573368102982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 65428660084791)) (node (node (lf 2080497675) (lf 7084324429206577840156) (lf 2080497675) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 1130494775062216712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 738671705970737172) (lf 135804116164807) (lf 135804116164807)) (lf 3408153)) (node (node (lf 30238650327059) (lf 7822230222052832739358) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559197) (lf 1130504671472320532) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1107975676205858852) (lf 123709958095056) (lf 123709958095056)) (lf 3162451)) (node (node (lf 303139) (lf 9371909854331165917228) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1130511269750145062) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 864777994370547742))) (node (node (node (lf 13355786375) (lf 7084333434206809341976) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 7822320312737077985344) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 1130533264412213352) (lf 6510223433) (lf 6510223433)) (lf 16510779576)) (node (node (lf 114358739894408) (lf 7527082315773431414812) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 1130537656016338952) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 101166076067876) (lf 6510256153) (lf 6510256153)) (lf 3244331)) (node (node (lf 1253401) (lf 7896107270340352737310) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 936833944711200790) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 7231952430489609371686) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 9371810776238875213870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 138001057775664) (lf 57729796874311) (lf 57729796874311)) (lf 130307900154029) (lf 918829992434565166))) (node (node (node (lf 13490135177) (lf 7527136356769936703512) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 139650862661696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 108860778528776) (lf 14430134419) (lf 14430134419)) (lf 1148555360443547838)) (node (node (lf 29139004497941) (lf 7822320292945868685340) (lf 29139004497941) (lf 29139004497941)) (node (lf 499763) (lf 936833944040112140) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 15570108464) (lf 1728715) (lf 1728715)) (lf 3359035)) (node (node (lf 828746454143238280) (lf 95669054717996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 16845930564) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 107760730013744) (lf 15638241445) (lf 15638241445)) (lf 3195253)) (node (node (lf 2617548809) (lf 139649654702126) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614601) (lf 138005084799024) (lf 114912455614601) (lf 114912455614601)) (lf 1144045712696983726) (lf 900825489529700416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875884313002048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 12080037940) (lf 3825524745) (lf 3825524745)) (node (lf 1044949476249747652) (lf 1130511270958104632) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 130857723298000)) (node (node (lf 9597722763) (lf 9371810764144247308312) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381430828) (lf 8265105225299742343240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933397) (lf 738665108900970504) (lf 5704933397) (lf 5704933397)) (lf 211114890608704)) (node (node (lf 83418980840614172431630340) (lf 112160655638556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 1071941932861472780) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 114361557975096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522875)) (node (node (lf 253979) (lf 7822230229749414133804) (lf 253979) (lf 253979)) (node (lf 581699) (lf 15570526312) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 127551939608624) (lf 16443547813) (lf 16443547813)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12248998395249496195084) (lf 1062957274601717828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1675403390463279188)) (node (node (lf 11610988677) (lf 6420178592157042720796) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 139652339056726) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 936823497874341896) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178761)) (node (node (lf 117110136283269) (lf 9371720695450234617886) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 1044920335231418382) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 7305658340891777351716) (lf 778271) (lf 778271)) (lf 3260743)) (node (node (lf 1302559) (lf 7896107278036934131756) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1130512369127571492) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 954852741401444376))) (node (node (node (lf 13221798021) (lf 7084261376612771282968) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 963882476215304246) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 138001997889606) (lf 5436399631) (lf 5436399631)) (lf 17114783987)) (node (node (lf 10671480967) (lf 9371720694350722990108) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508519) (lf 882790748243132424) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 10066722838) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693)) (node (node (lf 87421443301511) (lf 900806791724974110) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 1044920335634071572) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 891802894763343908) (lf 876611) (lf 876611)) (lf 3211609)) (node (node (lf 1368227) (lf 864786790262161454) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 1130517866820010022) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 109412288176133265261412394) (lf 878297596391964716))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 7896125303430559924288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712333) (lf 1071986464089030764) (lf 1712333) (lf 1712333)) (lf 1007723)) (node (node (lf 1204243) (lf 918820090991263772) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 698139315498287116) (lf 3825655833) (lf 3825655833)) (node (lf 1007711) (lf 11006902308) (lf 1007711) (lf 1007711)) (lf 3522863)) (node (node (lf 3825410071) (lf 9371864810638310735902) (lf 3825410071) (lf 3825410071)) (node (lf 17114325151) (lf 1130534358420930582) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 936839990548758566) (lf 7852597349) (lf 7852597349)) (lf 3178857)) (node (node (lf 1368103) (lf 9371846805035894243374) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 114359611818032) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676) (lf 11677491246)))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 7896071253637961613364) (lf 3288637449) (lf 3288637449)) (node (lf 1044949476249747592) (lf 1130517868027969592) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15973810384)) (node (node (lf 7453250302387237781643) (lf 9371846792941266337816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 139651399532616) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 747672308155727880) (lf 7852433429) (lf 7852433429)) (lf 3219847)) (node (node (lf 99516339626131) (lf 9371900838335818137628) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 10403037198) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 127556503011396) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 1302683) (lf 864785690750533676) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 15973179502) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7674728341350577111096) (lf 7449944167) (lf 7449944167)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1130537660042870852) (lf 130306155323589) (lf 130306155323589)) (lf 16443547861)) (node (node (lf 13758734477) (lf 7379409283991684235292) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 698134917183275016) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151127) (lf 1098953084459974664) (lf 5839151127) (lf 5839151127)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 7527055295275178770462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 1130534357884059662) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 747687706687225892) (lf 17114587351) (lf 17114587351)) (lf 3391821)) (node (node (lf 10551960982613777399822) (lf 7896125292435443646508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 1107975678689460260) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902) (lf 10201096216))) (node (node (node (lf 4764852231) (lf 6641602569237720039448) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 14227767350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054918) (lf 1071971070926241872) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577781975)) (node (node (lf 96217938911367) (lf 7822203199355556839452) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 936833943771676680) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 747680004737122326) (lf 6510272597) (lf 6510272597)) (lf 3408159)) (node (node (lf 118208171532423) (lf 1144001175226859550) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 738675561106538518) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 828753594659766310) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 3557138469) (lf 11677384750) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575395639430) (lf 1130533259983028262) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943787) (lf 918828892922937388))) (node (node (node (lf 9740205143286557491204) (lf 98966247473176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971407) (lf 8265096213702441074752) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 639585917098639368) (lf 1728595) (lf 1728595)) (lf 2089087)) (node (node (lf 14161191059) (lf 7379562406379015110684) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 1130494775330652172) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 127554489745446) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 84122774184073) (lf 9371909846634584522782) (lf 84122774184073) (lf 84122774184073)) (node (lf 96718788228421268288241712) (lf 11141079078) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 936849882931986480) (lf 7315693605) (lf 7315693605)) (lf 3178861)) (node (node (lf 127005338427527) (lf 9371864819434403758126) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094345) (lf 129752774836272) (lf 7047094345) (lf 7047094345)) (lf 13503584176538450182190) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 963880277192015939) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 7896107282434980642868) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 1107986673805738040) (lf 13758980235) (lf 13758980235)) (lf 7852679251)) (node (node (lf 9887652997285959254020) (lf 9371864807339775852568) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 747672313524437000) (lf 134705007206597) (lf 134705007206597)) (lf 3293443)) (node (node (lf 99516339658901) (lf 6420241643651337650206) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 137998239137806) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 13288603718) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 10478020865789331144716) (lf 11543167020) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 2056320) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 8560181070686570725444) (lf 7986798663) (lf 7986798663)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 963875879145439286) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 1044943973456347206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1103514964915290292)) (node (node (lf 112711552966797) (lf 9371657643955939688476) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 16845438984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 828740400520232974) (lf 65426781003799) (lf 65426781003799)) (lf 3326229)) (node (node (lf 30238650343447) (lf 810734797969588254) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 747682760227078164) (lf 4094009373) (lf 4094009373)) (node (lf 8657838161) (lf 1044925280483147812) (lf 8657838161) (lf 8657838161)) (lf 3457359)) (node (node (lf 999903581552459926) (lf 116559775957036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 828753601303609382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 774708756708950046))) (node (node (node (lf 9597689991) (lf 94568200896536) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 15033172022) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1130538760359821392) (lf 1712209) (lf 1712209)) (lf 16577798329)) (node (node (lf 14026924169) (lf 810733698457960476) (lf 14026924169) (lf 14026924169)) (node (lf 93696104703966975552176150) (lf 1130533257969762312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510272537) (lf 936831194455736342) (lf 6510272537) (lf 6510272537)) (lf 3522847)) (node (node (lf 963853893275631750) (lf 9371810767442782191646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228243487) (lf 137998776008726) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1098969576328527910) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 125906229502117) (lf 7822284274044454305838) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1107976778201088038) (lf 57729259987013) (lf 57729259987013)) (lf 13429720636300764741676) (lf 1144008874291871788))) (node (node (node (lf 10268778629) (lf 10200989720) (lf 10268778629) (lf 10268778629)) (node (lf 1071952929991475342) (lf 117660629778496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 9127198728) (lf 16309199059) (lf 16309199059)) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 882790748511567884) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 13153894448) (lf 1827019) (lf 1827019)) (lf 3424567)) (node (node (lf 828746454143238280) (lf 7527055302971760164908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664571351088) (lf 2056240) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906709733) (lf 101163660148784) (lf 15906709733) (lf 15906709733)) (lf 3162479)) (node (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 130850138996784) (lf 128106595147973) (lf 128106595147973)) (lf 16040911023) (lf 442403)))) (node (node (node (node (lf 1335443) (lf 13690830915) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 7896125296833490157620) (lf 7046897673) (lf 7046897673)) (node (lf 44535388872717) (lf 936856485035114564) (lf 44535388872717) (lf 44535388872717)) (lf 16577880243)) (node (node (lf 13758472331) (lf 9371909843336049639448) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 74775381016584) (lf 990909030104334484) (lf 990909030104334484)) (lf 3449251)) (node (node (lf 117110136316053) (lf 7379472335485979164702) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 891797947900542990) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 135255768875116) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 990878240020267148) (lf 7896071249239915102252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 828752501791981604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 936857582734803014) (lf 15638257863) (lf 15638257863)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 7526974227183351070744) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 963880277192015926) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 1130534361642156102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975162423)) (node (node (lf 2080497671) (lf 7527046286976412385308) (lf 2080497671) (lf 2080497671)) (node (lf 9002857884217955877012) (lf 85221278351368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 747678905225494548) (lf 135804653068487) (lf 135804653068487)) (lf 3424537)) (node (node (lf 47832447049751) (lf 7896017198347805163550) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 891797948303196180) (lf 12685058221) (lf 12685058221)) (node (lf 15101313244) (lf 90168543805476) (lf 15101313244) (lf 15101313244)) (lf 3195219)) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 891803996086911014) (lf 5839069255) (lf 5839069255)) (lf 1908937) (lf 1008895937332641822))) (node (node (node (lf 10134610055) (lf 7379481339386699038744) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 7896107289032050409536) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 1071984265065775208) (lf 53331750395977) (lf 53331750395977)) (lf 135256306679992)) (node (node (lf 114358739894408) (lf 7822230220953321111580) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825655861) (lf 1107970729612066824) (lf 3825655861) (lf 3825655861)) (node (lf 5704851481) (lf 108862657576996) (lf 5704851481) (lf 5704851481)) (lf 3359023)) (node (node (lf 13745439023113) (lf 109961766567966) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 1130517865746268182) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 8560118003799113007142) (lf 1925283) (lf 1925283)) (lf 3539297)) (node (node (lf 1026919682631049378) (lf 7527172397661583638574) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 107762541953072) (lf 44535120453641) (lf 44535120453641)) (lf 15906676941) (lf 954870335063883822))) (node (node (node (lf 900803497552822404) (lf 7822284261949826400280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719405) (lf 7822338331533634011208) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 114358336749576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1148555359906676926)) (node (node (lf 46731190542357) (lf 7896107269240841109532) (lf 46731190542357) (lf 46731190542357)) (node (lf 499755) (lf 1044920335097200652) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 16375513136) (lf 2056403) (lf 2056403)) (lf 3391803)) (node (node (lf 101165338640520) (lf 810742494550982700) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953567420) (lf 13288824902) (lf 12953567420) (lf 12953567420)) (node (lf 16443613413) (lf 936857579513495600) (lf 16443613413) (lf 16443613413)) (lf 3277173)) (node (node (lf 7046750245) (lf 864790088797044788) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147913) (lf 135247849455643) (lf 128106595147913) (lf 128106595147913)) (lf 16040960233) (lf 900825483422752832))))) (node (node (node (node (node (lf 1106053) (lf 963875879145463872) (lf 1106053) (lf 1106053)) (node (lf 7046897703) (lf 1144013269854765108) (lf 7046897703) (lf 7046897703)) (node (lf 936859236700815496) (lf 891813891691561016) (lf 936859236700815496) (lf 936859236700815496)) (lf 15973843176)) (node (node (lf 13624254603) (lf 7527172385566955733016) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 6789140484234552836104) (lf 46734814781461) (lf 46734814781461)) (lf 3162371)) (node (node (lf 86321931657363) (lf 9371864809538799108124) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558540946620442) (lf 1130534357749841932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 127555697705016) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 221203) (lf 7896017206044386557996) (lf 221203) (lf 221203)) (node (lf 614467) (lf 16846225512) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 134149009473584) (lf 15369543845) (lf 15369543845)) (lf 3342711))) (node (node (node (lf 4630585349) (lf 1008923977362178134) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 9371900851529957670964) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 1130533261996294212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 13724904574675183108148)) (node (node (lf 13758472325) (lf 6641539521041959993372) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1044909888931430408) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 783713200205316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 1130531059349127182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 8560036937906308562980) (lf 8523603999) (lf 8523603999)) (lf 3293511)) (node (node (lf 10551816850382935736334) (lf 109962706092076) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 112713432342661) (lf 1044925283906158628) (lf 112713432342661) (lf 112713432342661)) (lf 16577781959) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 86871619387416) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 13690830902) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747471) (lf 1044949473161969744) (lf 7449747471) (lf 7449747471)) (lf 16577880279)) (node (node (lf 11745222791) (lf 7084333436405832597532) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 1130511267736879112) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 114359276273686) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 118208171548823) (lf 918821190502891550) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592311) (lf 1130531059751780372) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 8781695104366632828964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277145)) (node (node (lf 1400995) (lf 900815587817996334) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 1044926383417786406) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235) (lf 94568939175980))) (node (node (node (lf 13356032135) (lf 9371729699350954491928) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 112163071557696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206729) (lf 1130534364192292972) (lf 15101206729) (lf 15101206729)) (lf 2089211)) (node (node (lf 1543675923) (lf 954848888547098652) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 10403020812) (lf 4362543157) (lf 4362543157)) (node (lf 12765696389844098957338) (lf 11140464678) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3326257)) (node (node (lf 1677893641) (lf 116558836432926) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 82471963025430) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1044926381605847078) (lf 7047258181) (lf 7047258181)) (lf 3211625)) (node (node (lf 3691372583) (lf 7822338317239982850094) (lf 3691372583) (lf 3691372583)) (node (lf 7047028805) (lf 138002668585008) (lf 7047028805) (lf 7047028805)) (lf 1957999) (lf 98966985687092)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 105565196386356) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476249731208) (lf 1130531062167699512) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15839592656)) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 1089970077883973778) (lf 116561923440716) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 6789149491433807593480) (lf 64327135043605) (lf 64327135043605)) (lf 3227907)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 747682759824424974) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 13154385988) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 1269907) (lf 900814488306368556) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 16846274670) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7674737348549831868472) (lf 7047274567) (lf 7047274567)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 139650057355316) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 936857584546742342) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829)) (node (node (lf 95118293049477) (lf 7526983236581629083676) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 1130481580922486792) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667591) (lf 90169483231246) (lf 7986667591) (lf 7986667591)) (lf 3293453)) (node (node (lf 1237015) (lf 7822203200455068467230) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1107970730014720014) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 828752495148138532) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 86441664369572064459407374) (lf 112161729380396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 90170356400164) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 783715955829489692))) (node (node (node (lf 2617434119) (lf 774702702415675416) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 1144030862041055286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 1130534362313244752) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1144050111280365782)) (node (node (lf 783713206178758790) (lf 7895990175650529263644) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 1130517864806744072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167561) (lf 828744798566744086) (lf 5839167561) (lf 5839167561)) (lf 3440927)) (node (node (lf 711652314142883974) (lf 7527136360068471586846) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309039) (lf 747682760361295894) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 936839987327270950) (lf 1876163) (lf 1876163)) (lf 3539291)) (node (node (lf 3557072901) (lf 1144009971319881774) (lf 3557072901) (lf 3557072901)) (node (lf 1646665) (lf 1071947981182058534) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 918841537910636588))) (node (node (node (lf 10268778631) (lf 864774695634255896) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 116561118134336) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 675614714117668872) (lf 5839167571) (lf 5839167571)) (lf 70927023792239)) (node (node (lf 12013723795) (lf 7527136358968959959068) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703129) (lf 85221546786828) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 134151559610406) (lf 2056413) (lf 2056413)) (lf 3473717)) (node (node (lf 101715094462613) (lf 123155906297886) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 16845684774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1044936275599491120) (lf 7852564549) (lf 7852564549)) (lf 3260781)) (node (node (lf 95668720124038) (lf 7896161322331974303790) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436416009) (lf 138004547862576) (lf 5436416009) (lf 5436416009)) (lf 17114718443) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (node (lf 3825606665) (lf 109963242962996) (lf 3825606665) (lf 3825606665)) (node (lf 1053954476615417994) (lf 891820488761327684) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986896979)) (node (node (lf 9887797121270128132100) (lf 7896161310237346398232) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 139651667968076) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 828737101985349640) (lf 121510330671253) (lf 121510330671253)) (lf 3318163)) (node (node (lf 117108525703317) (lf 6641602572536254922782) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 828747553117241358) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 127557308317776) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 1279055281468424212) (lf 1144008871808253996) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 42336097181701) (lf 747687708499165220) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 891820486949388356) (lf 7986798631) (lf 7986798631)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 12885426230) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 1130531063107223622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 7527046286980775231620) (lf 6641602571436743295004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 738675560167014408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 9932505108) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 47830836387863) (lf 7379508364282998194206) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559221) (lf 85222083657748) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922192) (lf 1071946878650023972) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3490127)) (node (node (lf 999903581552459918) (lf 9371900847131911159852) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670170696942895236) (lf 1130504672680280102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865) (lf 878296495940796446))) (node (node (node (lf 10134560903) (lf 9371720692151699734552) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 17046683702) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 138002668978256) (lf 5436448841) (lf 5436448841)) (lf 16443580601)) (node (node (lf 14026907785) (lf 7084360458003596869660) (lf 14026907785) (lf 14026907785)) (node (lf 93696104730989123407757334) (lf 1071941932593037320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839069209) (lf 91270471270436) (lf 5839069209) (lf 5839069209)) (lf 3326245)) (node (node (lf 963857191877664902) (lf 7527172388865490616350) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341871) (lf 1130511268676403222) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1107976775717486630) (lf 1892515) (lf 1892515)) (lf 3473761)) (node (node (lf 125905692565637) (lf 7896071250339426730030) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 91269868027942) (lf 40136939708425) (lf 40136939708425)) (lf 15906726093) (lf 95662008352814))) (node (node (node (lf 13490004101) (lf 1143997876691976216) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260750) (lf 9371909865326282195008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 101164197019656) (lf 14295916691) (lf 14295916691)) (lf 1148555360443678942)) (node (node (lf 29139004465171) (lf 9371810766343270563868) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532881048) (lf 891797947766325260) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056415) (lf 13288128560) (lf 2056415) (lf 2056415)) (lf 3473719)) (node (node (lf 84122707067016) (lf 7822203208151649861676) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115624304824) (lf 12349300792) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 891820483057057840) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 3288653861) (lf 9371909855430677545006) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 138004682096688) (lf 110514274869385) (lf 110514274869385)) (lf 17114718383) (lf 1335350)))) (node (node (node (node (lf 7158066364012550996100) (lf 963886881576763476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848202760) (lf 112162266251316) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 59928820162573) (lf 1130517868833275972) (lf 59928820162573) (lf 59928820162573)) (lf 16309182643)) (node (node (lf 95118293049483) (lf 123155503644696) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 7231952413996934955016) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3482023)) (node (node (lf 99516339626117) (lf 7527046288075924013086) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1130512367651176462) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 16375611508) (lf 8523604055) (lf 8523604055)) (lf 3342661)) (node (node (lf 990895282651873428) (lf 105564659515436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 882795697320525860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3178881))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 13422362678) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747531) (lf 1130537660177088582) (lf 7449747531) (lf 7449747531)) (lf 69826975031351)) (node (node (lf 3154370575) (lf 7822194192156302082076) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 137997836484616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 747678910594203668) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058205) (lf 1130512368053829652) (lf 12685058205) (lf 12685058205)) (node (lf 15101313232) (lf 8560118002699601379364) (lf 15101313232) (lf 15101313232)) (lf 3342675)) (node (node (lf 352291) (lf 139649520484396) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 891803993939427366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1925227) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 7527055291976643887128) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 109964048269376) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 1130534363923857512) (lf 14027432137) (lf 14027432137)) (lf 16510681272)) (node (node (lf 13959807116) (lf 7896017197248293535772) (lf 13959807116) (lf 13959807116)) (node (lf 31339772813337) (lf 85221279006728) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510157849) (lf 114360215797796) (lf 6510157849) (lf 6510157849)) (lf 3408175)) (node (node (lf 31337759301653) (lf 9371846796239801221150) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114341567) (lf 1044920335768289302) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 828753599491670054) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 1026915284114751620) (lf 7822320302841473335342) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 138001863180336) (lf 7047028807) (lf 7047028807)) (lf 15906676909) (lf 1008901984982138926))) (node (node (node (lf 1006739467) (lf 7896071238244798824472) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 112163608428616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (lf 9408965512754617893054)) (node (node (lf 46732801155093) (lf 109961632350236) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007677) (lf 1130531059214909452) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 1048624) (lf 1728667) (lf 1728667)) (lf 3440955)) (node (node (lf 101165338624136) (lf 7084360466799689891884) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953567416) (lf 16845946950) (lf 12953567416) (lf 12953567416)) (node (lf 15906676933) (lf 108860241657904) (lf 15906676933) (lf 15906676933)) (lf 3309941)) (node (node (lf 3825606695) (lf 918833285130797108) (lf 3825606695) (lf 3825606695)) (node (lf 128107132035269) (lf 135250333057072) (lf 128107132035269) (lf 128107132035269)) (lf 16040960209) (lf 900827140743299136))))))
set_option maxRecDepth 524288 in
private def p25803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x383e3348e3a871f0e3c7074dad8a4a386233ec35b1b5903ce0c780f28c4319a43104231838e08c233bc6670ced19ee333867a8b9f199c33e41f1838a07c220bc38f082d066e0c5819a833b062c0ce41a38316068a0f0c1c303c107760e181dc83bf070c0ef41ef838a07ba1d9c38b07650ee61c583b888fb19ac2e743cb871a0f2a147c1c9051d0e461c8847c83b7070c0ed41b3831a06ca0dcc18d037106c60c681b0876b0e2c1da43b187160ec2743c0631be13a160318e549c3f199c70f4dd980ce37626ffc38b1bfd10be21783b49d07050400f4e4d8182007a152c2a5064d09462b3871d1c99092e125830d04a13a0607a81789cff0fdc6fc4e7d80b6378a726c02f1c9939ee02d8e798b4637e272ec57f1cb9382e02c81f3838a16940f9476980b237c235cc2cd0d711c763b4871c9c0f14b470347878a32382a35cc13f0c861e1c35c4e77838a16a40f84dbf8a2236fa6f8c1c51be139361c185671c9939d66e4836a877f0e141df449780ce3782076c0ed0a09124e24b849287430e0c1d043bf89620efa739c0870a0939c60308de29cd305cc7344e6f8a1a127a736c59d07930e3402d83c89cd715bc24786269cc308f42b584211cc139a601a807c8df71e4c37d83069ccf0d7c1be4ddd838a3772252c16d00f9128625084eb09490ede1c583b69ccb143c0ce4e63863609c272ec38b007e3972154c2a905420c9a730c5c10ba9397e2aa8557003d397621883b49cb719142b04e59808e16523c3c7070f0d1d863c687610a8d1a5e34b871c8bdb19bc2f64e0382de380a390c6c10d991c5e39087169caf009c7184e558b3e12522cac3850b2a12bc1df4e5386ca394629881b48e4f1c9c3b4c7690b6115662d0864f0ab217ea3b4c7510ed138c61c1856f09120e82264c38d07ee38c2263c4c709e613226f5c0671bd5393e23984c49c9b122c1d047778b2a12dc1df46b78016001c0a743c5871a0f1229dc7770d6d0afe03083c885770afc18582ba8a5314a429d4ddd80ce3772725c1470a5e1312724c1170a1e127a320c5470c821d843c687829a3f283c0abc32b065a26220a9c1570026054a65ccd1f19ca0a5c65c4e47838600f40ed4e4581d6049a6dfc019014236fa721c22304cd078e2c381e28927124c282415181d60542095c0eb0255152e2a4854b0bf618226e3c18d1b8e14122a0c35b1bcd14fe2a084e90a7d39063ce8705860e1c4c3824e3f85a638f63cb86f58f121bd20d0c18b034138ee23a86208e471c8c3bdc78d0ef538e60e38229003d0dde1ad83769c6f00542b0477d8eee1df271ac1c50b4a1582390c78d0d4d1a96390878b0d4938ce11382709c6300e41db4e2f86920db2716c32f06dd0e7e1c1839e9c571e2c3904e299c5238ac67681f719c138ae107820319ad38a666c8cfb03fa339a713c4f10a0610d230dc6690c3538961c1856707ca0e7a30dc61b0a09388e07581289c4310442124e1f8a620d9433e4e1d8a1a0e9421a4e1b830a0d4409a81aa9c3306141aa80bf0359385e2de845f0c1d38561af86670c8a19ea709c53706e238463ac875b0e1d06d60c681b48d3b199c1af867c8d1b1a743674381838600dc2c282ad03c10dfe1c0830906fd1a2e002868d0d15383e2e58416879b01941e64e0d8cce191433d84f30c41382e29b86731c131e443a946bd8f121af21e6c38d097e169c1e64e0786c619fa24ac1c503e5124624884950a09381628684388e8f18c432e46938d261d1c2714e0381d6055233fc6670cfd38061c581c3008a007a358c4730a090fd61fa88888007089c12340018006000435847758f161dd234bc6970efd2cae5968b2b0a0937fe2c38045076937f63a8871c8d63041435884e2911316746fc46d78916222234dc69b0dad1ad634d86b4811b06440464dfb8eee1d1a1e3c38d078d37e61c683c89be7168c2d582729bd70e346f946cb9bd61b2a6fbc5e704ed37d62278db98d3e1b4239acdb90e6907d633381f50b4a16a433f4df38b560f226f8c5a903e537be0e281f49bdb0d040cf4deb8f261d4a6f4c121021e007a08dc10b0236007a6f3c22704ed067e287819e9bcb143424e4de3871a0f326f0c38d0b560f326edc18b1bb537660e285ab03e91c6619d837c8d5b1c643c286ac8e8b062c6ec47318f261cc2359c7770d651ac63a286b09bbf1e3438b4ddd8b5607ca3a0c6c10ea91a7e34f87348d3b1a743a04ddb8a22376619d81a09baf0ce46e547458f1a1d12363c5110d8d375637687890d8519e633386789ba7089c1394dd1811e17446e54dcf824a0ebc2524dad86720dda177c2ef1b5937360e381c9064d372e113824c9b770d1c6dd4dc98e161b063c786c09b8f03c40da46eb8f1e1baa6e2c38d0b4601941e44dc3844e0cf41934dc1867e04541b94dbf8342067419f812a9b7b099c18282d29b770a1c169475f823a05fa388c79d06da1a8e35187108dcb1a8c37246898d121d7c2a34db98ef21e62370c7790dc11b763c986dc9b6f03ac00f41b7831a06da6dac473093d36ce3848db18f261b2a6d7c79b0da71d6c36947918f261e426d6c33706ed36ae1b88da98f221e4c38446c7831602d41a081a08d431a8436343758a2e14da0cfc18b022e067a1b9c18b033d0be61ba82f906e5369e0c1832f032d36960c2851b069606aa6d1c41308653686171834706e5367e2e783210a09) (q (ReplayFast.packedGroup 6 0x7dc5d44c4b8a9e077a612c503031e13c40c881c5003e0e2c2a7843b1ebe2c0461281df175130961c58c2504721f3c20e8c4b041e180462c4f5f89e2140c1c5843b1ebe08ec3e78f631eca083c57e4f6589e2140c1c5843b04761f3c7b18af50836180457d4f638716108420f8c1d1ec3083c3008c209ebf153c1c58f5f047a1f3c21081df173d3d7e0ef8ae88f8b063c0c887c50f86007a7aec23b15d11a4e25786930b293d6e15681dc9eb3024c0cc4f578bae17742b04f5588b2024c0cc8ebd084d3d4e2bf857d09353d461a382cf06de1c3637a870c9e9f143c04580850a0a0c440d04f4d824a34da1d3c45f074e103a7a5c14b029a007a7a4c5190cc6060c3814f47845a09da7a2c52f028e06ca7a1c52f028e06d27a0c7410a6d3cfe2da83c108093cf627d84f50989255628c851b12a93cee04780b901bd3ce674f85049e6f0d8c13cc64b0a5a19ea13ac279062a09d279ac1171c75114619f84509e6317dc7984f33822e1272798c3630b9d3cbe055819c9e5b11ec0794f2b80be07ba75fc3590a4e19ca228c1150335099e1338ebf08a13ca61ad82ee9bef02e46fb4f239e46099a1bdc2f106f53c9e2c081dc9e4b198c5464f238da61b8a790c1e704c5376e0558dda846b0c1411a829a884f10442134f1f8d2a151a78ec5df1e3717642b04f19869a19c278bc2e71c5d3c561a080a90336041c089806f1c723bda789c3bb09813a060978e809e23029404d801e9e1f13d421c4f0d882a10e421a8f0b8afe0eda784c41108453c1e08e849e9e0b1bd43674f038b060ed2780c5a503e13bfe2fb836304e63bf602f82769df711dc0794ef983f6354277bc0a90336093412381131de53b762928edc9deb091c779c58103c13bc623984c29ddf079c1684eed8152066a775c46b0a7d3ba620884509dcf047415c4ee585ea0dfa771c055019d3b8637086f69d77037c071824700aa3aea76fc5e1015a093276ec0bf035d3b6e12b82ce9db336e422846db850e079c36d86e104c93906331863f050e390276bc3590ce236bc0d64ed58b4e0f12767c52308223b3a769c5eb0ce53b4607d81969d9f19cc39a84509d9b0af418d82489d97048c1b94ec985e20dfa39dc73b0f35390672086749d8f0d6c1be4ec58c7e19c2761c2870df53b0619880930206065275fc6e50e713af639786c49d7700dc03e4eb98b0a077275bc4170a093ad61c984229d6702a40d04eb18082076a757c57b03b93ab62bd8eab806e077a3a8c3fd0ea136de02e8db69d5314bc0da43a1891e0e823adc05f0eb53a762c38e9c9d33010474c4ea78a5e06da752c06309293a8e020858505660782750c587008a0ee274fc087071d17362e682309d3b01141db4e9b8af20ffc217c03f085d3a662bd8e97855607821fac06707e90fe62ce83f888fb104c23e43f987f20afa352c6a500d93a562c281e09d2713a42624e91867a372a747c0ad086d39360a180f29bc3015c0b8807c9a8f15ec0ef4d378c621282694c58703c11c962c381de8d271a4c3924d25806e076a66ec115067e10f62888372886f10dc276843c995f1784304415181d639340a8475b84de1d6a38ec5670e390efe02883be8adf15bc6574777845e15822b7c56f0eed126624c83b88eef33743bb80591bc11e161ae837c8eef32bc2b787768d5b15ac03f802b047a025c356839e8eef337c3bb8d2500b634a23bbc7771d1e337c3c2805b088e351c6f182030b4634da747c3fd19b9158e2b187269d1b0c340d04e8b8ac616c238ec71d0ef13a26157849a9ccb1d9c2d84e598b46378a712c3651c4314c40db4d29888e378c2d18d289a8f111c6f185a31a8d373e08880f28ef300ac3bc456f888a337a1d0c56f074136ee6dd895b026a28f26ddc139026e25126cfc4b31a75350e01c8579076934fe1ae81b09a670a240794d27938e04f44f047638ec634fc69182031a5d2e96288819c8f2714343c7c49d09f610d23bbccaf0f1e1ddc66f478f80b60f1a3a8c05b0ea11e3629881b88f171054046478997422e9428247859a8634941018d32852708dc14986908ef3107471246198cc2186432f4777888a33723b5c099003d1d8e3b18d3503fe349a3b1c207043234823adc5a51bdd1ace35980048eb316ac1e547518b3a0f2a3a7c0551bf107d60e281f48e9b19ac6cf442f871610ba3a5c3850eed1d2622c8e208e7f14346e741978306065a0d3c185034d06b60c281ac83a306ec0e84199830606620cac18303290e761c1839c87470e0c1d1471385b636ea0d7c185035d06ae0c281aa835306140d446758cc619d2338c6630ce119ce33186728dab1c4c36a46c98e261b2239dc75b0e751cde3ad87588e0f1d6c39b46998e0e1a62373c7070dcd1aa638386a88d2b1d4434a46af8ea21aba397c7790e5d1ca63bc87288ddb1e2437646d98f121b622e2c78f0b891c0e3c787028d231e3c348472d8f1e1cb239ec7930e791bc63c986f0844b1e1411247018f1a1c0237fc78b0dfd1a1e3c586868b8b1dac2e245478ec6151a273c74f09cd1cf63a484e68e771d3427347038e96139a238c73f08e11c0639e84708dff1cec23843078e060c1a37ec6ff060d1b6e38083068d231bf418342258db60892002c69100091a3e34780048d0f1a1c00246958d2a001234cc699000938ee0c58e649c330f8472c42bf871a0afa0f1c1c303c5) (ReplayFast.packedGroup 6 0xe7238bcafd15a2311c61989ad008e0f740118503031e062c2788191041a2e9c0e18e01086a102461088f91346204c00f804103a62d1450980fb020601b438b839c935b063c0c8841d184238041d149758d5e2e142de88888fa7195426247cb8aea0c7427f85c70ac2195c32a86208f8b2f0c5dc8b97083a08e44d147b78d5e06045c247a78d6e2d7a3d2cbcf177a112c58747738046009c57a477189161a4a3b6c20d042e2e72373c3e107d2305a012c02500462ba2357cb7104362aca356c5c71c691a960fe8b9a8d37063c27884ff03222f742bc8b37093a122c0b087a70f4a007a2bcc18f031613c427f81291d12049a2b6c57f07f115563a5815d0d49121e0e9824687f310b41da4285871a2f841c58bdd09f213c427f86570caa2fe424d8bff09821224257881e84df063c0c88e5e8107020c5f0423f8cde2a020e8c5530bc90606301802081072f942228b1280432dc45c4823f061e0c8412680210106074403b84ff09e200e401a849d0a0610ec0c0823d050a10844d5848b04de39e459e428589fe13c401c8035093a08f42aa8f611eca268c4d584dd00ea214a04bc07f012d09be28184f107260f4c21d89a283a3020c55941818a0613c45568039006e00d421d8aef15d2083c57e86011eca2b9457a84f109fe127424589aa81072b9c010823f01060744142818104362c9420f826f04022f1a0c0c21b0302308402283a3841a2e9a0c0c3d703010a16142821b18650a162d184691bf1074603480e28107020c0348ab9047a08fc1878321049a140c0c784f109fe064470080410af610ec10b81d11eb6128c1008bb9166a2f4c210848f135507461008bb48107020c010418188421ab2041c5990929008611f800d001e0c3c190824d0a0613e418b84f1063a13fc3a681d104e60a14106821b042e06040108bab18ba020c6084181863a13fc5748afd15e6020e2bd859f1be215e2010c4f10a0608fc27c84ff0e9a0c8418b81d104e60a14106821b042e121c21d827700420034007830f049a15b45c2808308423d941fc8c168107167c0418ddd182d020e11e818d123e062c45e81810ad639843b887730d5e37f437383a3073e020c1e78df9155515b62b68c210ad6398421083d70b271dc46fe839e8adb164c1c2823d0b82167c2b68b9d180615ec2b58e61084215843b687cb0c221a222b6c59f063a13fc7428df10ada15ec2bcc5611eb618822b6c4f9077613fc2658b9f169a2eb421084b71359121e006800f063a13fc0228ba7090e2e72142c321062e074413984f109f2140c27f874d047e0034007831d0ada0a141c98555041e082c5688ac1090f167c2bc8df10ac2195c31042858ada2ab411e8aa9061e0c84126823f062e074413b8b8d0042140c0c0818b09e2063421d8ac50ad6398421087710ee622f448f86af1bfa1b9c1d180838172094c04b828501060d2c1978525035a1b343608703090e065a2b6c321047e0c5c0e88277171a01dc06a860911122e042218b7c8aab15540228039156d15565628037173d07462aa8b6903a2155455c820d041e37bc2cf8ad083a32b9c2788503047e00e421d830f064209342aa8b8d15de00e40e88b9f084225d412c87b7172d074601c820f03ee07442108c210f8a2ee20e8c1f70ada00d42e08021031622f42ea87730d3601d43db81d110a603ec59a47cd819e2caa2aac55517191f162cf8dee8aab13c42818191031e380421d823f006e0c3c190824d0aaa2ab41008aeb1bde167c10d8afc8aab06440c6823d0aaa10844ba87b7019e096a3dbc97509f20c5c6f785a90cfe17ac4d84555958a08045dc8def0b3e086c610423f861e0c841268c250f9a0c3c190824d031e0c5c0c8823f15c22bbc2aa8273038a1f4c00f455595de063c0c887c50f6e319412c8bcb038a007c2aa8dee8f6f1f140c8818d019e063c0c8825b038a007c1c587b695df2bbc7ae8b0095c308fc3e6830f06420934281818f062e13c40c8843b0716007c0e28273083e096c3e28aef15c22c02577c239047a2ea212dcaef04b6095c5e74aef8a0613e427884ff161e0964595441f83220634067423f8f9a0c3c190824d0a06063c18b84f1032206345f68aef17e62e6c20f823f08760e2c00f81c504e62ec43e28261019e2c4a3e6c30f06420934281818f09e2064458c8bed15de312c5cd841f087210ec1c5801f038a2ec40fe860117d1107e5cd823f031e06443e6841f08422f945ee838b003e07142a88bb1076a100462cc1fb1579312e1878321049a3092570caeb15c22ba412b823b0f8930960c781911ecd2c66625830f064209340c78191163208ec11e8f6715d12c66625830f064209346128503031e13c40c88c5908762c643e68f6501aa2ae47b3c1df0386153c00f47cf86960dba3e6c18f03221f343e7801e9ecb3d9420f841b15e93d9657d842118392c66190818f062e06440c682710f8a1edc00f87b516321f323dbc18d0f9e1edc58cc0bf163210845704c59861e0c841268c25031e06447008c591ec73d7c2018ab99ec607dc1068ab89ec72e5c1008ab69ebf3d7c1078203172d3d7e5d381f7178d31661878321049a06440c7838b003e1544612850309e20ed421c8c59041e07dc3008bc698b306440c78e0116d1312e1878321049a30940c781911796312c00f81c318b1312e1878321049a30945e58c4b18b3))) (q (ReplayFast.packedGroup 6 0x982137c39d17c1098658b82171625091632a8191004a008c0108ab3048a2ffc10b8201182a2f54204859f04dd0916122831709f2166433f81910aea0094011800703c20084559859f04b60ab474c85990e9e0c8418b82730b3a13c427f85b705e2127c78587890dce19bc28142458322009401180071a8e15d40f0801703860c7427f8261055a0912137c321062e017c13b81f084c315d40c880250046001c0f0801700422acc0e18321062e0c7427f825b00be07c413b85c70ac218ac310425b84b6107c5d8425b840208145ec42458c423c6a012c03d004906460108191048a2af455b8e850042082c5608adf156213e418b84f109fe19542628add0cf612cc30185fd159a14e456b85350cde2a8a122c021032213e427f824517361db47428b4d0caa13145d684b3175e13e427886030b7a337c29c83ef0a6a2a12122c211041a2f6412d824506420c5c73b8efd1be1091618b84f904b6173c6008bf31d0a2d4c0dd859f038a15d418e84ff17fe1edc32b85910cde2f842658bf90c420e1425b86130ae2091212dc59f038a0a143e542458c8220ac2df856083232ae45d88c591735020e34b8e6a804b160412281de804300945b5805900422dc401183dd0aa900960108b7703fe2dc2010c4f909fe00840ad817302e2064401281c51be21dcc2628e5501061d6412d8b4b16fa2ccc5bc8b9100a21dc2041c07904de1252012c02102e213e427f8083004a1f4c3a840258322020c1c680250d49020e0c8808301a2008a041c0210d1605c427c84ff09860c8418b86550bfa020a0c8c02102e2015402c805b0d1613e427f84c306420c5c2048655010709ec04187a503222c746208c3b04c20b3425989ca83230c5c27c867f171a112c59784b1059a272c2f58a5281072c240418b58804300842bc805500b2016c02b8b4f16a62c245ac8203032115e6010818f031a053c5a543dd848a1c5a0c8cb5f0812020e2258b62804300840038033004500863ed87cd0d4e008402a805900b61a94041812f09f213fc26185790f8a07dc2b740838812016c02a881a80431a9c3ed87cd025e13e427f807d0042034404186a507fa130c2bc87c50ade07dc34d408384de04bc190818f09f20c5c27f8191038a37c46f7801f04ee0e34265856f0106083c2fe83dc8d4f1f6c3e686a700fa1dcc0e288108d4f04bc27c84ff00aa016402d86a508121954265856f103607dc5e186a7161d206e5f286a716251a967af86a49023100c7b186a597d21a945d847db8f9a16040ef8245004601c4190830f1d751f3606b802300b2180c34547c589fe13c424e84f9025e130c5de8bb9166a12c42458161112d00960c7819100491ede742859f09f213fc0338df1098a378a3d7c2ab093d1e9e29381ac8f1330041008bd68e9f2fcc1008bce8d6736cc1b746af8e160daa353c447088a30ea1eecb2507ba311a345cb71170a080c5b5455b8ab62ec410d8bc68ab708041048be88a07279453082811762079c520441f842e2ed2204c015002e16643e543f98d66041212dc3f907ce096a1fccc1707be308212dc3d3186506062bf803908020fe2011c02304b600dc0c0840916e1096e0c08b71040609bc24a8b6a83032e140c0802184b607cc0104409841e2da21eec445186500865c0802304b607140c78191004200dc00f838d0d4d00865b8802304b6107c204850309e207143b9843500420c8418782470ab60f742d580771bf10f7628184f1086a1a2c1ee841d00ee268c1e883e518650f761ee8c168ab7063c0c8801f0a9e156c2f2440984661c5c20486ae8e2f00dc61244098e2e3774204471787761a2c11c844317551abe57d823919bd107e190831704b6167c0118def04ee107c353cb8116fa110c5c6455596d2082c5bb441f87fa1d3a12dc41f04b5102628184f909e213fc57b82390f11096e2048b710042096c5b88555062e0c8413886a7061e1024123802303161abc2ab87c30f5e08e40498ba10fb639fc71346af96e21a9c20480230ee61c5c1e78f5f0a0613e427884ff11121aba3b9c18f03220e2c01c801e8e2f2dc42aa83210d4e0c3c20482470046140c27c84f109fe10d47af871707fa1abe3578bbc8e2f3d7c28184f909e213fc44487c50d5f07dc3c44555881215545b846a7883e2e042228b0c8aab2bac0fb8ae8883f0c84204802116e20c5c20f855504e5096e12d85558bfa3d7a204cb810322063c700850309e210d40118b7115ce06440c781c3006e007c7008b7909e213fc20e8b6b040607fc5c28b771d321274599848b103500960e18037003d008e1908317032206343db8975081230bc3538c4d004609cc067844b1641008e3db8409159a25d4617802516e21abc0118047031e0644106821719be302c7008e991d0a37c460e8b4116b6314c1eb85548d171a2c57b4025831e06440128e010ee51026204897515921a9c2218ad68d4f2dc401086af0f6e25d42fe80228d17110c582440996e21edc3578975004610241008e55177910263db8b710d5e25d401180211caa110c22285fd0a060c8427c831709e213fc0c8818d04e61f321eec44318510e7610b8c068047140c0c7818b09e206440c68afd15a2311c619802307ba0e1402389ad0e2e08e45d381c31c0210d42048c2111f220444098091003e01045a2839d0d4e01b40ad815d0f4d0e766ef868b01f2) (q (ReplayFast.packedGroup 6 0x1d3601e8e9484b71d3412d4c4d807a00ec15a4c4b971a1c843b84c47800e04a215cc2b900820ada620c52706b206aa353c3590d4d1e9e1ac87a698770ebc0928de48877143421d84fb094530ce5f08037056930be1b78db3171930a627981b8984b111c3394c21845a02843c54c1d868e0daa60bc5e7017209d260ac47318230e946f24c0b877a35f2603c1d9057525d64ba86729807071c0e2827298033c141674be1856a2f840ef4bff8c7e19d25fcc4730a1a0e9424d42cb8f220b2c2f38ebe8597198c1a881851b621e443d382cb01721bec110827697e707cc031827097db14346da42cb86a6149c29c82cb03552b163348ac497d300ec01e82ba83e709dc0f982708d63143435845cd98fe31cc0fe8c70811302242e64be5865a0dc2091c6310a1e048a5f0c2b50b0a0ae25eec41104cd048e0918db48d7b1b3c35e816a97b31e6c33a4bd78a5e06e2177c35f05dd2f562de866097a7143421946a18d421e6a5e7c35d05dd2f2e1098d50978f17cc33c447d8bde11f25e1c4e909392ef627e84ef09392e865d08c7719d208246834bb99b920dba5d6cbad1a6a3be464d4bad975a082410a8d20976b0cbc07e81969763015402c827085470c6c1518248975f32746ac81fb1a792eb664281fd19192eae1dc8ea1007e091a347c1ff1921188623c86470c561882112c2250d1d2d161ac8527168a3afa5d4cc95193a080c6534b85836a01740db4ac3843a2b0c10c8ad2843b2afc5ed821d17d514165c28c9487230e442824ba78a420d64284813d16892e865d08207040a31fa5d0cced043a31ca108cd5f192a08446964b9f80ae05525cecf011cee19e25cdc2771c1609c25cbc05909291f2e2ef87ca972304d416949b18a1e26c25c6c5271c352e2673b8dd903de018c2634b85991607f46534b81868e0b8c1b74b7d827218fc16a4b79829a06ca182c263060a0b3a02fc53106ca017a5accb5914a92dde2988e1f0ab606d40db85e70c6e04bc05c8dbc96e304bc0d545d78c6e14e223ec5d708f92dae318811d05752da62d0864e96c716f42064b5f85c20daa5adc5e104950c0670f85ef06012d660f389f896a7148c7694b4f807e12724bac9750f392d366ee84c6969705241e184c6968b36bc0d54b419d7e37dc3d34b3d89d23c3a59bc5bd0cb92cd60a28e8296670ef468845ff8bfe0922597c36501723882595c62f05752c960a08efa964304f4290836b1b6606aa587c6f10dba079c1708b0e963b11cc7244b1986aa06b2066c18f0512370a065c0cd01952c5e0e9811905752c4e0f38cb51e563532587ceef060a098a586c45f195d2c263098082960b37241b84b01874a10da0fac3dd0c9217dc1b1822715ad017e0fa805f1c412bf63848afb9b6236b257bc1e705c235323bbc31b061a0c843bb4af586360c3415b40cb8196007a579c109003d2bbe0da8dc702a9188614586208107020c0174aeb856e0ae402081de95d30b846794ae7851618ac7064ae58c96381a570c289003d2b7e6d683551e452b762fb8ac895af09cc566827695a3345c66f81fd19d51dde6e68777064d2b3602f8494959316f43064ac585160c9a127c24f05792b061158560957b07541254ab98d66386a55bcdb306d52ace01f83b8956300640aa4aad881e39f42024aab80b207ba554c30504c92a8e1d28432950b074c12549e5853e0c9a4d8c123034502d619e8511016a068c155824a935b08ac23e49758d460dba44bc34b035920ae1a080b5049917e62fc847c8e970cfc3a5481b827a14840d54811823a12823edc3a509411f4e17682f8849f0c6c12747cd8dba1c223e5c33d03aa089c12445f18be217d42b047c58d363c523c3c6630f0d0416016810483230fa40c847b783163d3a3d2c3351ea908d619882348f1b00246df46a58a1e1a923c4c4731e65109e22c84268ee7149c76b470186663b4237fc3890dfd19961c4870088e30e2423845c58cca1712112c1bf04491dc619a8f588a73149c29c450986a614221d0c3e91cad00be01783a08edb0d04759474b8a1e3b2a028c0510e951d6619d819e863b160c18e4725808a1c923a8c4031a85078e02281e28e9f0d747a147179cea3d62373c36f1b923d6236bcdff1cba091a29cc3590ce1142628f8ec488c7142423185388d4f149c6d8879103560b1c33846a5824618c424f469b8152114234bc0ab1e691a2e09a8da48c8317dc70f45bf85c20be22bcc33f033d0fe603f802907f104de2908137035515b670486708ab714c41b2867a8aab104427345038c623c1a278ce110a6d126618a83090bc2093220fc113076d102628881a087bb0d8c2fb86788747149433d8677068a179c76c81ac873b192472d430186ca14c470f867b0be6396a16bc3650f190b5616b830105a906a62928df503510416246829702090c760218498850b100c736427b80ae03ac0b6815484df32c465981fb18d9098602e80ce84b7005c71b424587fe15b20c8c1670dad019e2168dfe80472e24010c1910042156c12280250046019c0c88021048a0094011855b00be096c10d8b251866112c2228c5d0bfe311a12dc1910042156c12280250046017c5f08b13089611145f985ff17c909161228be9042a2e6a122c21b074500860108ab2832317f40108ab3048a06445f98217182106460108191004a2acc122802304b6019c137805f0896) (ReplayFast.packedGroup 6 0x10641ec83e1195a329474d82450c0231ac6548c9d195608f42b485c10baa1dbc3be820b1916070c6a181df05220cf4313824d0c222b02650c3d307c23282142c2851a8a39861e98d0e9b370eec1ec8d9a9ac307e46b04d458b360f3c1e48d14850b16e41e7859307160edc1da8e611f8a3f047568d4504160a127e0c4650a1a16e42cd85e10872182c125841303863f027e2ce61079e3f12142c2851afd3f162dc83b50b36164c0568b971d5a35141058fc383f235626a2c2851a893f061ce8d431d2217ea730c3cf07b239842c987691aca07fc6c14e618b7211941da44b182c612c427145938caa3422210c4210056164c7304d8f9b1e0f4c6c64d9b9b360f4c6ce436d85ce0db2582cb051b4d358e1ca8d009ac3358c1e98d609f7f13ec276849a9f7b14d466f456d8a3215b2623c50d0935004e0098c469a8335141e98d408bdb16442f64fbb8e021c8409b4fb986c619e27d6c1cd19bd3cce05f8ed89def0ccc0cb41dd83b60774003854909292d4e2878f328f1b062c3c64b25865e3eb20d7c351035d17e60858b24864308bc2fc430f86ae2d4a011c32100461744187824c8db70d3c36d4e4186a639020a8c3411ded017602e81508e2f0cd438b4901920613344804fb79f6e296c26d88789f6f137c26c887c9f6b0d4c4e24bb9865e2ee27d9c34d06920d1c4e74fb1866a0662530ca6109a629da7d7c6a11b4d3eb619a899e9f573ea454384cd15053ea626984d915312dae1798b6a9c9b004400380b6903f134c26c881e97732ee40cc4c9f8212393264ccc9903f6353a347c68f1ab6080464f468f842e1a3a7d3c5190a3614544b64fa5869604da716c34b1c593e8e3aa8536854f0a9c29b45ab8b5615827d0c9f1099a27d27cfca6f1f3b133453a4f9b92d63e6626689669f2f00fc1da4ab388622aca7cace870981162631785889f27010c1d9458983aa16227c8c5191c253e3e1978e12879715241e54f8d89f613b424f4f8b866a065a2b6c56d0a6d3e2608a817e992707dc1068c929f07070c7c1424f975a093c5f58abf1f0f08245d94ac3869a1e1a10ecac30439373e005828902222f824d8c33f136133ee23b8dce962f31d467d820919cd1b9e19a86e695872b0c10b821b181d0a8e19e81d3162e0a8c15a4f85865e06627c1c1c704913e0674e843694fb136c53e4e4d88f639327bfc23b19bd15de2bb857b056d3df609784c29edf3dbc1d94f7b865a248a7bccdb317c93dde26d89f29eeb3dd443e84d514d53dd626d84cd10fd3dce7b9889909aa2a627b9c4db099a226a021c04500850a8e19e82a29ee30cd414187169edf0cfc08f803f03353db636587ce9ed70ed40068560989b313405b4f69929e246c3b888aa9ecf029c00f4dcf8512373a726c2891c9907462a481d09ecb0c6c1868c329ec71c9424e82b309353d867a985e48cff0c2433f4af3946e206c53a403b80762bca7afc6c10ee13d761408bac9d9b0cf47664f5b8afe0ec2559c57f15653c3e01a8af300f90af601a82bc93cb3be478746cb865e0cb446142a78d9606aa127c2a713c9010e19e803f0086093a7acc31b061a0af27aac2d902f93d462bf85e49e9f07e466c47d1865a1f42791c33f03162b866e68ae1064d3c6e02e805502f5102605584089e2b0a044bd4f0f925209f448d4f0793c6137c4324f058a360d2c780c5370d9606b277ec6b303593bbe1a78eee9df713ac0794ef985020a0c48a4ab180222ac2779c50f0ed93b9e65887211035069e1aa8185034d06be290813d035d31663148c589daf1dc46e48be49da309f47684ed3849a01047794ed184460992735c7251e4e391c21b4c65823605fa12ec28701f6319412e81fb1cd53b2e0818c7719613196143833301f62e34632829884bb0d6409a825c85a31bd4168425d98022e320d3cdb10de21bec0d3825d059d3b161438e269d77391c758819a97230d445c847898a1e1e22759c0ef064d370e6e18a2c9d1302bc741c113033518761b2827902a903be077861d051d38f61438c6d86a231b25ffc3530c7e2ffc71e8eee9cff07bc555806302e902c6288811301611c4638885089cfb18c47734e7784123562736c35317fd39ae1a98527026a1af635e81aa9cbf073466c4e5d850e317214ec32b0539396e0208246816302c40ce4e378c8e38da72bc6230cb13956323864d1e3938de3268f5697231b3c37a8b909c4f088c19886908f0b0cec3c2482b8bc220aa5c8c28705be2e42710c2df0539383e16d8ab698bb0ccc62e8cb09c17192c7274e0985be0b4a703c34f1d85380619980fb18ee1c0230fc61f08f60a3a617c359185d0a6e143829a92eb0d344ba4df786a62ffc31f81391c7d37961438de49bdf12842894de585b63d425a0cdb10f222d026eac2df05312ffe28f8bfe9b8f1b046584dc385b629526dfc007077136f61748bb90e0131760818c5c9afb0d7419c837c8dfb18fc389459d8b3a1582136c6ed0df9022613680889abf0d4c31f8e3f0a11354607b81010d3100f6124803d1a8715ec0f04d298c52383a580c45f1601341e60884fb1c392b362cf8acc99673bbc386c70d06d532c61998103032d329e1a3836e96830d645a0481b86a2206a64dc4731c9532462cd864e991b01146944c778d861bb414c4c6d827a14841698f050355319637686ce98bb375414e4c598c5a1582629c24d0492)))) (q (q (ReplayFast.packedGroup 6 0x2c2c2b18050873f1d6c11e839f1766086c0688aba873f082410180d1157d08f6578820315d90576245823d009605745f5423d873e122c0c880e50096023c1918311049a0eec0ae8c5b047a10144d1439f89161114013804b0b0205745f5839f164e1d6c5e4439f8916064407284ef09fa08040ff8ad3181e0e041ed8c6109462d1c2478a8e80db2c9c58a82031621009e245819101ca012c33581c30886009c63380250b021794583841d00da317c0aec58f0e3901b633480470b663c72023c5bd1025009e221848b009615ac20d84b715b2011c013839f0e3e377c35487670a022fdc10b820100da304c5e88e991d0a2d240ae8b648a03317c2c78e8a896f174422181910c120c8c1888ead088a2cb4068824c89630a44584448b8322307c25b8c230962309c2fe848a8963064460f848b0962174425b8c230af619ac19186690622070c2cc8561001e077c126875b17762f7c10080d1158d12c60c884b1183d12de0c88c1f088611146158b1b0eb61752258c4451635122e2218c2a800319a431a86510cae0a4462a8c0d09160002102c66b0cd2070c10243a18b7a101218fc445165109462228ae2840b15ec18f419187a20eec025866904a2102c25b8c2315a6011c1d085851d462ef45a386350322059c24582ad02f61a4c6078c63040a3a1c5e443a187a212dc611825115a6012c630848907421c5438d8e2b1bf638642588c6316c23a1c61644b784a214041e882510cd2087425b84bb8b0a3a8c1568bbd0c6912de27e84ef09360f4412883bb0816012c25b8adb04362fea25bc48915050efe56a821b17dd09461e883bf1d460e045c384b704a22cec10c8b38896f0f441df8381096d094602583d1170e163c128400182d212bc0008692877f0f445c384bb0b1e012c1df854f0e9a081e1038bb704322eca103c20704062f6a3a6c74d16a2080c5aa474d806e015c0b8872788d201f22eacbbb04062f7a2a7c3230632016406a81f315551406563821b17bd132e39380508843108457f44b79846301410c8bde87b7010474b43d18b7a16cc2bd804b0cd619a40e188190ac10606191831103010c7e2db85608097012c3be8b7f07c22ad2072c50109de10d4012843280971df401b804b1a86323407285d5186d060606b824c81cb012c64683d316f5012e02580550efa060400b866b0cd2070c18f83db01ca30c458f8c370af612dc2b040e580961df40c0831f07b6005c3358669038603942bd85b30ac10c7e025805903020f442a78055063e132a2a7c3d91789132e1ec8b22863f0f440c084bd088a112c6278599063e2e1a1e8c77d0096060425e805518622c7c1e88c37096f16642238c3c87f3110c59641818efa0c8c18880d716fe0fe41ea8b7b0e4a060412643f98efa012c02a805900ae035c5bf8323002e0c441fc8b611d5a09340c083d316ad0fe65bf866b0cd2070c1fc8bc9162215ec2b0859908962f421fccb7f06320c8c138866b0cd213dc27e81c307f22c9c58a857b0ac2166c2cc84cb166212dc59643f996fe19ac33481c3170e15ec2b0859908962e3a1e8c04b0efa01645e0831f840e1df41e784ef09fa17543a68e9d07021eba025c0370efa0c8c188804b0716153c0ef8ca101ae09342ea8603186e0f4c61140e598460f44624404b864614040258ca301ae0354046404b806e0f3c03e815b0efa0c8c1888319063e13f40e1801f01ca328c06b80d5193a0a4478780f302e230cc0f9824d1cfe06046548bc115f22c7c60d8b3f037a012c1c183f899530f4c5dd8bdf03fe3012651c3cf006e01f43be84ef09fa328464685031d39328665083e307a630c2650cc1b07b2307a64ec3230622076c0f0858104991df63be8b7b079e322e1918311191532562ce83230622308c645c7251dbe37fa635c59d0386161c2d58c2d979208045f54ac18b562aec2ce8ac115a52f6655d8ac184062afa3bec3e70ef922261c683230a020c440e180d700fa0234126801f193e076a3bec59d170d1dbe0de829100fa056c1c183230a02035406b8b2715fe0234025801f1e1e03945a383f989160fe22cec1c30af616722d5c66b0cd20e342d5468f94ee17ac4eb459d8cd619a41c6859c896f0b3425b868e8e9b0f7c604468f84b2272a1f2c64d09810f6e34783db07ca306a347cc3107aa307a2eac3df07ce306a217c42f049915a65e28053186112f6335866903860e2c2c385608977159c2b28c2c877f1c9c1df44a58d023c621bbc2f106ed10b619d819a8853173410a820919ad0fd629383571b5a17ac3698bd8876f11942f0860a84b70d2c28d8e12848b0ab43a6421180ae00d425240458b36091400384950b26091412d80390caa0114108820503f2322a142cd9b1b3a0f8c6cb425b848a164c12d8037050a37746a0820b076d0a16122825b079e00dc0038593050a35846a043b79afe0f4c6bd42858b3637e212dc59b079e09140038ca1076e37e41fa42458b72166c1e7828504b619442c982450caa0edc1fa8ddd07d21a3c6bd43f587d2365a1dbc593194632746f581ff1929096e1e785b9076a166c3288593050a09142b483ef04b610b46ce8d8307ea08046b2425b8b720edc1da850d0b261754300842904b6085c6bf425b8b72166c76a88890c8e12ec25e825a8bab085c6c1456999460fd464a859303fe3272122c3cf19420e2c1db83b508fe) (q (ReplayFast.packedGroup 6 0x161c392804b09de13f415683db18a2127c5a18ea1091a00bc6248565195e168c2d285a1186215a40238c54805f000464682ad0b0e0f6c27784fd093e3a742db84bc804f009c0008c8d005e18c40284053991a18c474e402f800200bc2c383db09de13f424f8e9d00a3117c750402f8002009c1ff84010439009e00083110b0e1c941918067085d00960178001097a009c01285a9040d00960138025005e16bc0c08000804f009401380010b0e13bc27e838100a1009601785af00021c942c3838b0cd619a474e8ea1004a38d4586402580023a8474e802f0b5e1c9458680010b0e009c26484bd0b423a8401780250b161c9402580530702081a029c0530bc231a2029c5650b6217843b28c39179a347471580530b2901b602980478c2616543918626805f009c01280010b0e1c9427784fd00da100c62d802f07020f6c24f85e11d4100be013800100da100c5f58047186e161c1c5866b0cd2303c0ff8bc91c6a00ba036cc8b0001011e000839307ee3252013c001004e01b40238c6b000212f461b859f17c608045e0404780da009c0418001191a01b40e185870b5616bc023406d8002009c2c381c315822b2a013c3bb08aa000425e8587071619ac33480270b3e38d420680010e4a11546578dfe804f000425e80270776009422a872500da166462d85e1081a37fa036c02500021c942218c6718be16f42f08dfe804f16bc0008c8d008e2f62012c455000212f42e88025040a01b40138acb004a08140368ad3157e0644012806d0002161c1c5866b0cd238d40de406d840a000439285d106460c4412684bd047a05742d2806d186e2f8c1018bc080db057400087250ba20c8c188824d01a212f42d28205088a01b20aec0010e4a17441918311049a0574068821682bb000439285d106460c44126823d02ba30f211ec0010e4a0fdc11e415d8ba20004392832306220934000823f07ee057211fc0010e4a08f60568dfe840b000439285d106460c441268025097a16742cc8205015a1d4210bc44507f1081656581bd88862b620c0c74719190396350830e80a30f6c24f404780d20c8c1928319043a086c127402f8886317a012c5d108aa000425e80250b3a009e2d18608804b00945c7844316fd009600084bd0b4a16640124001804e1154000806900a21674017840f1bd500be00080510b3a00961028c2c8003009c22a80e50002012c1918311038600bc2bd859d18362b2c75680251872093420d8047187a0576068815c808f19ac3348599008e1582012c0010b3a306c2bd802708aa0394025866b0cd2199c0e180250bfa2be461e841d188a011c2b0859b0b6a08fc621402f805e01420aec447163d00be0e1802f02ba060456a85810b562f620c8c203157506060c08b8b071a19ac33481c30b0216ac2b085a317ee080c5e841818386060461385810b5617520c0c04b0b1a009c2b385b10ece377c3bc81c3030200942c085ab0479060658180d1088e2ca20aec02f071a009c22a80e5009619ac1918669063213bc27e81c318b6308c56980250b022bfc2d5856117d610745e485a318be09cc12c89dd078201ec0ff89e910be303c26881910936279a017c0270ba2115430740278002012c5c180270ba205740178181186e308c569856b16ea035c21082448303167456581811d5900be0ae8b83004e0004025866b0cd213bc27e81c304a2306c61b83830ad615ec10b8e9903222cfc2518c3f005e123c38a81bd104a15820dec58b0b32166c2cf8c3d18862f042e08613037a1a2210bc0011812000410b8be284a305742ce8beb040237745e4424587f639ec5c7420584363e1a0aec15d16e9064633484ba82bb2e0c01385d100a2057401b805b07f603540c088890796077a0aec0510436080c6ee8aba80a300045bf40278002012c0288c1b187216045f18603186e0574565803703c20a4410c8c0907020aac61f8027167d05763018c370107086c5f1405183860e342ce80511846316c2c085ab17d62f241008ad3006e016c1fd876f03c101460e180510b5616046f583fb077d01465ba820316dd009e2b3802f0106377c2a18e64800306442458027000231240288c5102ba012c012858117ce086c10c8203159e30345e280370ed20f6c64e8c5509622d0a0aec1910002182401381910916000462485670b1e012c5f3821b04062b3c5e287690b4a315475284cb16b901465f3821b04322b3c1c08c0c8003009c2458191009615ec0288ea316862ef400040518322009c02885fd189e112c5918acd004e064462880510bfa313c5f3848b00960c8c18c84ef09fa2f14139825903fe303474c8b430946123c4ef87dd040901460c8860b004e06442bd804b0cd60c8c33483110632070c2cc8561001e351c5f3824d18ae0144606837906d216f43ff4051804e122c0c884ef09fa3a641228b43094631442478824804f122c0c880e5009619ac33481c3004e01442bd85990ac2003c6a385fd06460c44126815d0836011a0aecbef063e1d6c5e6820101a22b52028c48b02ba106c20e805118b6009457f4051804e122c0ae841d073e0144012825080a3009c245815d083a01420aec02702ba12dc0128aff088a0e7c57144b782ba009c25b8beb15fe1114593875b179208040688ad2896f009c0ae8051873e11142c7804b165201b458a85a504362abc3b48ea51662) (ReplayFast.packedGroup 6 0x1ed60e283bf0f920a043e1827109361ed43ea87d10fd20b843e347e9956a1f3a25ec1c5097a1f9c6ac81fd1b091f9e0fb820f1acd1f160e281c30a0207dc1068c8e8e3f0d2c707881a8abf188c3bb429d85b60a1c14e449b838a071c24d455d85b61c5a010c35b004115461978b048a0f0d3428345298fe21fa417087e68a0f1a047c8449b86c61f12233c55d0aae15442af8507093614a4233871e956f0b843fb4ab58e1236c43c88a72955f146c70d4aa384fe0daa162c18d058929ce3d38c171d7d29b628d836f17721c24387808f1b621cdc0d685370172222622a80dc910309fc38b4271838a071c1b08270904f146433942cd8d0220ca162c66706ca3732161c82705860b1466742c3859a0b0c6a648279ae60b0c6684825838a070c69e8fc31ae9208613e86da903f073413e8d3c90331e5418747ff88be2a8a20dc1c50386106a1b4c7ff06d109c60648270897b07140e184bc9027325c0fd8d4c877f070c0e28e29001a005440983bf19ce1ebc0fd82f50b7a01f463a43bf838a003400a81f7041608346398ce905ea0efa409c1c3038a38a4006801519ae33641008c710b7a3b9403e4811838a070c6778cfd03ee338a407c46501c500860e381c906723e0c01083268fff33bc0fd8c808b9b36a471744298852173467681fb19c10bae31f8c6c84bb0bac12e47f185ba0b9c3f846af8d221aba3efc3331b791f762968e0a856f003400e81c903860adc15a863102511ef668485351a091ebe3d787bc8f8b17dc13947bd838a070c66d8ce903ee33ca3d7c1c503863d3c673477d850e38223bcc2db1c791dde16d8e5c8cf309dc33c82708edf09dc60180ca8d671acc0d5476b87ee37fc5b54769869209fc76b476795f61afa3b2c361019206c23b1c0eb06e51d5e13f8e2e801f0304007475188f6052c262474d8d02129218fc32f063e020a3a3c5eb0f0d15ae2b587088e4736c46d242c78a5a19da121cf331b5909061208243064d0b0e16382c31aad0b1666882c5199901ce03c8073003d18d60db861b861206821e3c061078d124630d84910c69003e0078db68e3f003c7b5471d801e319238dc00f15c11c560078f228077003c01d46ad801e3162354c00f16691a860078e368d27003c72a40cb801e032a344c00f0eed0c060078300873b003c1ce4679801e1ab2335c00f1e3917c600785f08cd3003c7a5411b801e046a2f2c00f1ead17560078de88b83003c78845b1801e1f1202ec00f00b916be0078e388ac3003c2b0401f801e007a1f4c52d0c9619da103c3e9040e31ea1f4c3e907c2342a2d5c6a30b3f0b6c653459d85c630ba2cdce270e150e2e174838a893711cc24d459586360c3415a458f801e02747b3458d801e028c3b5458b9eea29b453984d1110115ee58b857b18fe0804676457b8436080c63945739962248217cc2e705060be20ddc30f1b5e36b2018c1bb0ae600c478f456b8f220c3a2b4c0c906c2379a252c32b0ad109466d887911b4a0944252456985d20dba2b3c52f0321020e19780828acb02a4123456388d22b222a7c1350379085628281fb042a359a277c76309de082c10781f71ab913be27781f91795150e2de865e8a7b0d7c33c452b82e2131a285ccdf19263262280cd231a5e080464344ef9a9a07f46b744cb8d022b0a264cab71f4912f669e84bb9a92080c69644b78c6e395a0c8c0c9032112c604780de891f1b047d843e3811e03721c6c00106460c44124438b9f4a36cc3e7415d86820f8a007c38d0716003c0ae448b8e5e1d5a225c3bd089905760ae881887430d8c1d0444585062f92221c4590a6d10be234842180f6038220ec5e7089900be1b28278804f00bc013441b9a96361c0fb8d6888030cec73343ff86aa3eea1bdc6550c1d0cde19b835f06f50fee17281cd050e38021fccdad082202fc22c8ed887ef18c440843e38152372a1ecc1cd050634ba1ebc27f07a3088c1e5c0bf15bd0efe2de807c84db09b414c43a18bee09da156c33705590e7e1b28f4287031444797437787ae31fa1b4cd391a560804644432580f605fa18fcdc9032d0ab61ae837a854f16f430742858e5a3c22128c12f049f18dc263421780f63e22102c5190949005e32a867a801f085c10283cf1dca005c007807c847f0d747534217842e203a11ec35b1c65085e11e824f042e08fa127c251049d085e1e78205002e39a40078de1071a0e2c32b865508d61284263821684a30f9c1e9838d1a25093e1c6838b1a1a0f7c685423f847e0e3468a838b1cc10916295850b0a7908fe1c6823f1a060e2c1e98d00847f0da41c5823f07a633d211fc38d19ed08f611e838d07a60f8c688423d871a0e2c142823f047a003c00b8205079e0e341c58de11cd2195c32a84c7094214fc10b423d847a0da46bb83d91af108fe1c6838b047e36541f68d92847f0f7c1ec8d98847b0e341c58d8f07b2362a10ec3611e85086619c8e66842f207c41384cf1041084e1de868e840b0e2c10283e1040f0f4c63c4205840a0e341c583e91a1508161c68c7a837b146c1a882a683230d840db4181866e0dda0aec4690741034619b837c81070d341b740678d921552028c4fb17a5012e2398bc31de1011e19d8ec6805f083c01382131ad9009e6c8820b1b0100963de80bf0fbd00060128027000230345f383d104323122000c025004e00046468291097a))) (q (q (ReplayFast.packedGroup 6 0x205c26988290f122c742c1803f0d2e0ed23bfc77f1052135426987ad102e122e79a808f0eb220343408519070601cc40e844309161d223bfc087102e137c3d6819f06123d0a38ec1610752343a007c365001d189e23480e28be3067c79a830b0612028c04c862680e7117c0394373870202ac28880b1020e17c2188c115193e1144120814900de05da00dc01b1e8a044c083861c8603116c29b40878a5e1d2c239850f03160c046da8373093a0674316830906220eac24881b5010e0412180c52f08e6043c09086b90f6e041400f83c306011ae629784730a1e062c0d981b70c6a041418c8e728b1b163433946b586823bb200dc1471e863d1400d8313061203141b98efb04811abe23280dc8d5b1cf439587488d271a4c354c8290d431ec4406469390521406325852d1dd620c41c283871e620fa42ad87e50a02179c3e08517017e114c6dc81ac8cd70e141c385170899043623d814b021a34ca334c5f307d119461c283870a2e113a313c5f90c3a07140d8461b8c3a186a2f8c1a1061218740d88635028a17c40e2461d818a030400f461386c2032c0d8460180ba38ea2f8c4f50585158606285608bcb3bac41845d58d020dba2e4cb2f08a517061e68d1485ab079c16a45978446099a1fec35507f9163e75f858d888e1e9a2bec41300491586060805d0701155e073801f075e1272259c4b30a7114a6398844c89870b6474044038cc60e241c38402857f392c261864d057d14061a4834b0f7112f613f834908c5126e3318389070e147c39d850888cf051c40a4463865e0ba473a870087fb02fc1fe441b811e341a201c30f0a461cea1fec385070e14946fa81ac877f06141c4838709ce1b540d5439d80f605da1b4c07b02f50c062978ef085db0d343318223065a1aba112c38707121c0a050c1bf046e0892039c3a50a1a045c5a9801d0f1e11dc23a806d014201cc166c5b5081d0b162de845f081d0b0e1208e8d0119082e083824083f307e41058d4e856b17846eb42af865a141a14bcabf1bc10a56064827484df15f42e48024801b00345614245801a2aea007c00d001d01ce0068072848300342c64211801a163a0ffc00d0e3900ee006803a8393003435641c5801a1aa20e1c00d0d41059e0068692819700340654161801a0c020a7c00d073904a6006866a823700342f84105801a19a2073c00d023501b600685e480bb00342ea404f801a1702016c00d00b900960068560803f003400f40218002077a00ec24109f6304200dc19b033a0c2427481b4802b0bb47b8400d877e202c00a800d05060084775849b059900560ff800d9dd61ebc0e281c31c52003401281c5002a070c00d85bd1cd22ebc16687bf0936033c13780bf0fc5003601281c50386003441284ef1dd60b3470f836504f216f4300801d156e14041088e52803b155c00a8de310121fec402845b18150036012800d003a394c77582cc803b07140e18baf005a05cc17b400d803a0054012816f0c3a003470182f70a5e0abc01682cd08c609142338128805b0abc14882d9038a00540e18d3d1ab212f45d78593083615c4734840307fa36241e78d7b1afe12240364025838a005400e81c3005a013c77582cd004a0c2413c815902aa156c07381710caa2eb2073c1c5038613bc32882bb0a5234bc0b38cc0804b126c0e28015003a070c00d82c5029e05641f480cf01ce14a408284ef196a18043de8024820b005400d80cf038a070c0b88bad0c020382073c1c903860bcc15a404f838607147148cb7038604146658295009e195c69c404f82c2039c32a81c3038a34840278d9f1a76165c30986b8852b070c69782c3057634e414a87ec820b0414161816783860aec0b382970fd90b0e0e2865105861fda0b3c1c51aaa07e46b84105838a070c08281670c4e195c1b44627852e1eac17987ec82cf05840b38c6e820b16f4006801500fa195c17987ed052e2042016c1c5001a00540e18cc31a7a12f44128baf005a195c32a841b1b120a5c24685710c26189c3c0877f0d6a37f4409807d1bc2056c66980e70209204e1e784031c6235ea3e2c46101c51c7e19f84088b9f386c6d98da08a0b0cac38f44f9862e13e42e7421585ce3dc2104c2150a0a34b41048d48859b20bc166880a8a0307140e185010f8a204a561c6ad15852b2e392804109412b1e67f8c83040233c2561c50f0baa36d2560cddd1f29171e30685c70c1d10ae07380490d0d0e3e043842b071d186e0d981b109d2186a55fc00b000e055255dc18f0b82008a55ac681110526b66468436804f009c66f483385b60c7a3ffc32f0e121c2c6d886c11b4a05840cb47d1869e1f420a8c69b02a1090628687fe80030004120438b86560e2a3a8c52f0ea10c8e18a83229057176c4d647f1869e2dda3eacb8515dd1f461408b0e8f93147c72042a382320a8a3e3cf5b1f251f0e1958de48f6b1d2c7b7468985e639f2191c3230d111ec61af8278801f39440078e24856f089c415427196d61c941fb41c795f61d4a093c0ad16b500863da802104e20ce40e381c3048e02a409383391dca0bc415b41278fc61ec43f681c5001a007477287ab024e03ec3fb81e7197d09c601081ff90160a043f1402183fe202c3da8b95004107fe3da81c7038615940ff832f0f6107fe13887bf093607fc4194565868215920ffc1c503861fa40ff820b1a59) (ReplayFast.packedGroup 6 0x14b432587dd058e371426043eb87d62a32403ca5f09b229ba2e5c4c50982052473c43eb89b22a7a1eac9c705b6270215fc1470a5e0afa1bbc3eb07aa0dda1f5cd1307d631ea20bc51b1e010a361468f2c8117172c0458416900b023c3a446a7869a1d4c3ae86a70d461752401c2e706dd200670884428bc7178c3c447fd89d63a4a3fdc4591e09178e7818b1c8bb7178c2ed80248e9b0d343a647f9882a0172205cd43191a102a3fbc34d0fe70d5c7da47ef994a058c66a41d783ae092a3f6c3ad188d1f06276808c8033006423d8eb68b3f0cac2cf40af82921f0204fc09f015d1fae18a8b850b5d1f9644187e389b629ba3ecc1e7059d1f5e239850d0a051f060a1801e880f0f0c20347bf86aa02fc34247bd86ae1a1229dc14f0be614f209fc14f1f7102be057801e800b04fc29d800487fb11dc1fe45ab8eba0cac2d547bb866606623dcc2e114a10f6e11383391bae091c2c083db08051ece1ca84248f030d343c0478f86921e3a34ac3411d11151e34a85468f5f16e430347ad8e3a0daa3d5c0f3003d02861878a9a80e701cc050442b80e610aa018c07300611e8e0398d50800b01cc002469980e61a62343c0730d0d151e03985468ec301cc3b0469580e61a521c6c979061e26ea059c361031a178419e82270f963a44562838d0166046c066876e8b4f10142d38aac8f3f1784580478f868e272a3c0c34913ed1dd61438eee8e8b0b8c55c471d85c62942139ceff1be209ca354c7210e011a86474870114051a4e79581ef00c634fa2ebc7910bad1a162f584591d9d19ae0f382e10502353230cc06d0c1d17b63b88103050e073416e8c768bcb14642e4c4590b8310446d680bf0bd63b622d0cb911c3516361a6832d061e09fc6d5458788b217ac2654545869609fc7bc8dac8a031dc425cc7410885126e2a185bd0c1e186430685a10251119e0ed8eb91595100e64684a087fb043c60843bf9b621e442c643058de21b741a3828103ce0c121c4c2411d050e1e2868211075e1e3a1c2c5a70e390e0e23c802485ff02e47a24073870601cc41a41d983b22caa112c753088501ce0398e53044a156a039c0730f81089611283850b8101ce03983fd077e1792039c07310521d141fe4073870e0bfc2f2851b044a01cc269881709361b346d886c10ea606640cb8537011e03d422a8d0708050e1e2f2851b00e6060c1c4838709ce1b54233849b90361fe2233c07303060e1c1c485e50a36139c36a83fd1052119c6d2812f0fb9119e35483fc8807110c40e43fd906a0e0e201815b07060ff2201c7ad08060d4c3fc44218c622fe2201c5e509be205c1c483870bca01cc7a48795044a146433985e70eaa14dc22a8ac887fb179428c822500e60e241c38f490eaa14dc1fe86c9080610843d1869309aa1c0426f88070fd61ff43188bf908b22002210c5e5044a01cc1c483871e920ff4364870b065e0d341b78da702d21eb2201c4030842179428c822500e60e241c38f490eaa14dc36687950b1e1eea210c5e500e60e241c38f490d9a10840978da50f8110861c483870bca01cc7a48225069a0ff43648da701ea1c2c197836f05b205e2201c5e50a3208940398389070e3d243aa853708aa060c201845b08ce1f5c3f980c90841119e2f28519044a01cc1c483871e921d5429b845b0306100c24d84670fb2159c403446780e61794112818309360d4c1c4838707fa1b247a4870b065e0dbc6d382d901ea0c94233817887073b943d64225844a20d41c18ee507fa1b2403987ad0e023b243f743fd80e617940c18389070e198c28c84e68707140440642258bca145c11285010d410896280866d0ff20894342879f0eea20a43e085e50a8a206c25c85350da20ff434f85ed0cd508960398183070a0e1c017855b1c3e19040b086490bce017c2dc871d0706089439985c887070e0c1c28c19186a161c5df81fd17451c766f183cd00c20b5a25cc5e50a2a0e241c284b88a0314041a387f88a03179434085010bca1c7441184cd10511dfe0a7867a8e3b179434088350bca1a0438e8073065e20a43d687f905c21d643f782870efe18dc3bc87c10c821f941408cb28eff17942ad83dd0f821f9429a83fc8eb30bcc1fb8b6b0c62161c32d8bd5029e1dac2f7882b0e491c7628085e509aa20a2280c5011069191e3268647004915761a3855c8a430cbc09e85210d6501ce77580731061068e1a080a903451a362308d068ca314bc08281b8897304f440d868d0971070e2de865f0386385a245c3a5058901ce3d9848b0a32198c0398389070e208c26d84d9099a1eb440b8829003601ec3e08185044a1cf436687330e56194440e80ab08c2036c05c87a68ca30e0c3a484590ca2023c05c846901b51a4e40184db0f45122e0398835077f208c266869280e7122c41a83bf103a1dfc3d68759101a1404039882909a6205a1dfc77f0f5a1d64406850110521fe42698817077e14d438e8e53028a05041208f348e3b0e0c1c387c110361b343968425011e3cd21dfc759101a1e043fc83470a0220a41c1871d0f8204f45c983be8f03145428d8829073e1f023bfc4d50d251d1628086a88d5b0e942308fbf0869122e287874b0fde1dfc3e0835909161eb435681a10e8a0c24186880d0d0212940dd870916821f92356c08f0f82061428c866307060e241c380ab0d5a2072245cf350916)) (q (ReplayFast.packedGroup 6 0x212642484df12bd21161878970906b177c55e482b81aa15ea319c633024a301a414ca0309be136c4ef45b58b6a183240bc8671b5a2122406c7530fe7145c22146ad89be29f204fc5af013d0c1617083048bab0d342ea452186a214822c0c50d0d590e260058388852f05c414b40218b0200823f8c45915c11ede334882a8aa70ccc41a453b8aa614ea3b7c32b13811ace1a588168b070d943f844918b061242342c34b0d65094628c82508cef0d843b743a386920d2c496408786920d341a5893280630e8c0188087021b116c53f408787461a1404386810219021e1d1808713d606ec086c10d152d021e04383a312c504362de852d0c9619dc32c865f0cd217bc57882f6810f0e8c34280870d0200bc54b4087805e145c44987f3021a021c54b87b705d20cac4ba84db0bd6279a3f9c5170f8227ac54b85eb12ea1f4e1718a468f830cbc48247b789b6286a08fc2e3023d1b9622c845b14b11a2e37283e88d0b00c4278c45914cd0996132844704c50e8e22c803189e200c41d1868110ca27ec1f486690bde20ac55d43a393b200c627880310d161a041d18a9712e222843408dad017e1b4434f8ae10bce137c2b18a8c874714b434287b70c960fa433485ef1056136c1d18a8e8f6f0fa433485ef10561d8626d89668d0b14b4423868511251d5e174832b15451a2e018868b12a6299c3a3c5e514f51a2e018868b0a5a192c1f489530746136c33485ef1056298a372c6690bde20aa35cc77113411a2e422887b0d161794442468b8a5a2114342c64b0745174e2c886630e5a061420880bb0bd21c0c30b864307321e0c78485d30ec1151e174832b12e90e6e0dd8a9682bf0cbc6d3815f0f9d0e661cd83990a8d13c627886850a361ae429b87531b62219434589cc8d731a1440684f08d0b00c449884f10062211c1ba875d0d4608ea31ec187124513c601884f110b624a428d85370ea636c470d89c48b8b386c51b40958d560252278c0310a2e14dc3a98db109e2171470d89528b8b36b44a144f1908a0f961aa8828836f13c41b74031806206dc34083e5005e27ea1f2c031036e1a041a4802f152e22841f289bf04fe171448984df09b62a340438a9e8b8b171438b43e58d02228429784df09b62a341f28a9e854f0a041b54267844609fc5978266836f06dc01789eb0a2e14dc3a9879115dd06de01882a70d0a00bc0db88650a2e110c3ae86a30d7106de0db8349021a18f20dbc349036d1ae64bd89cd065a2e02342c031054e3bcc086802f1f661a1443286b90e1e1cdc29b85191eed1ae625289c28d0b04340db863d8a2e161c221875d0d46129451742a7805e0a9c43288d10a2e110c3ae86a313f6020c17189cc854f0a9c1a485170b0e110c3ae86a312260cbc1b785c585c6295a153c587114108ee14087d2830f0d2413f8be4823f0cbc653403194ce00bc153823b0a5e06344ec8a7b0bd600c4239850f030e047c68c8b831e7100c60188a7a854f08ec4ec85c5054e299a31ac3570e8d0a9e28b852f005e1f8c239841111ea29ec4cf87710d7e1e4439882a68b8b08ec29784df09b629bc52f83e588d216f41f242a786ae17ac33a844d0c6e3c4a11dc85b005e22141ab85eb156a1e1a0f5c469054d06de297810d036d041608281b4836f21d443688a105b60cac1438685061e02e43cb879d03661bd4351812f1db638ba0c4c32d0ead061e297847302421edc06280d30c010486287852f0d72028c31a411f9c76047c0db4031946e0434507828705be27642f587f30a3214bc53780ff0062028c04c80a9020a267c0d980b9024100c60868a0f14de03fc51b828705be27642f584110fe6146433181b701722b8409087330e721a7c4cf86e50f3219d431e863900620bf40f3826880631cb437582870532072c2b2824b0442174434882690b8a108c0c3818903d600c20dbc52f036e06cc3e08309020a066c01a80d882430cc4111841104ce2b8439986eb0e5a0a6411c823b084d047e090810f0c390436297810d023e028c04c861d020a06ca08fc52f021a047c30d81050c3a1f0208fc33f023e066a3e0c1b7062a1f0431a4af18c4218bc0124aef861e2a5a576c6cb1382347a571c49b0a86115431b856c8407345c675820319f116de1e085b70c9a16b236bcdff0dae092210dc21b0402359a570c5171dd12b7e5d08dd908192b6e18d80f30b5d2b6601c803509392b5602b805b1de10f96239860d15a6168c1f2403d807a0932569c60f159f171c566c1671597072432c41fd9ab236140fe8d3c8c3f13ac27483e48bff197c30f866089ff089c19c8ef51bad13f627f84fc88170d6c113833903e615040038bb10786103420585fe958716f420683c115712aee26d89f0957318342e385fa956f2acc2074a0390c2136442e461f8b0a191a123c24d0b02091a27ec4fd0c3e0c9a04fc01f013e02324e3c7671961270619988f4929b10443a48dd1084520d614380fb1c4120c654684df114120be26d8a9e9057072440e43a3882202fc1d14829817e105a412c60d0c1616cc09448238c5e16e433047c7845611f21d8c3b10b061f1a3f6c6330fd9019623984c100ca393a40ec64b0cb216f41634817869a0d1c4a648158176040421548138a2e104422c844e902332c4360870b1011203605f8f04901732c4537480985ce1f3a3eec083127e0b6c4a542c788e6) (ReplayFast.packedGroup 6 0xea419181f2851f18c42de8658848f00c479b8015044a0f6c00a840b0f82091c147440b802a089453343db92ca29a435c8906851f22bc2ce88e4848f1ae44b14225802a224c018835b002a089438c8f370302288448382470ace2592123c7010d7e36c428d8e1b1491089601885670062011c0188181002a24144b185c9143e1aa462040e9848e26fa015c5170c6a110a00ac0150a5e064401840238b56110a00ac015108e00c479b801500562282000c2f106720d6c01180031bae13fc1ed8001001618a4147402b80560054018822501d22ad21ccca7d03d503a622c851b00620d6c42a87190cc6061425387a9107e024c3b884110f4a1afc362873d0ba236c4398872f03d631043d387491116012407480b9017612041e98397089a1a642f384710c0e09dc30885b30b720c8a127c8550ee220fa112cab5044e146c1ad87190cfa0ce441f818108b221b427e82250d7e1cac65887bb1dee253444c808f01ea0e4c1ed84ff093a194c35b87fc844b0d646d8879118821e9c09780b90a8208f42f38ddd049e19d2015c225002a228400a84590062146c29b802b1106215443a832d0d4d00ae28d853706b2105c3a98db1188201241cc81930eaa1cb4119815d0ba21ea443a813b00550e664418875107e0cbc3534225802a2284018835b0e32146c112885508b214dc3aa8f5f107d08961ad851b044e0892123c681133d031e3c88db1188229cc0978b4c802b00c479b80c7002a102c01883990d02137c26d8a8d153e143c12343998062137c26d8a6f0a1e297c123c47308d216f42b182470bea2b4a123c4690b7a07ac2e38f6083db11a42fa85b4818f031c3f9413383da09d2098c341044e02a412340c7818e04c400a803108b23cdc3ae86a30d661294099894b05c63dec65341339e6e145c3aa872d0ea61e441a08971127e19cc091894d0bce259c1ca856312b9031e098840b12a5025606180c7003d00ae05d84271e1200ac34380948263005420580310e46146c2218f370a361d4c6d88e1b14ae1d4c6d88da5026204cc1a5875d0d46129428d81ad1c361d543968791030a129c3318ebf0a7216442088459017617a439e86170c861e0c33287f5140a174c1cc833f129a2652391c51b0e46110a0afc12902b90056018815f1e6e102c00a85c592a61a044b8401580623cdc4af85c50d02244c79b834b002a26fa2e2c8f512be146c4cf85c50ee1257e28d80311e6e257c340891315f21a0479b8701176a3e146d38a2f153e023c07a86210f960cf431880030942046c2b18dfe92bf00c447a895f141e146c38085c58b8a1afa4afc6210f96046c2b187ff89be297a391c51b0ea617166d885c48d730cbc35c87ff0f9e1afc0b2872282bf00c42058f3702be1fcc3ae89530d461acc4af836f065e22ca4afc2e31295057e28d84430a361d4c3aa875d1b621b043518e1b146e36940af88ea8d73369c19787ff02d21f3a25bc6b911ed102e018835b0e32102c459840b00620d6c06887b112e224fc4a5835309be12dc4af895c881700c43d88afb0062102c28d835b01a2238447585a109be18dc47f84690b7a158c2e386590bea072426d890a8817146c018835b01a2102c57f86bf1b62386c4ca87a50ba2137c0f58abc881700c41ad80d10a360ce422c84df09b6102c36686c10e5a1c044a68a17072611a42de8f3f15a62892205ce1b0f4e28fc05c85bd08152bfe380877113112b863608ae095f7244c0c0851b0f6228bc3808af98d7e36c470d8a5693bf1d547af89de95df146c1ad822495c31c043b88916844b2d0411249df8ea61d546d886c11c361c044be403381be038401980b689370d3c0f38ed086fb02e43de403180621ec41be89fb00620df4432849b11a21c6418a8ec9085a154c499c4df13c5126e018837d10ca126c2a98f06893735f449889cd171a1b3426f86c113c61c0423489c305e2126a1bec93306fa277c0184ac38e320c54764842c926700c43d8837d114224cc01887b106fa2b0c2a987b109be2a32563c27d1cbd2b0e3d88d7d12e124ce01887b106fa22843d884df151a16962b183f98bce0f9628d83f886fb0f941be8893006214d42d2882189b62a3a2e4c135148d169633685a50aa6137c53f45a589be29fc23485bd03d6158c24d8ad302ce169456182f10cb23a5456845c18d7e32c20e8c1d10c1d0df61be80311d921c6418a842d06ba146433685c90aa6116426f85c112b910b619d80a90aca3b4c216455388d224ca1bec553006214bc1ae866d0cc635f406881b5047e0df40a583290c3a2b0c563883f10ea215443681830bd6088c4104ac388d201dc5614ac789be23fc4d38a3f07f6285a2a9c55300612af647f89a7189628fa2a9c5530b9314642e488468aa70d5c2f288b3129617ac25b8ec9127d12de28c87010d7e1b0c26f87910dda257433a85530b7a12da16ac2e505a92ae61ab86631d8929f62e887a493833aec71443e587ca27ac4e08a0384fa33fa4e0c3e513d600c41f289c113bf1ec454b49c1938235f44d749c18376258a4afc5e70ac5250e2f5845b0f0d0f9622c83e4926716f40f581d183a22ae2095c12b033524a628b84b890b7136c4b446358ea61cc43f843038e6236c40c28411089a0eec26084c708da04bc39e830303550f961f284691a350f9678380310f620f9431a8849047e346c06a8f2b158d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c1ad43bd877a35aa39ac359027a18fc71f8e6c846f08dc37d40f980f6118406d400581f20012395ce6d0e6a112a15fc2bf1e891c8e69d86551be22eb238ec5eb17fd1c6e2f587c88e2b039c0bb470d850217a230dc22702a10676113870c813f02a430e861b028a027a089c11303391c46331846f0e7639b22ebc34d0e21031e2eb80c68bd30cbc2f4470d86c2091a378c06f003d1b6e3b582f300f61d7a0e0c1090232007a0dfc1bf03821bea2c1ce2f0e121b7437885828d6f0c343b146ad8822115c3d946a98b6604a401e42738bee09cc1ee451d8f4611c2225c51d0822115c22546a1817e06ba082c52f02091a1e2f5828717fd07560ea881a8ce7371c44c46658fa21c24321464d8b72177c307464386920a045af43c785c221d21e2c3c70789019e0338cb08c6b0a1c175461185c21c5a2f4ccb105ce39d22cdc34905b60a1c2cd835a8bcb09fc16d828705d900e66d682db0071174e3b387708b9309fc282452185b614822dac3bb08990f1e1e385908b4320ec43e810310d116462d18deb04e9162614083708a83226c27fc8a1174e21d2249c5b90049118e4f5835b135d0b5617182810e1a0b52213cee109350fe633383650a620b947298b851c4a2ac455f87150112387a0b2c4d502c9099e116801e82cb00540158a9080630ba4195836a805b09fc231402b805a00540b2802b0062116470f85e70c820b9426a8266871b0b8c1ad4267937227d43c785170822099a018c02b005a005401840399b660d6a018c03109aa00e21adc32d06922a8a01cc9b9007217dc2b18296807325ac4fa827f065a0d2c6d68db10e121eb2018c4d512d600e414b402b805600b400a803082cb00ac01680150062059426a8641121e27d41a48a5105c60d6c44089b886b705842ef81eb052f137c5434165806213544b5890f0696137c543803913721dc435f8db11b4a05947b8403988d207d44fa83f9159100c63408038805b00c41ad8015071a1e1400a855b1c3e17bc29883650cce14cc7128e5306fe1d6c0458abf005a1f543298513029e195425083a9052e15ea1adc01500620d6c200842686b70054018835b066e109e0a984d512a228d409a84df14ba11a422c8cc686b70054018838d002a135428b835b0bee0f742b1863709be28f450a85a112b50d6e22c84110a2e137c1ad842713e90d6e1ad895b0d8a11a42de856303d61cbc2f985d11d6a2ab2213cdad07ca1b342f386c10a7a158c35086370b422852095c4cd14dd00c601884270f0a04aa213c015084e00c41c68015005613540a98ec9008e3e9c249896d14a627dc4dd813504fa3312249c66312d627d44dc8a2914a2061411183310b4209f433786da8063109c00a8031071a005415684d51372243c52883fb1451109e00a84271afa0e32213c015006213545618a748063005426a803083ab1b4c3cd8e6c80633e9c53a890f154a25ac5288e1b0d9a1b043808a29030217944fa402b802a00ac01881d509aa26e41968b8114a108ee4dc818713e900c60158031002a07540fa823b068313544fa42e5868202a417241d58a2e2002021c1610c5e177c2dc8589008607540078ecc87b724a43b8438f90362632015c02b025700541c6402b89fe0054015838d080200c2015c01502560e340188e25017214c434e85e7005504ae095801509aa145c3f9875307b636c44588aaf11d10b967298e25157e00b40cd4245869e0b92095c12b09fe00c41228531031a199c0b08e1f0b7218bc2ef81d5106a16240f5860f1d9a0e3c24983b0848b005421340cd8cce0d8c0668227067a0e8477f80c3048a013c243871a884f135421344ff866e00c2095c031002a150426a84ff084e02a41a08e531de62afc095442788b2109a2a7c5f70ad113fe26a84fe8a83086401844ff925213fa0e3c51b038e110a27fc8f30e02283227ec997030e273a216c32d0656262a018c031002a00e2018c4d5085a00c400a8519100226e4196871d0ba910b62168031002a135428c880109fa02a44d88f7289fb1c74041890e885b00c400a84d508b2146429b875d0d461d3451442e585ca1f62213c9510a9e28d21adc8b10e0224f219dc1b304f60362123c0c902c72fcc3b24031802a00c40b184d5008e29d20b1c031002a0e3400a878502a633247648719062a10b419d878509be058c6dd8c830b7a2aac4e04031802a00c41ad8015048d0d6e1ad838d89aa29d21adc35b071a102e06487651d8e0c345f9438d871a3e9c0c087f307b71d544ef8ae0871b089c26a8aa515de25aa178cac5023508f63b280c906c208f46f380630bea1252018c0150062091e26a890e8063005401c84d50a3200540188a751afa110c3a987550f221b043b8838c80633e9c018803989aa2a92018c4d514ea137c4b5835900721b040188771137100e63ca86cd1d7e386c2f38563147900c6360870114522a1c1788ae2802b005444980150062091c01885671e6e00e4205801507b60cac50f812310410f6e52389630b3a2a5a147c34b0e8900e600a80310072091e79b840b044b1a0454b403980623cdc00a8225048e2a5c53387c1120a0d3428c836101921f7c1ed853709b6137c22a8a1f051e0b8c4ba8bb90bce023c7a380dd0ca200e403b8f4d0d590a3e310836101922f5c0a68a43147616f414743db8eba1a8c3e98082851f0a3c32684bf080a) (q (ReplayFast.packedGroup 6 0x17744ec40fd93b224c44e68165155e1b3436081bd11a20cbc0cb80f501fa18c441087db131906f63a581bc821f043c43241bd90c220a4325866907d216f42f78af10cb1043e007810f1262276435c88d0821f1d2c55d40eb827a06f2050cee513b1003e00780a1055a270a050c00f01422762021ce53028214c41b28b851c4a199c0c687851c2a0bd434e81ff0116144c1c8400f8086043c075800f10720a9e298855b06fe119434e85f31c2a195430c40eb8142003c15380eb021d0a9e434802b141106c6232844a821f043c021cee500850046008800700de031405b412b86fa3d12087c00f0086043c6be898904fa04ac2328838825714d467c410f808635f4007810f1406262a087c30f0bd61e64370898909362812078c561021e06c45cf80da8087003c0508a0e801f04ac458812b0142010c19b8e531c4a02e41b28531170a0a9c428802f02c2387c43f862f10de2afc0aa85e7001e03c424d86e30e0e13343f8887d10f614341d684a2854f03ac0b2412b81420a9c5e7812a909b116c476412b81e62134330812a909b03cc53a4739899a134c52d47178c6210841d285a70cb112a62088f4909521132153c0a1054e0594156866589b6135426f8a6f14be108453a45978a1221ba153c2ad1105028615380a11385112e0558381001e0d9e01a80e2854f028438b844b1c4a02e41a48367054e199470f85e7143e238404f89890a2e116420885968ccb0dcc40742a79ca6389406081c500ea02e41a4836703260cbc70f855b0bce18dc40786650fe21ccc39c86c10d46369c07a817f05b20a9a332c66513fd203e3ec869586860222276ce531c4a03040e2807502820d942988b850422203a225c0a1129a213438b80a112fa13b45178517061e17ac3cc869f0d2a027c46d88df08b21044225844d11b20eec23489968d2b0d9c68f8a2912a22812276c01b1e8a238c1be88da813f1ad43b68695020e13b404f497d814221341408517065e0d241b88f8f0e1211643c8830f14412136050894d01421f6442645f9818a03042fc80e7070e1872426ca2f0b1a262238bc0a10e2e20e22cbc27f0b2d1c5e07580a10e2e20e60b2886c8e2f02844a68717014228bc2c6830f0f3a1a8c41c836711c21b1c68f8b8112f920e641c86c710991c5e050894d014228bc19783490bd605a44364341815a17847c08126814302841a08717135a1b6c7d049ad82ca219238bc0f300290d0605087170681265e03d8b628e2f03cc38b466184e20cf43304717836609c47d0434181420d0438f88d08683028438b8340931b135426f89e081fb27c407e886490c3218426a896d89b627ba1a0c34110c9044667d811101e239ba430c861099a218a38bc02f0142177405087168f1f10fc41347178e2e03d443284db104227c238bcfb3065e369c360870b06de273417188648bbb1a044fd43f984fe390a0ecc58d1185070622d8a8881430284021853106ca0704075801506920fe40b28855107e0a041e38717112507067128e53170a03040e081c502c20bcc0ec40eb88ca05842dc85dd0c1d028605080eb0d021a2444082f314ae0a045744689867a17842328edf076e183c11585b30bf503ae05080eb0d1200ec489832f06920a044b64689836600ec344858712091a2619783490d120c3a0d9c0ad067a17840d940eb81d61e3c440c16511411e3e075878e8fd711ec30e478f8f1e2282075c0a101d605942c3889281d70cf405685e108ca3b7c4408b3d0ebe037c07183150fd603140da80eb01e201f46088f7291030cf42f08edf0ebe0c54114810481430284340880101e62a94138888090031a0445081650f1f137c26a84db151a200455240a181421e3c01dcdc108a2028c04c803a92bf1fcc483478f931a26fc050898d0f1e230a079c0f30232257a3c7c34905e60c3c2f587950f0e1b0422d8da70f1e269a4c6c0a10d960d2413f858d122625b62a880f505e6145c709845b064a2a324afc0f3028e01d40bb40a181420cfc204816512be05942c688a0814302844adc8c30b1a244a050c6cb014205944ad895f90a6161c42b495b8ed2163444a40a18142215405089bf069217ac0b440a1830e02842b588a0814316340c384d5069209fc2a880fd0e121e4407a80a110422a7a050c0a10c621f6c26f8a8882d314644ba882702d23eba4a8c28105c2175a4a6c681145d1a263ce86a30b11198617986310d12196c330828b192123962668a2491630bcc41181609103133454f48218c622fb2400c421153d1fd62b581888fb3119405685e1135a049a264c34b099102260c6866706ca387c2ad8e250112394a05bc0e101b2119405b47d388ca02ac06f457d80da15f23e8c3551db91f262fb860c8f8311a420747b388d21032136c287069e09b22abc50d0aad102e1ae840a8f5b0d2c2f447ab88ca39aa3d4c07502e61eaa3d1cf271d5e181a3c7c0f506491e0e09e8c01035d04862b081208afb10dc70283ad0af90c9e005800702b108c61188343064d02260448eb280e301dc038801e8ec701c4067475f814a2a12356cabf1c8909363568ebd1f09074e0378469080d06ce125824d03a60c5411481c5036a06c427980c503822b6a079cf45193e187201dc1c509d613a40da81b30626031430e803b01e51cae2f5872a8e370cc4111871a87b30b9c1ec475b9c9a02dc0738b4e8e77) (ReplayFast.packedGroup 6 0xd840108b9b097d008638f84650ace09ac3208765157e388c0108f5884d718bc315811b04d107ce489868111e906e61488181073504ce3408a9e824b2ad4450404582ca2ad432088808043351c0ef844b0cb1004e148839b05e2004c010829107360604320836101921d2c1be851503e6165c22a822d0e960324019402789a6221a010c2910736004c286863106c2063401380c908a21194092802102d233ec0dc826709e613dc099849f008a1fb415082a9064634a432a837b0c1a10c413580dd0ade07063f381fc82d306341b0863101921144092846500421d2c5f98ab11eb209ec05b40458a1a311c7df829f0865009e148839b002614340c086410c620d840c680c90e96114423282ab037213cc3f68c471ec60e9457a82771736179c08d828b1a522b1419480270a2e011422d85b710f225d4446404589aa137c0e08a5d11fa0d340b44027804e164c02287ef0b6d0aae148839b00260d8431880c9057211445f9830d0aee373c1338b9f00c62e8214fc47500d901461d2846108090086286829f0556008439280510945049628683af024a2afc61484a2857314341d781250c660ae421d84a308ea19e2228c451029910ee1d7812517d210ea2d7c459112907ce0f98b9b0b2e3934444459782ca14dc3a987910b2e16ba1bec01506f9165e28a85370eba1a8c3a987910b2e0a0c2df82af10ed004e00982bd802a3dca053cdf31ce101f624b8ba080271c7c23282910736032405983610bb617ec00985f517360c6c18682bd1bc21d92009c0a700fa004c7b28bb0814f119405380de8bf70a441cd85db00ee05347b945f58c5e18ac32b811b0c19176e148839b097f032423280e082c70d840b142bd806e0af210dcba9043639dc6c2414d81920d845eb814d0296194410884be8aef0c6c186857685730c6c18682b88aef15dc57545b790e20b8443c45af909e142442b45978b2e2212178c361031a089c3e5833d05e215a2133c26703e504ce2fa81328b3333e42b0c20f1a2d121e113833d090d12fe116878a88a311cc61d444b8a9a152432743cd953e2e9c526439b9d9202d40ff800f07360f344238875103636c438483f50e9620fc197864287eb129c7b943d1801e211a1e6c8830737135405a438d815a1e7a1bec16511350c1e6d887d085932e746ac4175993e0454228809901460904057806f02e90a5e03a86f0816b3b2405a42698c1618342d9806c844b01b46d140b583fe003c05a822514ea09a44b5829705e60a0452880bf05c22c4a159c64314a10a8e2bc82171f550a5e015889a84d302d41128a90847705944484225816a07fc007801505e60acc11d82250d02295c5c4866a844b08ec112837d002a0acc1888349077e09a4197858884d3161c45a423b844a0acc11d87470b8908ee11281c712a508961598a67044a258c159839a837b06ec483411185e618c43b5811d0b7a01ec2348369166e12fc20640b583fe044405a846514ea08ec3408aa51b5a1b346d886c10e1209a44878da701ea06f431887590fb60a5c44d41bd9b4e03d454c8bb511360bcc0de8faa84d33374363889b13720e34528423b94ea11940dd8dad154a36c4384823b0bc202b415188350f8e2cf43bf41bd8b7a01ec206865f079a05ea05ac11103fe06f405a82b30d120f443eb8800816b02d4159868911ea03a459282231b5a1b4437086d3017e0d540c28a7b0cc60fd42f58a37060e0b241344123844609f479040b5824602d422583d18d0218841aa82b301d22a7c111827f017e36b41e886d10bce1b8413181e509b22a342de845f0b6e01b4302444b824629bc26d84d91106297c17981c2872309f41e841bd8896188408881ff0722327c3eb81bd056606ec2a289be87230acc2cc844b03fe0444007839112b61ae42b04599824604440ff82b30622150c26d85618376228205ac1230169150e0dd8a9e889707fc08882b3089506f619e85e11dbe02b43af88350b5e119411581490682191c0de444b837629ea088c00f022225ac15985c48873126c3e6835a85470c541848ede8223003c088896a84531194056810f0681044600781ff045218c439f8111054618c440e84210fae254c31e856b10910a8e19e85e11dbe02b42d78465167a2b540714229801e07fc4a98465056608a464f82f3077e0a8c31e43bf8e121e44422422988ca003c11481ff001e0efc0c387091b621e44187843885470cf42f08edf015a20d41a082a30b5e08ac3238b4a84530cf476f80ad068208a4071876301bd10e642d8816877f210c26d892085671884325866907d217bc57880250b72196205ac0ab067e10f423285e11dbe20d41a0824b045602d42de82b30c8e19721c8c33d1dbe02b42328390875b17ec2cc860e872308a406f8ee301c50df605f87fa83ff03f44e1400580920012087c07b0f8903f607e8ee5021d06f679e87fd098e10e41e085da821f03f417981bd13b207fc08785dc83ff03f4007893103fe27ec34d88d1066f0cbc19b41ff81fa0bcc087c759021d06f607e827101fa0bcc4ec81bd03fd0bd62de87b283ff003c0ff893113b21b2c46882f513f60cde1a5851b139a1a9c29b80910e120b8471642f581fa0bcc08741ff81fa0c447d041bd8bba043e4f884d91f42278c32585428123146c1df4005866a3ec404881970052001207ec9c31d92003c087886501fa))) (q (q (ReplayFast.packedGroup 6 0x764772800f19621b0438586bf0f220ccc15e817d13b2267c1588a7a82fb3d0c1a281471e8a003c2cf836f09fa0b6428c8f190c6e1d440be832180ea187215ec00f19621b04266870b066629d43c08802842f167c4e5818713250766772812b11ea244c0ec88d0825701e40648517057a04ac266832701c232c422a8f4082570af43b28141028a087428b80c900f200dc10b812b064213341e384b919610f1e01b8501130d0c862668a93143a29140818832857b0c843b28141028a087428b80c900f200dc10b82bd099a23cc474802312050ebe299804314dd0e3e0218a6486f709fc19fc2db0bad0c9e01b874f14510c8e22c8a96857700dc517412b899a0c8c3318519067e00dc193818305760dec4ce812b12e50dee3fb851903063b0435f86c90f2219c441386370a32198c347855508da392a15dca3113320aec4e9433f806e0c9c0c1821d14ca26740498ec108221afc362873d0e5e12043a44327801e08745064323899a00dc5348a77134228447a28f43043a3b0451c80b9068a276c35f86dd02450c8626682ff8e9e243a177c8bd0256230215ec00f043a133446f42bb95722062151c2a310310ac60c182b1001d0ae6535871b14650ac61878795054b2ae451b42a393362ae4519428985fe23ca138c0790eca03240a28141042f0844357417b8ea61e44284887482330bcc10b41098eaa1d7436086a3030e3da201bc291006e003c0848013016a1334138896682130a440098109006e0bcc05a84a7054504261488037002602d40848119051213340bd8759121505ee1488037016a03f400982f30a2a129c3ac83551f3e3eac13f81870aa201ec38480f51b622dc40bd42898522004c1778119852200dc05a801304e20a92084c291006e004c05a81190eb2042208cc291006e02d40098271023105a61448a328233129c0b440638eba1a8c22240378522004c13880370522004c08c833f022a0bcc188806302f10aae4a589710a1225aa152c4cd07990a265d384cd14e105a64ca8ba702d109ee063875282d326dc26689ba8123146c35385370696024208cc03702d204644914159871e267208cc51b02d20a4400988c3136a3ca44cf8b25023226fc26684d91372269c64f807b0b7a11a44ca8b630d4e0f0c29b815908b226ba0c0c5f70c1505a601b8169116605a401b82910026259c79484cd09b2254c4b5895d193e3cdc03d85bd08d21acc5b1840f078605644b18ea11dae11647bf87a482d30a44009851b04f605a40c08913121623d426684d9065a243c47f8c9f00f616f423488eb081a1a9c1e1853702b21164482416984f6146c148801306c60bcc79b83dd10462b9c324814f064611f448084430ea636c40b4427b8a360cd408c818104f629bc54f828915060aa45264289830229bc1e682a484f7046419a851b099a1364144834b054a2a3413d8a3e854b0d2c1488013066a01ec53687b900f616f43d987c105e6327c1e181591d423774277428983020a440098a7514be327c2de807b0f660f0c0ac850114cd09ee35382518a6e02440efc709088905b66f5825082b302341d3801e82330a44009866706c617dc1798f3715ce0f7441184f91f5619241918bd503be0c92084c4cd1369032e09e868481673774059849480c70c9c5f0831305120c9c0ac8be11e36018c73140798eca05140a080c906c201d413340378c820a4400980cb02120d847a182f300f200da084c109023205b203cc29100260d847a18271019601e413d810902db05b4309427b8522004c1b08f4305e6032c138862f1d5601e4315811b02f216540a0867680f301e47d541df85620a92065c29100260d84179817f02fa042408c81450196099a01bc2bb006e077c6a3844b0cb9093e5268509153d011625b8a6880270e6c02281fd00260604066812480270114148839b019a004c113833d1dbe005415581fd82ca011419e82910736089c76f404580260a441cd81fd002a05940228f3109e6211c44d82b910ea206c36686c10d4a093a022c27b03fa05941488045073509ee0fe8165002a004c148839b04f617dc14584d302a6211c664813d0ac621c2127c24f11250ae60fe82bc8517005444d427b83fa00540098165055507f6148839b03fa060413d812506c63cdc5738f3107ba13cc324806d0642053c3f68f7284f70a441cd827b05150aae2a0884685531a9c180428b83fa0a441cd81810026211c42a888311420cb41a5851b10ea1a9c29b80910e120f1c3e741fd85220e6c0fe84d509b6137c0c0828b04f60a842de845f0e2d0a2e0c081330cda17dc1f4828a826704cc537428b954a09ee1b185f707ba2b9c324806d06421ebc09f41fd89b607f4145874b04f6146c1a589b5065a1d14526428b83fa137c26d84d504f61ae448588ff0842243a13dc4df09b61354009896712ba10844b541fd8372199204eca571e6e2942046c22d0186105404e808c8383118470e4169921e206c47540b38b52131a010c1fd038212ea009c2910736004c01081810c8202cc135402180260084148839b0c820604092816504f605a43b2427b80260084148839b0c820604092816508a211940648361051609ec134428b8c6215341458aeb061a2e6c24584df0543297c3408a8c84f718c45b4865a808b0604092402180260a441cd818100420112135c16502490086148839b0192) (ReplayFast.packedGroup 6 0x85c15188b7117a0cac3f982d18eba1a8c40441d983b21fca065c2db01950a8e2a282d1062e0b4415188d10a360d2c0d682d1042e076429b832712be1fcc79b8900864f1e4461242c3830e07fa10bc8c3042e0b4428d853705860a8c1a5851b1b621e440d683271b5a2332193c46508b6111c47d8ebf15ba2432161c2d105860c5e6d882a285870b441a5851b006e36940d68dad025e085c29b84cd09b2111c151834b030a1e4475f82c311a6233c46486670c9614b403d85bd058a09e432c8f3d0ffa0c5c24842c3865a0a0c48983a10bee23ac1108bf51d85085e0ec82d080c70d2c03140f9801203e416082bd042e0b0c19387f3123d0c9e16183270fe62582193ccb1099a1b0419f870b0fe6061c4964217857a002410b892112c225a41a68214842f0af40048327124503e62328009040a085c45982c3068a248428b853708b6256456e892f030e1c2c247808f01f10d1665884cd0d821c2c2cf833f0c7a249a19fcf310a5a25aa10bc2050656119400482c112e2085c4908283069a141c1b8845b0e162564360832980f608261f18fb0840b002401b893b122e229c26684d9065a24f449b807b0b7a0b140f18283040a250479b8b89041108161028506857b002415e432799621b0438582f8863f0bfc4cd8cb112fd0bfe3b88f8b14c6040c50442ef806e2622168c03711c10b0e3aa81d90d8215ca160c00911650af601b893e857312c47d842af9b5a07fa151c70905f10a4e6d887910b1d099e3608cb112cd095e45d84650f563eb20c4c4b11f0904b617c82e71eda175449240ed825a063c0764145850e0b6c6af40e7822e143c724849d0c5a3e5a021c3310cc60d3415782930ba9008e14182ae801300247298e250182071403a8023014217c401b853301ce010c34a40e789da0022050cf45018a03040738147073a0af2004c009132a062400480a1028a3b9451b4145828a16344e640a194ae00260c480a104ae002416882670a320ae416d83271371099e01185f11182159c17782c08013062405082570a320ae41a980230012060c161826705fe2ae43ca86710c6e326c15142ff93ea1d3c4ec42c383060d4c28c82db064e17945dc86e70106023c4f48537019201e444440098142008c2f882c30312028412b85190572008c16d80090fea0b062f888d08573008c2f88037001e159c46f83c71439095e4df82570046028415c8037058206241a382db0dce2a5a160c00f0ace28aa050c189004617c405082c10a121e543cc869f05fe230c4d785eb08b20c1628a84a885ff0b0428487950cc6008c2f880a104a6003c143834f0662389c1bd81831dca23d2160c9bf004602840c482b91dca29ec3b48a96857317c448940a18572099c16085090f3a1a8c2cf80a0858306240118009001d0ae64fd826783120516011800986c206443b280c9022601e427984e9028a050406c875b0012099a138c07b091506261b980230312003c1608ee508ca0bfc1388a7b14ea0ae451b42719f6609c4552890f14a226e40c185e485ff3d0c7a283130bf109c617f82710b1a265217fc913137e295c0c1827f05b62ee42cd855109a6023c79280f51a0d0b464dc874f133d0b0e17f88f48573267c15c88f485830624007837313f627344688ee513b20b6c193827113e90af623982be8573060c38d42b186560cfa0c4c1910eca023427981450282155a011c2c10046062415e82b113e226d4198878505710b0615e803714490ae64da8a6f0572293215ec02303120e7c158800f0f0a13344fa83650a622e1472981411c4a18741c4832914ea29444dc82b985b609fc2c142b18c8206260c482b11dca29ba158c1890046006c26682a39dca29d212bcee514f506260118113001e0dcc00d832b1f66062415189b712ee26cc4d58991061e18fc3de828705b60cfc3cb825705a10a8e00d8a990226003c1518a4d04fe0cac19f8a9e85470cac4f989c905060cfa0c4c0230036062426689b88313008c089800f003613341518a5105b606242b58aa48547044c00d89f4822706443b280c909d213d40a2814104820b0c089801e849f190400742378b3e23aa10bc10305ce0c7a102c34d0a32198c19781830aa20dc424287090e7a1e443c74083869a198c19781830ea61d543ae87910d821a8c102819901062f94160823683b31d74095c6a305f1008e09581d9073e2a6410b81d9025638940608e53038a01d41cf802309da0eba011ce53025e389405c8641001e13b41278515054626ac01189908547061c3b48709060a290a127c97713920ac44f34217921607660958e250182394c0e280750c82003c1cf853303b232c4360870b0eaa133410b84ed0fe60e3a0ecc12b073e05f6266890e825704ac0be81d91dca060c007824f057229c415189d48573003c15c832705b60af2193cf430626051c7a2831f01ea3cb419081768573060c4f989b7149e09fc5b9859a849f003c0c1824f14e2275415c899a849f060c1278a9b149626cc2f289ee849f093c13882bd932216344e442718a1236a42cf424f93e626dc0c387090f22093a0ecc12b02fa233448688bf0b1a3b94478417d825600dc10e80790eca032428b812f02fa09c40ec80e101b2115404785370e821eea158c34705b61b9a0ecca01144e288c50d83530c7e11642b6417d91ba24344738909050e0b746af412b8256)) (q (ReplayFast.packedGroup 6 0x248c00480370f5624fc07cc1cd19c900763c586f101b500160028009003a04b407c829f02d20aec09fc363008b17dc1ee813f0c9208bc56b40058012007409680f9053e05a423f85170306001405c815b006e011433183590f4e1dcc20b86cd1b621b4c36a86e50d821d4c3cd83cf05463afc77b843f01ee139c25586170dfe1d0c271416981f2007428b812d006e0c7c360875509e214da07cc0f9003a05a415c8109000a007407c8169017229ec1ac8265082d05a607c801d0a2e04b400280b9006e0814507816914dd081600e812d000a02e4102810914f5081601b87a70d9a1b044058a0e81f3007407c416999621afc4ec8db1163104b647a801d82d20014096801c830311644c1412d8a3602e41a581ad1b621c24716812d05ce0bba096c34b065e146c05c81ad1b621c241418370803b05a400e8009025a0604163891e83bf167c4a54181801204b417c870b0d821dc44b1412d806e06043a0812c803b05a40ef801d0012248a00ec01d001208dc28b827112ba08143878737060108de133870b040b167c0c38926803b07fc13f8349065e002401b85171c26116c102801d126d077e0b48109001200dc28b8237122e077c385870f0d821cdc6d38f85196214dc07a808f1242116c346891c83bf00244928037122e0cbc0ef4237857a002417c870b0d823e140478da701ea119401b82670f26078c14181cd1a7905a60b48005058202e428d834b035a36c43a98709006e1fcc45e82f911b505a600280b90582146c1a581ad1b621c240b48109046e00dc16188b682d3146c05c834b035a36c4384803702d222dc462832b03bf0b9c2ea41698a360d2c0d68db103bd042623285f707ba191413440638d7e1b041498fa28087060c29b87550eba1b043518da700863e12002c10900c600140b482bb94ce071c4ec40058212018c0028169057309c40b6c9d904a2297a0b4c16d02d200120b6c2b900c605b402282bb001225544cf82ff0a6e1d54360877114cd0bfe22a82930dca1afc1944045808a24a453442bb80c623d215cc16d0012018c455829f92360f6c4a7425786ae250a0b6c063000a05b44cf84650012255412b826584e2116c52f42578a6e1d5436082b882db00dc03188d7000a09c44268256821303e4031c16d00c60424132829f038e0f6c4bd429f93d60a7c1288dad13461b3403d84690d820f8c7c2429f8a8a27aa132c10900c605b414f88bd0a8a232a084c06302da002415d8109001200dc1328769122e0b1e3f9875d0d46167c48c426587b62452084c00902da018c496891f0212002448f892d030e1c2436e822304fe0e8c28b853704ca079c4a342bb914622bc45281090fe50a7e0e388d0842f36b42c789ec837b27740dd8a80831306f44654063800a018c0b4c3a1045e04fe2fb8f3109e613a409f85b91ea6181a031c42f00c504b63f9893880c705b40b48189042e018c4d787f3065e00243ae86a30259018e28d850114fe146c0318300842f00dc4c4851b006e140450f418982da05a401b8aed042e23fa0b4c009006e05a449f89230a2e062422d895c831314dc3aa875d0d460622104c45b12ad06263608f851b4e060c3b8804312c9060648b8771127105a60048517006e05a4453416d800a00dc0b68aed030209c40c48209053e146c01b82c705760bfc2a289a50a42263a17fc3d51a4e1a1215dc4d304a227d214fc1ff006e15144c4420991fe0b1c2698251119d06261388009058e2574269896a830311940c0816d800a05b40c4820904e20a7c0dd8336853f27ec1288545135108260c4816d122606ec468401d88ca002403d83a5059a3be42a880f5003a0a7c6084189801205b41048517000a06241978183010e09c44b882bb08b624ac48e85e512890aee00489e51c25082601b891703fe16344a041898012228c452858d116905b6002820902da09c428d846503121b043aa85370d7e36c43858791006e116c2c78a190b3e2902154c53709a612b479284410e7905b6217816c84f7116c599416d800a00dc1048aed04f6243c48988e111d6167c16d870902da1fa210bc51b006e0aa4180875d0d46085a154c51b11c60aa446a427b89a623fa10bc59f05f222e2104c465001200dc28b820903121b0438587550a6e09c422d89370b3e2512104c009006e229c28b827102d322b422d88a90b5614da002c037000a03e410b88f1133605a4531892905fd05a64cd803708ca05a44ea825114b601ec6d686cd0d820822128c355017e116c20b416988ca282c28d816914d6094452d807b01ba023c3dd86bf0d8236c43c887550a6e163c79b8a7084a33cdc538851b08b609ec29b416988ca134c52d85bd0f9205a210bc00501f21334128821685471fcc5044251806e09445078cb10d7e36c46d689d884a3146c5078cb10d7e1b046d887910eaa14dc53a8f370b1e29ea10bc00511e903e60048952812336c43c884b31881001607c8217000a0bbc4da832f1021020e0e381fe800b085c002808301220d2c52682db0dce2a3a048c25101062934197859f01221c22128c08304a215144f8425188ca2a7c0c0c3a1045e17dc3e481810aea04fa041c34b02060a0c2a84005842e00dc5128545006e13341a5851b02b607fc15182bb04a2198c197834b0a3606143a98755010636c40df86c11b4a00140d642a38bee2b945144217806e) (ReplayFast.packedGroup 6 0x16f423480e3058202940c44069800a05f4029819300d201d416386e5057a298419982c30a2e060c33182610f2a1e5c3cc879d0db21a7c15c84110586134c10989d7146a1a3c0f3828705ba113438283df04aa087a0c9cb95000a0b0c0298193009e0a7a161c7f713b60d3c51c429f8dca0af45308517053e098215eca5909a6299214fc7990d3e1e5414f82b993a229742f58304853f10443cc869f0f2a1cb410984d301721a3c06c844d011e0f4c3a4404f857e3d0c7a2852f01420a7c27584fb08f60c2418a80c501da013c72d42618a2e209c338868f061e18fc4e241c580a63ecc15c807b038a145c13082bd04ca14da0e2c053000a05f415e81c485730b0c28b82b884c307fc130894085873ecc029800502fa0af428b82c30a6d0b1e15f87eb1e890b0e22d87f314fd071628b8053000a14dc22a80e101c6030404780a5038a3d545dc42c181c2038c06080c5014a071438a42bd865e1d7435188028573082429b87530f222114498420988b20822057c0f5015e05da041c083143d0aae234807b085e038c05c808f035a1c843dd429f828e05da130c587127109460e28260817b112405e80bb0e7a1a6425a861708e108a623285e1075a0eda109c81304261fc2029c00500a616c4054861b01c6036422a80b90452094420b835506a22b0c4e242898c96172c1f4425184520014029809f1586254a114c00500a6027c0548ded0b62038c234845501b202e478281d792ba13644b341b788b21fcc20b875501721cb440280dc828337745d0410b86560a0478b4053800a042c029807b02ae10bc23485bd081a158c0f585c701c601842f98e59159a2aca029c005021604740fa8ee500a606dc0a088c704a222aa0dbc8c9115a071c47c4141800a042c0fa88d1050233fa08ec1611c4a394c06280c10bbe05040e2804f03ad042e00281b7023a01ec0ab842f08d216f417a80e300c202b4052809b009e033c0a08177021606261dc8ab30a9504760db800500a60474459891303121efc468411d800a014c0db8ee502fa1dbc114811d11ee231c47687bd09a60a2208ec1b7000a05f4772876f1226047446842299196241c477811d861e0a0417385cc80a71784093822f045202b42328e8f1c0a014c08e8f8c836f06dc03d85bd05ea37742bd41b79226001428b8ee505460a7c482876f11ea11641a682e7036d0a7e002829f11c2001415182271dca0cf4179876b0dae23d447f88eb12160b846b1429f844e0a7a151c5e1024e08bc0568e90853f2384482833d1dbd0a4e1dd8f7c84e716f41d341118fae0442134c3510f05099e1998eca84b70d2c1b54243813e0b9211dc5250485002e003800a807f1a5c01f4237802a08ea091c34f024508ce2328340845f1f643d5420b814a121a0fec5490a750766119800483a7056c0fe418f85220e6a009c291002502d614880b481fb0a4407e402b883200aa0b2c15b02c9061e1978a6c8033063c00c400b80160e1a0c0c27f05d901ce040807282fb0674007412d861a2d02095c93503fe079c13e82c881f33ac4692817e800b3b9400240cb82fa242a042c07b08d210bc0718085014602bc0bb820b03a60f0c1dc85bb0819002655b80e2800b00244cf8009025a001407c803f14de032c0048037141e04ac26c8a5e81f3001400480370302283c53781171c76391c07c418180123e720b4c07b02af16f43e0412b80f611a42de87c103c611647d640cb801204b45334091866207340b440098196002403d803708d216f45b1840f07860f040f18495085100260958187001202444d3803702ae146c22e82d10a6d04ae065803702ae0024048812d025601ec23485bd081e078c0c0825b0ac2337a095c091025a001401b812b130213644c240cb812226e4048800905de00dc0ab851b019626520c3c091025a26ba004c009124602460488187065a1164141825a830f0244004803703b224fa095c11708e6039c71d4091825a00dc004809112c604ac0c28f3704cd04ae096800912c6081454b403f822e1e2471d803f0132178c057839c814f0d244984091800a04ac04880a7045e061c0cf8309061a09cc11b4187814e08bc0c3832d0a36020c06581c7139908be0968a91014e04b401b822f030a099e5c98a1f13d6166c523422f814e0244096803707ba18dc50f8779148d061e0488363000a04ac0cf830d04e504ae05380910256061c1178237838e27d2117c5f70ac63eaa0c3c187099a071c4f84187806e239426683dd0c6e1de4526412b825a2a440968266814f04b4004896312d6002401b84590a2a14dc3ae812b127d02460c38005033e0c241968037045e06140488aa5145229442cf85e50e120b2c4fa4091845e0024002819f061a0c247d38037065a134c11b8ba7012228fc4e6807b08d22d8c05380e0846f28bc0658a56845f002401b822e830f001409682371f550246048818684cf1334547409181221c22117c2ab045e1e72132c45912c508de03d84690b7a1ecc3e0862701460ee42a48e7101c108be351832d12e224fc1a6828306d9036e03d84690b7a1ecc73880da840b0a0c1a5832d17ca096c149870882d30b7414d412d825a267c09680370f5603e4507412d800a10241868381020e02c405586970a220024096834b02d202e404a841708aa043c071806f1e1a033a0b4c78b003e01bc06c412d8012)))) (q (q (ReplayFast.packedGroup 6 0x9c0778053081603aa077c0530046009c6ed8013114220fc43281830fb2215438d8874804f014c009886d00a6220c07780230212009c02980130fb2211c432854510a903be013805301d713fc4234097956203bc11840278046025c0d88027015f03243e9409780a6129c0578641012e1d92057c023015e014c009880e815f014c45080af016f014c44140af815e02dc2c680c780a6219205bc05310a902be029802308ca129c05685e1167a12640da8097825e050202bc687109d015605584650fa6015407140278046014c36380b68047014c1be80530086059402b85f70046158c0134023804620346d8881b0086015c2fb805302ca158c269887080af014c0b2889300a6008c0e38165012e03ac42c404380a600540b2889b0046014c0b284fe806702fc77e402380a6059442380230066008c1ae87190046014c0b283d10026005402182191ca60dfc2ad8abf0d5a194c0ed8cb88087014c0b283d10a2e010c14580af0215010e6be80238086014c009883900461d9409786410289008e02981651106015c029816507a2008c00a80c710be2244429827f099a223c093816c818f014c0b28023002a031c0bd88630b0e2272063c053002a049c063417b88b214540298165021714dc0bd888080af008c02980150486015a011c023008501a602988468087014c0a7402380a6004c08588390192059402980230bee0b5c14a8883025e07943e188748047061c0298165110600540b2889b0a2a008c0be81651102010c42a402382ca20dc42080690045061e02981650ad2153c2f3888302ca05f40b284cb1141042e029801502ca0f4444d851511062194085853702fb1164449410b8eba1a8c085416d912a21ec1588872829f059442340c780a600540b2889b00a60594266889880af014c0b280151136014c0b283d100ae02de43280c71141015e029801502ca1ad4054876d09d20cec05c889310ca1ef4450403380a608f400a80470eca032455f8ab1016e00cc02b8726828b014c0b28015028321d44508883028a226a093c50f0cce394c712853106ca2ac406287d50c023a7c70f410d818a34fc02b80e0815f05940298069012e16bc0c18053015e059422c88530e3621ca063c85510ea220c196837a815f116411b409788b2217a034c4591079014e7728029800a01f415180690052201c0028053012e02b4057409780a601a603d800500fa00a403481f508d2055c53d8a6707260d640db4053800a01f415180690a36014c01486e50a6e1d5436087530ed6001403e87911b62089c0fa8a7b141e2d045398c411dee0c245798deb025e03d4041c6d7009501f604b8083000a01f42308060812f001404184650379020e01482bb00d101fe2e385f3029e2b2a03ec06902da00a6002807d03ea0764029806900fa020c20c80050052115403f806180c208ca03fc06903b2014c03e8083083200140148455037900a628d8f050a6e1d4c3aa8db10d8236947c28da7005201fc04b86ab085636b43f04083800a07d404184550326021c07e80838a36014c29b80830ea636c46d687550d82369c0ff810313e101f600280c705460014063822700fa043403d815702fa043403d806900a60d2c0c382d90a36049c29b82e708b2287a093c7530eaa36c43608da51b4e04bc07a8368821b01a40c480fd88b20432063c07d00d2001406380fd08aa049c030c07b015a17842de82f501ba18240308e59094e02d43ec412780d201f40638233000903f6029851b000a14dc3a987550eba36c436086a31b4a369c716812f01ea0b641b48232818f031c22a819301fa01ec0eb40fd824e031e029851b0a6e1d4c3aa8db10d82369c15781030a8627c203ec00500fa031c3eb87d8818f03f403e8069031211540c980c700f616f40a082f4818f04440c48053065e071417387cf0e12031c19140fd80fa129c00280b50fb201a403e80fd00f6020c22a819303af16f456f40fd8106129c05a8053065e071417387cf01fa1c2203ec0690312115403e8005037b143405685e10fb2381427d850280fb01a40c48455032606f403d85bd00fa0bd20dec0530ed606f417381c588b2116c50941bd86960cbc28d81830f9e1a1477e87090e1e1cdc22c82a91521064e1a58053065e146c16c8efd1e762ee20c4c51b00a614dc3a987550eba36c436086a31b4a369c2618e2c824f116c22c81bc81fb36c43c88459042d020e28d80530a6e1d4c3aa875d1b621b043518da51b4e38b409780f505b20da43b582e7010502be03d8461074a16040e08437059a18a41374069800a01a40ce82a301fa254a052c0f50c46128204dc08f014a026c06b80af032903f60028069033a07d407e807b02ae16f42348393024d05f619e87cb1755049e28b826512e2258c29b84cb0eaa179c39686090ba23c2207ec005033a145c10485370eba1a8c0eb876b00a600140fa819d0fba25c2027c2bf1e8a013c23d832080d3001403480fd0bc2049c2328e8f03d608bc3ac8e9c81fb0014034811d00a605f407e82f30312021e0438bd48313145c4a9820906920a047c7417d82fa01ec2de82f51bb2086a0bec069000a04744a98005023a06240be893e831308241ba417d8eba1a8c0ef408780f6055c18e832480d301a4002829102fa03f40298953065e021c1df858880d300143ec81c512a60014034807b02ae) (q (ReplayFast.packedGroup 6 0x3b9407884d5003e3b9403f80570816211c43a886d05ba18d4450405780ae01fc00f8ee509aa02c643a884710da0b7431a80df10cd015e03f801f1dca0434007837f03de0b64058822f09aa0b6402b81cd1f7902c60b281d110ea015c75780da80ff01fc10c801e80ff007c772807f0bee04242b180b080ff007c772807f01e311a423280b182ca02c203fc533094e007c0fe8ee5003a03c407e822f09aa07f429a811680db01b403f411783e2337c08b84d303f22b442de886b10ba037c438411787a2073442140fd82ca129c269888b0b7a07ac55685c71ea103c60fe835f0cce3b94298855b1c3e05841538e251ca638541bf808b0d5a194c03f87d50afe37ba06fc287017e079c13440579096015c42b40db839a219413e81e71a4101fe305860f0bde124a02ac94d141d007e00f8157003e129c078801f01be1a04517805501b601fc2e284d3054211a42de807b0ac610342e385a3159618dc3bc8a5681b7007c06f868101b628ba06fc01f094e037c078c66100a9037e00f8a0f01b61334099853509a60a8423485bd00f61934206840f075607846ee850a81b7007c074853509a60a8423485bd00f6103c0f18fac819f1f6450780cb81d2026629a8465045e3eb203fc01f00fe11a40a2407f858201ec0a2405580aa007e00f801d00fe069400980cb0696061c04c87d9022e3e946d88709019e3eec0ff898906b60b8c50240cf91a223843ab88c28133007c03f81a5003a032c0c381650131032e00980cf021223d44418a0f07fe2762044c6c10e7501fe03f801f003a032c0c7806101e2036c3ec83430112211c49884bd1245036e00f80df094e0594423855b02c216e4269888b08d2036a078c83f1166203c0b240df803e0fd203fc01f094e01fc26984d510f2211c23485bd0ab6058406dc3a90b4d02263ec8088819f059444140cb8c8204240a7407f803e05ea030c00f127d01161c2855a803f011400e8061003e0d2c02f86cb021214540c48db10e1201fc13884a7099a3e843218a4c80ff129c2698fab0eb2036a00fc109003e129c06782711f350186022805f021203c42de807b05ea0b146ec87250851017e0848465037a0182022c0450bee158c09f817c808b011428a80cb0eb2017c03f80f1069603f40c486d109a61a7c53f8a3f13c6285c2088779017e12bc227405f81961d64022801d15da017c1a5801d0a2a037c23485bd00f6021c20782d903c614d466f8159031236c40b6870908c5062640d81ad017e27320b6c6cd1b621b0438487711e2a0daa0acc8c3039a238202fc01d008a032c3ac80f108d216f403d82f5081e0eec0f1853519be05b402f818913320734504405f894e206c02f815883131b3436886c10d3e1dc440980bf12e505b645d81cd11ad03c62698a5e8197129c0658fab08d216f403d82f50ac6103c3268dbf1cb1032e022801d094e13340658fa1136a174c547404581e20d8c32080451f3103c600e801f01e205b4067807f88d216f42b1864d00fd05fe03d856305ea10bc2f98e7082db007400f8f98801311a42de807b001207aa078c01d003e007407881ff12a60d2445989631246252c13f861081e3254c45989631246252c498827f0ab9007e007811d05221a5200ec01d003e03c46ed815789aa04920a9ca7b054a2762078c0f1003e00740b281251586154c0b2801f0163134c445401f81e2007400f85dd0d023b940a98119145e02c46f685f101d217142e48a5682a700747728144803f3b9400e801f0d2e015200fc01d01e2007c08c84690b7a01ec207840d016237b40f18dd9085102c67728055899a04ca00fcee5003a0a8453380f114f627643958a36803b007c0d880f1003a0154058410790ca0f5c42a40b18162007c078801d031e1f640d88106822f21d4432886d0b922152083c18f019e037e26980db947e269c50b85c913c5033e269895c80ab016c23280ab0f1a037c02a80ce80b716f423280ab09160e9470e805100b61fe43c940b1803e119405580b108120c2c184830d014611f40e48e0d0af902c62538533003a10042c5401d803e06c42328511015610040788515094e1a5c058876d08120e04184830d020e007405c80a301b639c439c8117069606b436886e104f628fc4d3812313c5045e13d895c814719245e3405f839a27f200fc0f1003e017c0b288470133219444984d30b4a222a02fc0f1003e063c20084a702c2394c12185b900be2afc17b81db09dd007e078801f00f6046423485bd02ae10346ec8c8d0851007e078817d1bda067c08b8f350af2039c18480990146391c27984770cf62e7400f806f02fe1954214410f81b63eaa078c16d02a603c4087818787ba18dc084816510ea211c3bc80131071043e0a985f70ac6054c2fb8f3109d213d408784f3094e039c7d5417d894e3eaa0b6c16d02a617dc02381090ac60594269887882f7129c7ba410f8156119434b80b1021e10d4785860a82db054c79884f30bee011c08485630e72039e0738f3482a7011c25384d5024a05040a2c4d30541050603d846916c607b4738842e824f011c085c1d3141d03c602381130c8202bc13540ef91c21ae449f40eb88120c241c080ab01e1009e26a8053002621b401180eb0212009c07580231bb6014c00984a7107e21940c187d910aa0a9c4238dad06aa054c43a86cd027a0a1c5b38e2681d7) (ReplayFast.packedGroup 6 0x2b3a003c0190012007c000801d0d022a5c02b81f3006203a4016813301421714239841108b2027416d828706560a4428b80250396323402f80f5000e128424e85d902ce07243fe861f025e0eec2c880b90351009600c82a10012007c000801d0d022a5c02b81f3006203a4113802d026602842e284590a2e02741a3804f0bb2177c0b380250cb218a40e4811b00fe2092018c681000202741a38214805b007c00c805703e60024000801d0d022a5c04e82db050e136401882a1073203a200fc01f003201540098019000229d400f80550c4200241798111104604cc08d85630089007e00c801f03e600b4092800114ea005414887d901d20fec51b402d805a00ae00c802a805b00645338009000229d422c8a37050e145c00f876f03e60b7401680e9033a089c2e28351006204cc02581cb009e17642ef8167004a196431481c9023607b441282a100ff01fc18480030dae034c06b8591040d01fe2e886791be602e406a81ad06ee0a1436640258b6617f40128ad7062634a2027c009044e104422c801903d6092412582a10612023c3dd86bf0d8a36c4398872f035a1d2405c83d3083a09da025c019000229d400f81f30012145c51b828714ce116416e876f005a03a40ce85c5006204cc208829100be03d400385d10bb2059c027862303920a6c0f686e90dde29ec6d8872f18821e9c211812f01720e4c2c8804a809f100c32c860319bd001e23980190012089c208845903d60a840278c8d094212742c2862918a63a54274811b0612001c6e98ac10165017e63b8ef6809f089c124824b19be0c2406980d70136379c63886bf0bce0f8429440318032136462e82a10c4616f40f581670cb100b616e8287012607342f681330ee21b14361872f0dda1d2404882990726029200fc0090032000453a801f024e01541888124803f00640008a75003e0054015c2910fb2032a00fc019000229d41488009007e186c09980e9007202140224009803200ac34089fb0032000405a8055006200ac00080b5003e002400a87d900320d2409280e9005a07ca018c02b0692006400080b5003e002400a87d9129a0494074827f00621c246d8804f1b5a1712027c12109b604ca015c9d9000202d400c8055001200ac00c82c3000202d400f80150fb2049451b80e903e61dbc143822303061c0435f86fb0cc629ea015c019000202d400f8009002a1f640928055146e03a401585c5030a2abc0a986cc8057007c0048015015611940908ba50f1a102418483670209002600c802b0d0227ec00080b5003e013c02f80090056006402a876f0d02295c03085c480bf017c027c02b0d02006400f8001016a10b403f804f03fe2504503806195fa190a027c01900561a044fd801901d20064015801f000202d45c4804f1f6609fc3408a5703e601840f381cd0306119c5cc859a80ff2e2402786811f66003c05089fb0d0201fc462870d136d01fe13f806183e617a4099404f8d02000405a801b0b8a01542ee8a5701d206142cd81e716d900ae00f8001016a0064015805f0012171400080b50fb20064533874713b100267a180a106320024027405f800202d43ec8057803e006401f80850266011626c82a08057006400080b5019e00aa01cc09900a900ae00080b500320154074833113b2088c1618a67005607cc0c1877114f628dc35f86631d8500ae00c8a6701d2006400f801b0b8a276405f8185000202d402a81530dbe1ccc3f885eb024628e200fc0010032007653a86811549006600c80011e6e17dc2b18a87027e3ea200cc019000202d400e81ff00c228a400a83e90fb2179c50783d71311007600c8001016a007400a802f07d21f642f385ef0f6e1f9400f810700560f5c55d402b89b626d200fc001016a00543ec8847124624c44a582e90871007600c8001016a226c0158a7505d227d454887d913720d6c384870b1b621b046d6870112d606c44874019800202d400c81ff00c228a41aa83e90bce283c05f8dad07ca1b4450f86e100be0fe44c440198032007400f80390a5a192c1f485e70bde1edc022805f00ae01fc4e688d112f627c414382db039a099a03fc07f1b5a1b343608cb107ae26d203fc3d71185015e4a58967124624c445982db011232c2022c0570a36011446889eb13e2116418185c080af252c4b388b30eee188c26c86590b7a2572022cdad07ca1b344828dc7151d00e600f80190ede0074000896b13ea00046d68db10e120aca00fc019003a000453a83e90bde1edc4a988f513b2271c5374019803a000400f801901561a5c204830904f2028c0874019816a199c00c896b13ea00e4779817f1f5500e652880391371007e000801f08120c2413c8a74803f000405a8667008a0066296864b0cd20fa413c801f0ffa17bc18484c7098a1db400c81a11bb211e475d8241004a01bc2dc8428808b000453a401f84f20c242968143029209040d0819b09d605bc0438288803b0004017811d09da156c70f8e25008a394c31b85e701720304128812f00ea0bd4528801f13ae267428b86e504fa007200fc71315221bdc34f87f0803b275c532899d04460d3c5ee40178672119476f80ad0bc212641158b3d0c1e0de400b82288003007c77281b9003e3b9400e807f00ae35f43ec8165107e21b443a884706663b9c40d88990d9a1b040cc808f0162000433e4057803e))) (q (q (ReplayFast.packedGroup 6 0x3c41f84d509b6137c487890b11fe00762868bf908c2007a00bc7530f2236c433183590f4e310475f8539037e02f2007c00f02ca001c0578025001e074c49f800f003a074c01280291a3e00ac00b80010b3a2812015c025001e074c0028a2e804b003c0038165015e003c0b284df0056009402d895c8057003c0b28007015e00943b0800e804b005c195800f05d2059400380010a360d2c3e78efd0e1202e4610802b0156119406e80250fd2016402e843d061204b2012c00f02ca0094015c00f0002146c00b832b09b600b200bc01d002d00a6014800e802f003c0b2801700b61ffa00bc7e3001f001c0008053001e008c0578846801f000402980230066003c00382b7040a2152007c001003a02da003c0070062059400b800f0522000467f822f0d2633940fb8cf0800f00c40038017001e00d401c802b0e9a1c2c360870111a100e601a8031000e005c00780050002276c4698fb30fbd00d6018816502b6005c232804f0062059400b8409061200d40ad800712da1e344148105006f01dc139403589aa00c6003803880572764003c02b02ca00dc00b800f000200c401a802708ca0434021850d061e1e543608701121e001c239823f029618741088ad901c5010e00084db061e1e543608701121500d601580311bb60592018c02b006e146400b800f000200d40188001061e1e54360870111e900d6015816502b6005c022802b02ca056c01b8017001e0004013840907021e3418484db00ca1e74351874d14d63edc082803504e500ae00b800f006e012c015800100460a443ec883f10aa060c1878795157221d2017c069107d00ae7728017001e00dc0258055005e00ac0008057008600041c682571115015e0178057006e005c00780650ce61e52034ccb111310196000830e80af012c41f405586ae0a44000802f107617ac18780230f0e1e5412b84550d8221e477b87bb01ea106c2d0404f824203aa025c0170f0a00dc000805300461b1c44180438b1a2152012c15b00b6009201bc0050066059400b800f0522000401b81830e020ccc35f87d9137e088c52b8b931c0d00de01b8043006605940ad8017008b048423280ea808700cc002882e80670014450802f8002014a015c0050002010a00bc0171262005c0008053031e24fc019802f0056005c00088b301ca1c02019c00100a6063c00b893f005e00ac28c8017000200c400e8952806317ac2a3402f802e0004034402b8062005e00b803303fe146c0008045005e00cc4688033008a2aec0008023009627d40158932809700040134045806600e600080c6802f005c019c001037600cc0008053031e00144508a2f0ece1c02019c001037600cc01bc005122500ce00081bb003a0d5428d800100a6063c0028a7b114200cc517402b81561184015403386560ba40194031800a25c2017c0630e0100a63638164804b0014418401793f600160008005002e00a40094005800a093c002893f004a00040118053000a005c28d87d91a3e21b41478a04804b001400b8a0e801b0004077886c800b00140b28109000a05940ad800d0522005c3338025031a0d9470f802f0ab6394c2f787d9012d009601b800d002e0004002876f004a129438586c10e0200e4459890f0a361a2c0184037800a056c00b80370d161f9201cc001071622ca002c005000200e40178027113500e6000801700510016002800100a6008c013810905221f640224005802e0004002807d1105001600b800103ea0012006c04b0002008c01381b100720cac027800d0a2e25ac1478a50809f0cac28b80308097000401182910fb2042401381b100a600e4022c847020e226c2f383e880730004011803700720036325852d0316199c23986b10982104c20a8065001a01742d1867f087900e60008053002e1f9201bc0170002009c53a4005800a220a015c1c1082a00aa018c00109b6259c016c28f149900ae60a83a507fa01c4203805c804b0d2c053401d8002376c01140178802000400b82a70045005e01587b103fa00b41af80010046009c23281090fb201b47358645173a14f42f3801d03fe005c1c88986803b0074467881f1181007600e8024805b000410c8036802f0004011801706be04ac48b402b80020864002400985b6002200fc3a51e7e18a411281c8802b109c00a401987d217bc334852d0b7a16e41c18288802b0b743ba400986563072003c35d1d5100060038ee50026000400a822f08ca3ef429a8cf90b3208340fb85b318fa2e5c6754001800200240038ee5113605946ed890f002628a438086bf1b6200ac00080071dca226c0b28ddb121e004c51480190fb2102c00f4019801200040038ee5113605946ed890f0e021afc6d8801900573e9c4b58e1b14a100661298001000e3b9444d816500261f64232810d03de08bc5638e2909be16f44d240098012001c00c8ddb06be1ec400081fd08ca0a9c08480d100da1f643228e6b0a7a2e742f3802b130e07fc1c8893c80570074467802590c6007e4e583fb12f100764dc8223039a09f469081e70796252200cc00902ca001c3d880011135002677280078032000400e8007002a004c3ec803901d1001e0008019003a007c3408009000e28bc31082f30222208c08d856307d5001e015801f0d0200040048019003a2a5c02b81f3005a04cc01880e9000e11a42de81eb03da) (ReplayFast.packedGroup 6 0x54089802f004218fc253803904fe1c6c2f58bfd0ab22fc200ac02f0c82387c2ad80390bce18dc00a4025803e3b94014401f805e009400282e3003e005c019802b00a200d402b802100b6001c143805d1bed016e01a832f00b601762f3856309ae003202dc02f05c60d1c73687970f3a1bd43518b7d06d60004178805a80af0cbc017802b02720d1c2ad86410c6e0b5401c4051805601443a584d100590146015802f000a0b8c0ad800705ee0a1c02880c51c4a00842688df7005a179c77987a307b2003a028c02f00a200e40c887650192058c27486b702a90146129828103de2bda019c01f002e00cc023c52f018a2de2019c01f002e159c01c8025000a00040f7828119cd009600f8017005e0ab400382df0f0a00d419980fb030635f4012800f00b2102c01c8223039a09b2012cd7d001e0ab40038785006a0ccc07d86411c3e156c7128e530072179c31b80b9025e0d3c3be86f30dee1b0437586e1032a014411c8e42803f009400f40278d9e1bd400082ce804b00bc764800705be0a1c09a8351004a00845c686cf0dea0b3c000825d008e00d2012c00705be0a1c09a8351080200d407d83330a4a1af470d86cd0d9e1bac37a805103f60b3a00fc025005e007c01382e3068e00cc01581370d9e36c437a870900ae0a04141803903ea003a02bc13505c60d1c02e836b00720bec12240339e6e00cc01c4027805e04d401282e3068e00845c686cf1b621bd4384802700ae0dac17d82cf00c6000202bc02500ae016e141800e80af00940178021026a0b8c1a3828100721f2c10582a300ae158c2f3811b03aa188401540578a4e00341da806b0d7a03d426e8d370059009e5c68db10e12149c09a82e3068e0dbc2e78ba7004e2d1408f832d005607942f38259006a003c310803902be209413a85b3105500ce140805a803f0094003832b005e0a1c09a82e3068e007c336806d00d200cc252868500ae1c2427281a7007101b617180f501f603fc01a802d0a1e1a2c0d1802b001e141471e827f0c6e0f7401c40698f421dec003832b050e04d4171834700d21aec379870b02d60b3c100825a80d3001c1958287026a0b8c36086eb053a0a640e5857100da00ac79b806900720c1c384406d85c6134471e863b0c4901a679b82790d1600e418a802d06b62ed400785650069007e0128007065600bc143813505c60d1c0c2802100b2149c5c6801f0d9a1b3c6d8802b0dd61a4437a8709059e096c03482010d7901a607a80fb01fe00d4016850f1b6a068c3118235001d015e02b832b065a001c066800e80cf01ec1e4852a80cb16441e440638a4a0d2c17d832f065a0cac01a800f000e0adc098815d006e00bc2ec8411171a04d417586d10d9e00ac34f86f50c42191c16982cf0252046c412866f03ca16cc2d684550b69017679b83dd005618dc26482fb18da00ba02dc34b007202fc6d686d11b621b84384825b05fa0004131403d8bfa00f202cc6630041015e292828e80ab02fc76c87d080a718dc3fe4051850e03ec6ea404f806a0cbc1a38b21002d012e0b887a88093369c35f86c30dda36c41c98169030a010c0228021001a004400386630a4e1e9c6208395072e129c024802f082202ec14e813b0e7a1a6430a8470808b0e4c0b483f7001a0e54016400180022d62021c001105900e600089f8806f000454a403580022442019c0010d0500c600084e0805f000452a402d80022a72015c001154100a6000889e804f149c1a582e3026a167470d82fb180100960008eeb14f1008e3cd86d30f321a7c29280bf0bd61f44149845280430004553401180023bac0088aa1004225bc000834b145a002c52a8e3d050e04f440d86370d9e0f7437a8b59059d008608e8694802300047758021004a28b45508911154e2a5454e81030022007c4b74011800228b43ec89bd0022008c1178283039a32ec52a81730c7e1c8a012c00100423bac5168911154e00045508a9d08de198c0c1851f00cd008e0008a2d0fb208bc1ec89bc804300040108eeb145a2a845538a950fb209c423289bd151608bc1ec8283039a337c52a83ed0c7e34d432a8d3a803f0004516800b003d008600084191dd600845168aa700162954143800114aa2a84011871d13f1008e1b080c9032201e40ce824701b213cc274822d0eb500860008a2d12de2a9c0008aa105ce007e31a8a54803b0a0c72f4017800225ba009c525112d003e00089bc801b0004545400b8002370a003c0011459001653c8001800200140298012800b001c006840b000e0004011800d003a009c00b80530016001449f8a2f10da28a44c4851b066a136c0318a25032e03d460a84df142d0036003800d0016159c000802714510036005800100a6003c006801f0016042a00fc0010016014c436401d815a0ad200bc00b001e2382005c01f0002001c002800b09be1c0400b8021003a2a3428c80630ace257200ec001003a008a010c001004e008c54385bd045e014424b8020802f136c0008053000e00147b98a9f0a32018c2b38966801700040118465004e0ccc0c18053000e0014450889b0a32009423f80291dee03d408080f7182a002c445814d08b6211c00b85368053000402980051142146400380630ace211a012c00100a6001c0118027113600144508519001e226401784d900c6222c42380370299007e000802300a6)) (q (ReplayFast.packedGroup 5 0x11ac00040038a7e00060128005005e007c014800700020b84179800900061a6c0ba8119001e00ac1e2800d05060ef2001c2f3000a0b8401a800b001e0cf415180370db6021c1d88045005a00341268457011e36342678e91000600ac2ec86030bfd002e01a82f3000a0b841a382831ee2013c01b802b011a119464f81c31ada0a5c00683ef192d002601d819d00f203240b180e101b20c6c186822d08ca3132000c0050012337401b802f00020b8466e811505e604640228e7f0f6a356a004c005006a002400b8039005e0cbc03040099162001401c80210012028401585eb005e39b43cc86e100720d1c00082e105022aa45ff4009830600e4017802d0042148c2f580f300561c4473684110f3200dc37081b30936003a003c025003e0044014802b002a006479b800500361f6401b80290056087400b8035000e00bc00283470042148c155800d08ae104402c8183050e0cac00580430012008c016801301ea03dc00e812f18821b3436786c10d221c0c37a8f850e260b3c040863903d2147200ec473044e05dc0bc801d00de01d4061809501aa02cc025828d04060c2c354401388ae1044291825303060a1c19583471dee017c02486bf0d8a073c107820d1b621bec394872f07e6004c0d584251e12013409d85c300e5008e0c1877719621afc241873c803b089c0bb8b9b00ca0c240414009868e00243d687090e1600c46d886c10e86004c0d588151b4d006e003800f0066007200cc00500720064007827f00022e246734019802a001c01787d9003600d4002868b0032192c016855f0cb1006e01b8039006a001c0178005068e00842f5801b01423d14023852f1e86051c016851306120c5418c80b3020600041408af7197a354c0b9803d01163d7402080ec803717ac2918411006a005c155823b08ae003200ac0050016001c01783470036005c00a80210a4e00fc013803900a21f6405485b10eda00dc07184eb09d217ac20884550046015433a812f00a501460c282870302003a013c02d000e186c0078283039a009c01980571a6a014403d807502e600341c083e7076634c202bc6570b7216f469c848d091232ec20f8d3080a332145d68d351bba0fc417a800c806734940ee8eaf0af5009e07c83d8802b001479b803904f219a400c864b06120c5432f8b8900ce054475d8f5c802300bc0038287004a00140058347003e00a42538011002a005c09e803300a200e401386a080a3129c0848f31028213cc00680e7099e00b2019c13d030a0a1c19583470042016439a86fd0bce1bcc37c85630d221b4c0068221035e133c05c825f005a00e40cf830904ed0056003809f001e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25803 : (runProg 6 (evenMask 217) (s25803,get4 s25803 0) p25803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h72 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z995 20),(R Z5591 u91 91),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1857,(R (R Z6490 u88 88) u128 128),Z1857,Z1857⟩,(R u120 Z2872 120)⟩,⟨⟨(R u1 Z200 1),Z5007,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1206 20),Z5760,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u44 Z2138 44),(R (R Z6790 u16 16) u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3274⟩,⟨⟨Z476,Z5158,Z476,Z476⟩,⟨(R u29 Z1473 29),Z6082,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3594⟩,⟨⟨Z618,Z5433,Z618,Z618⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6318 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7661 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3849⟩⟩,⟨⟨⟨Z35,Z4656,Z35,Z35⟩,⟨Z1042,Z5624,Z1042,Z1042⟩,⟨Z1943,Z6546,Z1943,Z1943⟩,Z2942⟩,⟨⟨Z282,(R (R Z5056 u62 62) u126 126),Z282,Z282⟩,⟨Z1336,(R (R Z5855 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z2186 u108 108),(R Z6847 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3337⟩,⟨⟨Z503,Z5215,Z503,Z503⟩,⟨(R u93 Z1496 93),Z6138,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R Z7489 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩,⟨⟨(R Z721 u80 80),Z5463,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,(R u113 Z2612 113),Z3888⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4920,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z5671 u91 91),Z1128,Z1128⟩,⟨(R u39 Z1981 39),Z6594,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u72 Z328 72),Z5096,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1364,Z5986,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R Z7227 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3452⟩,⟨⟨Z539,Z5246,Z539,Z539⟩,⟨(R u93 Z1534 93),Z6202,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7530 u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5511,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,(R u49 Z2682 49),(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4972,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5716,Z1167,Z1167⟩,⟨(R u72 Z2069 72),Z6664,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5125 u62 62) u126 126),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z6030,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7405 u16 16) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3540⟩,⟨⟨(R u44 Z569 44),Z5278,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1593 93),Z6272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z7596 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3767⟩,⟨⟨(R Z933 u84 84),Z5545,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1827 44),(R Z6458 u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u120 Z2776 120),(R (R Z4413 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z999 20),Z5599,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1867,Z6500,Z1867,Z1867⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u65 Z232 65),Z5014,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5778,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z6803,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3318⟩,⟨⟨Z488,Z5172,Z488,Z488⟩,⟨(R u93 Z1484 93),Z6106,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5441 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R (R Z7687 u88 88) u128 128),Z2574,Z2574⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4687 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1951,Z6554,Z1951,Z1951⟩,(R u124 Z2975 124)⟩,⟨⟨(R u72 Z287 72),(R Z5061 u91 91),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1345,Z5875,Z1345,Z1345⟩,⟨(R u44 Z2191 44),(R Z6877 u128 128),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3359⟩,⟨⟨Z507,Z5224,Z507,Z507⟩,⟨Z1500,Z6152,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z7497,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3656⟩,⟨⟨(R Z746 u16 16),Z5472,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1752,Z6382,Z1752,Z1752⟩,(R u113 Z2616 113),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4936,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R Z5679 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1993 39),Z6608,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u72 Z334 72),Z5105,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1375,Z5994,Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3458⟩,⟨⟨Z547,(R Z5252 u91 91),Z547,Z547⟩,⟨(R u29 Z1555 29),Z6220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z7556 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5525 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z6428,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2713 113),Z4326⟩⟩,⟨⟨⟨Z141,Z4980,Z141,Z141⟩,⟨Z1174,Z5724,Z1174,Z1174⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6680,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z421 1),(R Z5132 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1425,Z6046,Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3563⟩,⟨⟨(R u44 Z581 44),Z5297,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1624,(R (R Z6294 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u49 Z2527 49),(R Z7631 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3799⟩,⟨⟨(R u20 Z944 20),Z5553,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u44 Z1833 44),(R Z6470 u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u39 Z2801 39),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1003 20),Z5607,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6518,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2893⟩,⟨⟨Z255,Z5023,Z255,Z255⟩,⟨Z1307,(R (R Z5805 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2170,Z6808,Z2170,Z2170⟩,Z3323⟩,⟨⟨Z495,(R (R Z5185 u62 62) u126 126),Z495,Z495⟩,⟨(R u93 Z1488 93),Z6120,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5447 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z7706,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4703 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R Z5654 u91 91),Z1091,Z1091⟩,⟨Z1969,Z6572,Z1969,Z1969⟩,(R u124 Z2988 124)⟩,⟨⟨Z291,Z5067,Z291,Z291⟩,⟨Z1352,Z5966,Z1352,Z1352⟩,⟨(R u44 Z2198 44),(R Z7083 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3413⟩,⟨⟨Z513,(R (R Z5233 u62 62) u126 126),Z513,Z513⟩,⟨(R u29 Z1505 29),Z6164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R Z7502 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3680⟩,⟨⟨(R Z771 u80 80),Z5480,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1759,(R Z6402 u88 88),Z1759,Z1759⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4955,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5696 u62 62) u91 91) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2001 39),Z6620,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u72 Z380 72),(R (R Z5113 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1382,Z6006,Z1382,Z1382⟩,⟨(R u44 Z2246 44),(R Z7341 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3464⟩,⟨⟨Z560,Z5262,Z560,Z560⟩,⟨(R u29 Z1565 29),Z6244,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z7572 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨Z908,Z5532,Z908,Z908⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,Z2734,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4992 u91 91),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1195 u88 88),Z5737,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z6779 u16 16) u80 80),Z2107,Z2107⟩,Z3234⟩,⟨⟨(R u65 Z447 65),Z5141,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1452 124),(R Z6056 u88 88),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2317 109),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩,⟨⟨Z599,(R (R Z5312 u62 62) u126 126),Z599,Z599⟩,⟨(R Z1630 u16 16),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2531 49),(R Z7640 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3816⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5570 u62 62) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u44 Z1838 44),(R Z6477 u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u120 Z2817 120),(R Z4470 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4584 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1007 20),Z5616,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1924,Z6535,Z1924,Z1924⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z275 72),(R (R Z5040 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1328,(R (R Z5841 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2182,(R Z6821 u88 88),Z2182,Z2182⟩,Z3327⟩,⟨⟨Z499,(R Z5210 u91 91),Z499,Z499⟩,⟨(R u93 Z1492 93),Z6130,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3635⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5455,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1729,Z6351,Z1729,Z1729⟩,⟨(R u113 Z2602 113),Z7742,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4908,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R Z5662 u91 91),Z1107,Z1107⟩,⟨Z1974,Z6584,Z1974,Z1974⟩,Z3012⟩,⟨⟨Z300,(R Z5090 u91 91),Z300,Z300⟩,⟨Z1356,Z5978,Z1356,Z1356⟩,⟨Z2215,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2215,Z2215⟩,Z3430⟩,⟨⟨Z522,Z5238,Z522,Z522⟩,⟨(R u93 Z1528 93),(R Z6188 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7509 u88 88),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3688⟩,⟨⟨Z776,(R (R Z5497 u62 62) u126 126),Z776,Z776⟩,⟨Z1763,Z6410,Z1763,Z1763⟩,(R u124 (R u120 Z2665 120) 124),Z4199⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4967 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5708,Z1155,Z1155⟩,⟨(R u39 Z2032 39),Z6654,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5117,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1413,Z6016,Z1413,Z1413⟩,⟨(R u44 Z2253 44),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3510⟩,⟨⟨(R Z564 u91 91),Z5270,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1569 29),Z6258,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R (R Z7577 u88 88) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨Z929,(R (R Z5540 u62 62) u126 126),Z929,Z929⟩,⟨(R u44 Z1823 44),(R Z6450 u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u120 Z2764 120),Z4379⟩⟩,⟨⟨⟨Z182,Z5002,Z182,Z182⟩,⟨(R Z1199 u88 88),(R (R Z5745 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z466,Z5148,Z466,Z466⟩,⟨(R u29 Z1468 29),Z6068,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3578⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5425,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6310 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R Z7644 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩,⟨⟨(R u20 Z991 20),(R (R Z5579 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1850,(R Z6482 u88 88),Z1850,Z1850⟩,Z2828,(R (R (R Z4507 u62 62) u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4527,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z996 20),(R Z5592 u91 91),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1860,Z6494,Z1860,Z1860⟩,(R u120 Z2878 120)⟩,⟨⟨(R u1 Z201 1),(R (R Z5010 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1212 20),(R (R Z5772 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u44 Z2139 44),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z478,Z5159,Z478,Z478⟩,⟨(R u29 Z1476 29),Z6084,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5434,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7666 u88 88) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4667 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5632,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u46 46),Z6548,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2946⟩,⟨⟨(R u72 Z284 72),Z5058,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1342,Z5856,Z1342,Z1342⟩,⟨Z2187,(R Z6855 u128 128),Z2187,Z2187⟩,Z3339⟩,⟨⟨Z504,(R (R Z5220 u62 62) u126 126),Z504,Z504⟩,⟨(R u93 Z1497 93),Z6140,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7490,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3644⟩,⟨⟨Z722,Z5464,Z722,Z722⟩,⟨Z1737,Z6367,Z1737,Z1737⟩,(R u113 Z2613 113),Z4079⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4922,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R Z5673 u91 91),Z1139,Z1139⟩,⟨(R u39 Z1983 39),Z6596,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z329 72),(R (R Z5100 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1368,Z5988,Z1368,Z1368⟩,⟨(R Z2237 u108 108),(R (R Z7237 u88 88) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3454⟩,⟨⟨Z542,(R Z5247 u91 91),Z542,Z542⟩,⟨(R Z1552 u126 126),Z6204,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2496 49),Z7533,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5519 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z6418,Z1800,Z1800⟩,(R u49 Z2688 49),Z4314⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4973,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1169,Z5718,Z1169,Z1169⟩,⟨(R u120 Z2070 120),Z6668,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5126,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1419,Z6032,Z1419,Z1419⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7408 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3542⟩,⟨⟨(R u44 Z574 44),(R (R Z5283 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1594 93),Z6278,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z7604 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3773⟩,⟨⟨Z934,(R (R Z5549 u62 62) u126 126),Z934,Z934⟩,⟨(R u44 Z1829 44),(R Z6460 u88 88),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2779,(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4546 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1000 20),Z5601,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1868 u108 108),Z6502,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z5019 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),(R Z6805 u128 128),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3319⟩,⟨⟨Z489,(R (R Z5176 u62 62) u126 126),Z489,Z489⟩,⟨(R u93 Z1485 93),Z6108,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5442,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z7688,Z2575,Z2575⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5642,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z6556,Z1954,Z1954⟩,(R u124 Z2976 124)⟩,⟨⟨(R u72 Z288 72),Z5062,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1347,Z5919,Z1347,Z1347⟩,⟨(R u44 Z2192 44),(R Z6880 u128 128),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3372⟩,⟨⟨Z509,Z5225,Z509,Z509⟩,⟨(R u29 Z1501 29),Z6154,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z7498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3671⟩,⟨⟨(R Z747 u16 16),Z5474,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1753,Z6386,Z1753,Z1753⟩,(R u113 Z2617 113),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4952,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R Z5687 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),Z6610,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z340,Z5106,Z340,Z340⟩,⟨Z1376,Z5996,Z1376,Z1376⟩,⟨Z2241,(R Z7308 u88 88),Z2241,Z2241⟩,Z3460⟩,⟨⟨Z551,(R (R (R Z5256 u62 62) u91 91) u126 126),Z551,Z551⟩,⟨(R u29 Z1556 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z7565 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z883,(R Z5526 u91 91),Z883,Z883⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,(R u113 Z2719 113),Z4333⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4981,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1187,Z5732,Z1187,Z1187⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6730 u128 128),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1427 20),Z6050,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2314 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨(R Z586 u16 16),(R (R Z5301 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z6298 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R Z7634 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3803⟩,⟨⟨Z953,(R (R Z5557 u62 62) u126 126),Z953,Z953⟩,⟨Z1834,(R Z6472 u88 88),Z1834,Z1834⟩,(R u39 Z2807 39),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4556,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1004 20),Z5608,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),Z6520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z267,(R (R Z5027 u62 62) u126 126),Z267,Z267⟩,⟨Z1310,Z5806,Z1310,Z1310⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,Z3324⟩,⟨⟨Z496,(R (R Z5192 u62 62) u126 126),Z496,Z496⟩,⟨(R u93 Z1489 93),(R Z6122 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),(R (R Z7455 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3620⟩,⟨⟨Z671,(R Z5448 u91 91),Z671,Z671⟩,⟨Z1712,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z7733,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4730 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5656 u91 91),Z1095,Z1095⟩,⟨Z1971,Z6578,Z1971,Z1971⟩,Z2992⟩,⟨⟨Z292,(R (R Z5071 u62 62) u126 126),Z292,Z292⟩,⟨Z1353,(R (R Z5970 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u44 Z2199 44),(R Z7095 u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3417⟩,⟨⟨Z517,Z5234,Z517,Z517⟩,⟨(R u29 Z1506 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R Z7503 u88 88),Z2435,Z2435⟩,Z3682⟩,⟨⟨(R Z772 u80 80),Z5488,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1760,(R Z6404 u88 88),Z1760,Z1760⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4957,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z5697 u91 91),Z1148,Z1148⟩,⟨(R u39 Z2003 39),Z6622,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u72 Z383 72),Z5114,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1383,Z6008,Z1383,Z1383⟩,⟨(R u44 Z2247 44),(R (R Z7342 u88 88) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3465⟩,⟨⟨(R Z561 u91 91),(R (R Z5266 u62 62) u126 126),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1566 29),(R Z6246 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z7574 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨Z926,Z5533,Z926,Z926⟩,⟨(R u44 Z1820 44),Z6438,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2753,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R Z4993 u91 91),Z176,Z176⟩,⟨(R Z1196 u88 88),Z5738,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3235⟩,⟨⟨Z455,Z5142,Z455,Z455⟩,⟨(R u124 Z1455 124),Z6058,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3574⟩,⟨⟨Z605,Z5420,Z605,Z605⟩,⟨(R Z1631 u16 16),(R (R (R Z6303 u16 16) u80 80) u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2532 49),(R Z7641 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3817⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5571,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1841,(R Z6478 u88 88),Z1841,Z1841⟩,(R u120 Z2818 120),(R Z4475 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1008 20),Z5618,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1936,Z6536,Z1936,Z1936⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z276 72),(R (R Z5045 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1329,Z5842,Z1329,Z1329⟩,⟨(R Z2183 u108 108),(R Z6823 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3328⟩,⟨⟨Z500,Z5211,Z500,Z500⟩,⟨(R u93 Z1493 93),Z6132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3637⟩,⟨⟨(R Z718 u80 80),Z5457,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1730,(R Z6354 u88 88),Z1730,Z1730⟩,⟨(R u113 Z2603 113),(R Z7747 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4910,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5663 u91 91),Z1108,Z1108⟩,⟨Z1975,Z6586,Z1975,Z1975⟩,Z3015⟩,⟨⟨(R u39 Z315 39),Z5091,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1357,Z5980,Z1357,Z1357⟩,⟨Z2229,(R Z7203 u88 88),Z2229,Z2229⟩,Z3433⟩,⟨⟨Z524,Z5240,Z524,Z524⟩,⟨(R u93 Z1529 93),Z6192,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7510 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5498,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6412,Z1765,Z1765⟩,(R u120 Z2666 120),Z4211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4968,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5710,Z1158,Z1158⟩,⟨(R u39 Z2035 39),Z6656,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5118,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1414,Z6020,Z1414,Z1414⟩,⟨(R u44 Z2255 44),(R (R Z7400 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3521⟩,⟨⟨Z565,Z5271,Z565,Z565⟩,⟨(R u93 Z1581 93),Z6262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z7578,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩,⟨⟨(R Z930 u84 84),Z5541,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,(R Z6452 u88 88),Z1824,Z1824⟩,Z2770,Z4386⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5003,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1200,(R (R Z5752 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z471,Z5150,Z471,Z471⟩,⟨(R u29 Z1469 29),Z6070,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩,⟨⟨(R Z615 u108 108),(R (R Z5429 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6312 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7651 u88 88) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3843⟩,⟨⟨(R u20 Z992 20),(R (R Z5586 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1851,(R Z6484 u88 88),Z1851,Z1851⟩,(R Z2839 u103 103),Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z997 20),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1865 u108 108),Z6496,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨(R u65 Z221 65),Z5011,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5774,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2140 44),(R Z6794 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R (R Z3286 u56 56) u60 60) u62 62)⟩,⟨⟨Z483,(R (R Z5163 u62 62) u126 126),Z483,Z483⟩,⟨(R u29 Z1477 29),Z6086,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5436,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7677 u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4668 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R (R Z5636 u62 62) u126 126),Z1065,Z1065⟩,⟨(R Z1946 u46 46),Z6550,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u72 Z285 72),Z5059,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1343,(R (R Z5862 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2188 u108 108),(R Z6862 u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3351⟩,⟨⟨Z505,Z5221,Z505,Z505⟩,⟨(R u93 Z1498 93),Z6146,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7492,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3647⟩,⟨⟨Z724,Z5467,Z724,Z724⟩,⟨Z1749,Z6368,Z1749,Z1749⟩,(R u113 Z2614 113),Z4094⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R Z5674 u91 91),Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R Z6600 u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u72 Z331 72),Z5101,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1369,Z5990,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455⟩,⟨⟨Z543,(R Z5248 u91 91),Z543,Z543⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R u49 Z2500 49),(R Z7538 u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5521 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),Z6420,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2705,Z4316⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4977 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1170,Z5719,Z1170,Z1170⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6674,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z406,(R Z5129 u91 91),Z406,Z406⟩,⟨(R u20 Z1421 20),Z6034,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2304 45),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3543⟩,⟨⟨(R u44 Z575 44),Z5284,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1595 93),Z6280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z7611 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨Z1830,(R Z6462 u88 88),Z1830,Z1830⟩,(R Z2785 u126 126),(R (R Z4415 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4547 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1001 20),Z5602,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1869 u108 108),Z6504,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z244,Z5020,Z244,Z244⟩,⟨(R u93 Z1299 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),(R Z6806 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3320⟩,⟨⟨Z491,Z5177,Z491,Z491⟩,⟨(R u93 Z1486 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3616⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5443 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z7689,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4701 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,(R u124 Z2986 124)⟩,⟨⟨(R u72 Z289 72),Z5063,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1348,Z5954,Z1348,Z1348⟩,⟨(R u44 Z2193 44),(R Z6882 u128 128),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3375⟩,⟨⟨Z510,Z5226,Z510,Z510⟩,⟨(R u29 Z1502 29),Z6156,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z7500 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3672⟩,⟨⟨(R Z748 u16 16),Z5475,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,Z2626,(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4953,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5691 u62 62) u91 91) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1998 39),Z6614,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z343,Z5108,Z343,Z343⟩,⟨Z1380,Z5998,Z1380,Z1380⟩,⟨(R u44 Z2243 44),(R Z7320 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3462⟩,⟨⟨Z556,(R Z5257 u91 91),Z556,Z556⟩,⟨(R u29 Z1557 29),Z6238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z7567 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1817 u103 103),Z6432,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2720 113),Z4334⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4989 u62 62) u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1190,Z5733,Z1190,Z1190⟩,⟨Z2083,(R Z6736 u88 88),Z2083,Z2083⟩,Z3211⟩,⟨⟨(R u65 Z441 65),Z5138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1430 20),Z6052,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2315 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z593,Z5302,Z593,Z593⟩,⟨Z1628,(R (R Z6299 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u49 Z2529 49),(R Z7635 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3810⟩,⟨⟨Z981,Z5558,Z981,Z981⟩,⟨(R u44 Z1835 44),(R Z6474 u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2809 u56 56),(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4567,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1005 20),Z5611,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),Z6526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2901 49)⟩,⟨⟨(R Z268 u8 8),Z5028,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1323,(R (R Z5809 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2179,(R Z6817 u128 128),Z2179,Z2179⟩,Z3325⟩,⟨⟨Z497,Z5208,Z497,Z497⟩,⟨(R u93 Z1490 93),(R Z6124 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5452 u62 62) u91 91) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z7735,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4731 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5657 u91 91),Z1096,Z1096⟩,⟨Z1972,Z6579,Z1972,Z1972⟩,(R Z2997 u126 126)⟩,⟨⟨Z293,Z5072,Z293,Z293⟩,⟨Z1354,(R (R Z5972 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2205,(R Z7107 u88 88),Z2205,Z2205⟩,Z3420⟩,⟨⟨Z518,(R Z5235 u91 91),Z518,Z518⟩,⟨(R u29 Z1508 29),Z6182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2452 44),(R Z7506 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3684⟩,⟨⟨(R Z773 u80 80),(R (R Z5492 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1761,Z6406,Z1761,Z1761⟩,(R u120 Z2660 120),Z4194⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4964 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,(R (R (R Z5700 u62 62) u91 91) u126 126),Z1151,Z1151⟩,⟨Z2030,Z6624,Z2030,Z2030⟩,(R u124 Z3087 124)⟩,⟨⟨(R u72 Z386 72),(R Z5115 u91 91),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1384,Z6012,Z1384,Z1384⟩,⟨(R u44 Z2249 44),(R Z7376 u128 128),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3467⟩,⟨⟨(R Z562 u91 91),Z5267,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1567 29),(R Z6248 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z7575 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨Z927,Z5535,Z927,Z927⟩,⟨Z1821,Z6442,Z1821,Z1821⟩,(R Z2757 u56 56),Z4366⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1197 u88 88),(R (R Z5741 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3237⟩,⟨⟨Z459,(R (R Z5146 u62 62) u126 126),Z459,Z459⟩,⟨(R u124 Z1458 124),Z6062,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3575⟩,⟨⟨(R Z612 u80 80),Z5422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1632 u16 16),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z7642 u88 88) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3818⟩,⟨⟨(R Z988 u91 91),(R (R Z5575 u62 62) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1847,(R Z6479 u88 88),Z1847,Z1847⟩,(R u120 Z2820 120),(R (R (R Z4505 u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4615 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),Z5619,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z277 72),Z5046,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1330,(R (R Z5845 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R (R Z6828 u88 88) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3333⟩,⟨⟨Z501,Z5212,Z501,Z501⟩,⟨(R u93 Z1494 93),Z6134,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7481 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3639⟩,⟨⟨(R Z719 u80 80),Z5458,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1734,Z6358,Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R Z7775 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4912,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R Z5666 u91 91),Z1111,Z1111⟩,⟨Z1976,Z6588,Z1976,Z1976⟩,Z3017⟩,⟨⟨(R u39 Z318 39),Z5093,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1358,(R Z5982 u88 88),Z1358,Z1358⟩,⟨Z2232,(R Z7215 u88 88),Z2232,Z2232⟩,Z3434⟩,⟨⟨Z531,Z5241,Z531,Z531⟩,⟨(R u93 Z1531 93),Z6198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7511 u88 88) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5501 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),Z6414,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 (R u120 Z2671 120) 124),Z4234⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4969,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z5711,Z1160,Z1160⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5120,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u20 Z1415 20),Z6022,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2257 44),(R (R Z7402 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3536⟩,⟨⟨Z567,(R (R Z5275 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 Z1582 93),Z6264,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z7582,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3764⟩,⟨⟨(R Z931 u84 84),Z5542,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,(R Z6454 u88 88),Z1825,Z1825⟩,(R u120 Z2772 120),Z4396⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5005,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1202 20),Z5754,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2133,(R (R Z6785 u16 16) u80 80),Z2133,Z2133⟩,(R Z3261 u128 128)⟩,⟨⟨Z472,Z5151,Z472,Z472⟩,⟨(R u29 Z1470 29),Z6078,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3591⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5431 u91 91),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6314 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7652 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3847⟩,⟨⟨(R u20 Z993 20),(R Z5587 u91 91),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1854,(R Z6485 u88 88),Z1854,Z1854⟩,(R u120 Z2867 120),Z4515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z998 20),(R Z5597 u91 91),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1866 u108 108),Z6498,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u65 Z227 65),Z5012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z6795,Z2145,Z2145⟩,Z3317⟩,⟨⟨Z486,Z5164,Z486,Z486⟩,⟨(R u29 Z1483 29),Z6088,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5437,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7686 u88 88) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z5637,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1948 u46 46),Z6552,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u72 Z286 72),Z5060,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1344,(R (R Z5868 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2189,(R Z6873 u128 128),Z2189,Z2189⟩,Z3352⟩,⟨⟨Z506,(R Z5223 u91 91),Z506,Z506⟩,⟨(R u93 Z1499 93),Z6148,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z7495,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3649⟩,⟨⟨(R Z745 u16 16),(R (R Z5471 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,(R u113 Z2615 113),Z4096⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4935 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1987 39),Z6606,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u72 Z332 72),Z5104,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1370,Z5992,Z1370,Z1370⟩,⟨(R Z2239 u108 108),(R (R Z7299 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3456⟩,⟨⟨Z545,(R Z5249 u91 91),Z545,Z545⟩,⟨(R u29 Z1554 29),Z6212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7553,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5522 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z6426,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R (R Z5723 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u120 Z2073 120),Z6676,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z408 1),(R Z5131 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3551⟩,⟨⟨(R u44 Z580 44),(R (R Z5296 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1606,(R Z6291 u128 128),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z7622 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3794⟩,⟨⟨(R u20 Z941 20),Z5552,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u44 Z1832 44),(R Z6464 u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2787,(R Z4422 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4548 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1002 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1870 u108 108),Z6512,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨Z247,Z5022,Z247,Z247⟩,⟨(R Z1304 u91 91),(R (R Z5800 u62 62) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2156,Z6807,Z2156,Z2156⟩,Z3321⟩,⟨⟨Z492,(R (R Z5181 u62 62) u126 126),Z492,Z492⟩,⟨(R u93 Z1487 93),Z6118,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5444 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7697,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4702 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z6570,Z1963,Z1963⟩,(R u124 Z2987 124)⟩,⟨⟨Z290,Z5064,Z290,Z290⟩,⟨Z1349,Z5960,Z1349,Z1349⟩,⟨(R u44 Z2197 44),(R (R Z7068 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3378⟩,⟨⟨Z512,Z5228,Z512,Z512⟩,⟨(R u29 Z1503 29),Z6162,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z7501 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675⟩,⟨⟨Z750,(R (R Z5479 u62 62) u126 126),Z750,Z750⟩,⟨Z1756,(R Z6398 u128 128),Z1756,Z1756⟩,Z2628,Z4134⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4954 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R Z5692 u91 91),Z1146,Z1146⟩,⟨(R u39 Z1999 39),Z6616,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z3051 u91 91)⟩,⟨⟨(R Z352 u103 103),Z5109,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1381,Z6000,Z1381,Z1381⟩,⟨(R u44 Z2244 44),(R Z7332 u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3463⟩,⟨⟨(R Z559 u91 91),Z5259,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1564 29),Z6242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z7570 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩,⟨⟨(R u20 Z897 20),(R Z5531 u91 91),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,Z2731,Z4336⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4991 u91 91),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1193,(R (R Z5736 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z6767 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3216⟩,⟨⟨(R u65 Z446 65),Z5139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1451,(R Z6054 u88 88),Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3568⟩,⟨⟨Z594,(R (R Z5305 u62 62) u126 126),Z594,Z594⟩,⟨(R Z1629 u16 16),(R (R Z6300 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2530 49),(R Z7637 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3814⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5566,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u44 Z1836 44),(R Z6476 u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u120 Z2815 120),(R (R Z4463 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4583 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1006 20),(R (R Z5615 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1920 u103 103),Z6534,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z270 u8 8),Z5036,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,(R (R Z5816 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2180,(R Z6818 u88 88),Z2180,Z2180⟩,Z3326⟩,⟨⟨Z498,Z5209,Z498,Z498⟩,⟨(R u93 Z1491 93),Z6126,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7462 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3633⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5453 u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1725,Z6350,Z1725,Z1725⟩,⟨(R u49 Z2590 49),(R Z7740 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4906,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R (R (R Z5661 u62 62) u91 91) u126 126),Z1098,Z1098⟩,⟨Z1973,Z6580,Z1973,Z1973⟩,Z2999⟩,⟨⟨Z298,Z5089,Z298,Z298⟩,⟨Z1355,Z5974,Z1355,Z1355⟩,⟨Z2209,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2209,Z2209⟩,Z3427⟩,⟨⟨Z519,Z5237,Z519,Z519⟩,⟨(R u93 Z1527 93),(R Z6186 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R Z7508 u88 88),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3686⟩,⟨⟨(R Z774 u80 80),Z5493,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1762,Z6408,Z1762,Z1762⟩,(R u124 Z2662 124),Z4196⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4965,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R (R Z5707 u62 62) u91 91) u126 126),Z1154,Z1154⟩,⟨(R u39 Z2031 39),(R Z6628 u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u72 Z392 72),Z5116,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1385,Z6014,Z1385,Z1385⟩,⟨(R u44 Z2251 44),(R (R Z7398 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3496⟩,⟨⟨(R Z563 u91 91),Z5268,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1568 29),Z6256,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z7576 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3761⟩,⟨⟨Z928,Z5536,Z928,Z928⟩,⟨Z1822,(R Z6446 u128 128),Z1822,Z1822⟩,(R u120 Z2763 120),(R Z4375 u91 91)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5001 u91 91),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1198 u88 88),Z5742,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z465,Z5147,Z465,Z465⟩,⟨(R (R Z1460 u84 84) u91 91),Z6066,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2320 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3577⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5424,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z7643 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩,⟨⟨(R u20 Z990 20),Z5576,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1848,(R Z6480 u88 88),Z1848,Z1848⟩,(R u120 Z2822 120),(R (R (R Z4506 u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1014 20),(R (R Z5623 u62 62) u126 126),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1940,Z6540,Z1940,Z1940⟩,(R u113 Z2939 113)⟩,⟨⟨Z281,(R (R Z5049 u62 62) u126 126),Z281,Z281⟩,⟨Z1335,(R (R Z5852 u62 62) u126 126),Z1335,Z1335⟩,⟨(R Z2185 u108 108),Z6829,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3335⟩,⟨⟨Z502,Z5213,Z502,Z502⟩,⟨(R u93 Z1495 93),Z6136,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3641⟩,⟨⟨(R Z720 u80 80),(R (R Z5462 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,(R u113 Z2605 113),Z3887⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4919 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R (R Z5670 u62 62) u91 91) u126 126),Z1114,Z1114⟩,⟨(R u39 Z1980 39),Z6592,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z3018⟩,⟨⟨(R u39 Z320 39),Z5095,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1359,(R Z5984 u88 88),Z1359,Z1359⟩,⟨Z2235,(R Z7226 u128 128),Z2235,Z2235⟩,Z3451⟩,⟨⟨Z536,(R (R Z5245 u62 62) u126 126),Z536,Z536⟩,⟨(R u93 Z1532 93),Z6200,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7516,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5508 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z6415,Z1789,Z1789⟩,Z2681,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4970,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R (R Z5715 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u120 Z2068 120),Z6660,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5121,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1416,(R Z6026 u128 128),Z1416,Z1416⟩,⟨(R u44 Z2260 44),(R (R Z7403 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3538⟩,⟨⟨Z568,Z5276,Z568,Z568⟩,⟨(R u93 Z1583 93),Z6270,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R Z7587 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩,⟨⟨(R Z932 u84 84),Z5544,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1826 44),(R Z6456 u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u120 Z2773 120),Z4402⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R (R Z5759 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2136,(R (R Z6787 u16 16) u80 80),Z2136,Z2136⟩,Z3263⟩,⟨⟨Z475,(R (R Z5155 u62 62) u126 126),Z475,Z475⟩,⟨(R u29 Z1472 29),Z6080,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3593⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5432,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6316 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z7659 u88 88) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3848⟩,⟨⟨(R u20 Z994 20),(R Z5589 u91 91),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1856,(R Z6486 u88 88),Z1856,Z1856⟩,(R u120 Z2869 120),Z4516⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25803 ok25803)
