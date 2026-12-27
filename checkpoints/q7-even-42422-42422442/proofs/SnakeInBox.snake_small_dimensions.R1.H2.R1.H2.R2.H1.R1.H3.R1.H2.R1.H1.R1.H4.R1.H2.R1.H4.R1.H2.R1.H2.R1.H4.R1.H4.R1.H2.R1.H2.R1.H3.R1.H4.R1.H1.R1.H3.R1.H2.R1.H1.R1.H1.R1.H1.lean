import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36289 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359031) (lf 127556637229126) (lf 90119)) (node (lf 57727649128485) (lf 7527046293573482151976) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 10403102742) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 101164599607310) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 9298167914032467279916) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854716114) (lf 127555698122856) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144046262788374702) (lf 127553281785876) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437260579116744491030) (lf 116561655005256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 666607517010395144) (lf 761931) (lf 761931)) (node (lf 7986667575) (lf 747687701318516772) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546511) (lf 94568469331996) (lf 10671546511) (lf 10671546511)) (node (lf 1135011022027194524) (lf 101165472743432) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101321433) (lf 828744804203675660) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 1044926379995037734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 7379517376979811090472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129757137707148) (lf 11007123492) (lf 129757137707148) (lf 129757137707148)) (node (lf 16040943819) (lf 129751902421006) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3506557) (lf 10537246859) (lf 10537246859)) (node (lf 11216124826914795126824) (lf 131953073193006) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215052822) (lf 16846323828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 9003074038853966594068) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838725143) (lf 1335374) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 16107044942) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 747672308155727880) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 891813892295540772) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 698139315498287116) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1098955282677366796) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 14496235568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1071984262045827152) (lf 1543577607)) (node (lf 59926672416781) (lf 9371846801737359360040) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 1130512369261789222) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 675621313334919188) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879698046982) (lf 107212853329948) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 138004279394384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395719213236274) (lf 101165136478230) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026205551422750854) (lf 16912769148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 139654083887216) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 1098953083654111240) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 9076689887159191650340) (lf 2056435) (lf 2056435))) (node (node (lf 8412526037914533249156) (lf 7379481342685233922078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 747682759824424974) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 972854491232206860) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1062977062656868400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 112161729380396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 16844980272) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 972858889278455828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9530605704) (lf 1080971124227833896) (lf 9530605704) (lf 9530605704)) (node (lf 101716973625493) (lf 116560447045686) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 1108013062084804712) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 1107986673470193686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 138551552344142) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 9298167936022699835476) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 135249057988616) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678942) (lf 12349390886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 747682760227078164) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 8781325797102559870990) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 1107994372333289542) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 135253218738246) (lf 1204357)) (node (lf 92919941079177) (lf 6715398561528040243240) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625501773) (lf 85222218137622) (lf 59929625501773) (lf 59929625501773)) (node (lf 1080992019110461640) (lf 972855590743572494) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 13288824902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 7969885233938512265236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 1135006073083625524) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 138551887888456) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 828744803935240200) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 7969741127546529169444) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302685) (lf 98966515908636) (lf 1302685) (lf 1302685)) (node (lf 8523341879) (lf 85221278613512) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 828752500785184780) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 8781623047872106397734) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 134156257230956) (lf 2483101701)) (node (lf 11745468587) (lf 116559507521576) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806735) (lf 1044925283906158628) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 7969885230639977381902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 7896125293534955274286) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 138001997496390) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584161841) (lf 828752501456273430) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 747672310303211528) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986815065) (lf 1071957877390688292) (lf 7986815065) (lf 7986815065))) (node (node (lf 88255274414891845003001860) (lf 7822320292945868685340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 85221546786828) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 101164465651724) (lf 1925283) (lf 1925283)) (node (lf 3326223) (lf 16509747248) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 9076870059731589120088) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 9298113868637915480104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632502292552) (lf 1130531060959739942) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823917) (lf 738671705970737172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480971) (lf 1080971123422527516) (lf 10671480971) (lf 10671480971)) (node (lf 11363464594523139899412) (lf 138550545711156) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1777753) (lf 130852286480464) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 972859988790083606) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972860937) (lf 17046683715) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 1144024264971239496) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 972878683709308936) (lf 14832804045) (lf 14832804045)) (node (lf 8389501021) (lf 9076770951952484466724) (lf 8389501021) (lf 8389501021))) (node (node (lf 30239724199943) (lf 9371729702649489375262) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 10403037198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 5534689832924518449166) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1507408) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 123156845821996) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972369429) (lf 129752774836272) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856700463) (lf 1098959680723877908) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 138550679928886) (lf 134702322458773) (lf 134702322458773)) (node (lf 794713) (lf 1108016360619688046) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 127553416003606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606868) (lf 1080980471888609364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 8855446079352376918102) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1044909887320621064) (lf 6375989279) (lf 6375989279)) (node (lf 9408965512754617893054) (lf 1044936279760633894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707362447522) (lf 7896125284738862252062) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906183) (lf 16845537300) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 90169483231246) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 130854232637520) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 15972810832) (lf 1204359)) (node (lf 128104447402121) (lf 783718699374067752) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 1071941933532561430) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992019110232232) (lf 101164599869454) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 8264961095818015064110) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 1062930883168305172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 954863182198366262) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 117661435084876) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 8781325793804024987656) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 101166076002340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033680028) (lf 9297969746852769595420) (lf 15033680028) (lf 15033680028)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 118759604551728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 1071965570347958342) (lf 9463472261)) (node (lf 15772016811) (lf 138549740404776) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 1107975678689460260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 8781623034677966864398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758734477) (lf 783715955829489692) (lf 13758734477) (lf 13758734477)) (node (lf 7717969971) (lf 8265096203806836424750) (lf 7717969971) (lf 7717969971)) (node (lf 119311441649815) (lf 1071965573368102982) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 8560027923010472411158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857256) (lf 123159664394326) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 101164196954120) (lf 8389402717) (lf 8389402717)) (node (lf 860249) (lf 127554355527716) (lf 860249) (lf 860249))) (node (node (lf 125905692598437) (lf 8855392004271011168284) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834057990151) (lf 891797947766325260) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 9395896332) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1062958370958917680) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 747678905225494548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 918841536971112478) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 963869282075787316) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 138005219033168) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 1107967979624464406) (lf 2007157) (lf 2007157))) (node (node (lf 153937533632520) (lf 1080973874818842696) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564851) (lf 8265105227498765598796) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1098979473275912200) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703804) (lf 101166210220070) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811120682653817520134) (lf 819741998834958366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 85221681266702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 81373390077966) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 15973417070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7527172396562072010796) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486623764) (lf 135250333057072) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192090799) (lf 972878684514615316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 963870381587415094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 6124958618387998687240) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 972859988790345750) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8117414155484147122316) (lf 1144046259834699888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 10402881584) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 78074720927756) (lf 15101321375) (lf 15101321375)) (node (lf 1040497) (lf 11140726822) (lf 1040497) (lf 1040497))) (node (node (lf 1384489) (lf 8265105202209998159902) (lf 1384489) (lf 1384489)) (node (lf 127557845983430) (lf 1044920335634071572) (lf 127557845983430) (lf 127557845983430)) (node (lf 1908841) (lf 9076536752677232869390) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 1071975470918910040) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 129756868477016) (lf 1335435)) (node (lf 128105521160329) (lf 7379508369780556333096) (lf 128105521160329) (lf 128105521160329)) (node (lf 120960038027404) (lf 1130494776941264932) (lf 120960038027404) (lf 120960038027404)) (node (lf 109412288176133265261412394) (lf 108861181181966) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42333143932933) (lf 3375485) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189365801) (lf 11677581358) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 15838961772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856716849) (lf 8781623037976501747732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 13423370312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 139651667968076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 7305649318299359805448) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1044925280483147812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368227) (lf 112160655638556) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1130537656016338952) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9395634188) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 134152767569968) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 1071975465952673872) (lf 11074117765)) (node (lf 24741897609229) (lf 7822320299542938452008) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 138001058676774) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 6124994653782087483412) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7527046286980775231620) (lf 10469531676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 9371909855430677545006) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1130538759688732742) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175186156) (lf 91269531746326) (lf 16175186156) (lf 16175186156))) (node (node (lf 963857191810515078) (lf 15033983072) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 131956428636256) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 972852292208689160) (lf 6241820701) (lf 6241820701)) (node (lf 1007731) (lf 7969885242734605287460) (lf 1007731) (lf 1007731))) (node (node (lf 125906229502117) (lf 92369580261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 1071941932861472780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 134149814779916) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 130849266335792) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 2056240) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 9076545763175022510100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722761) (lf 11274838056) (lf 9597722761) (lf 9597722761)) (node (lf 134702322573461) (lf 9298167918430513791028) (lf 134702322573461) (lf 134702322573461)) (node (lf 729175) (lf 1108004263508508699) (lf 729175) (lf 729175)) (node (lf 8389566517) (lf 972878684648833046) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286299) (lf 116553870327875) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 1080981565829988430) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 127552476479496) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 972868784883105830) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 112160789856286) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1062934733740933134) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 675618012652552206) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 972886383511928902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169894) (lf 8855355984270085161004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470319253) (lf 12348686363) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773485231) (lf 1098979474081218580) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946329093) (lf 918829992434565166) (lf 1946329093) (lf 1946329093)) (node (lf 30239992635415) (lf 8855446061760190873654) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 8559928836122088685576) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1107967979624726550) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 92369446043676) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 747682759421771784) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446814) (lf 666609716033650700) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 925793) (lf 135251071254566) (lf 925793) (lf 925793))) (node (node (lf 26940786663433) (lf 9372026940224896368670) (lf 26940786663433) (lf 26940786663433)) (node (lf 127557845983368) (lf 738675561106538518) (lf 127557845983368) (lf 127557845983368)) (node (lf 108807456308923179341512744) (lf 747675608838094862) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 1108013064030961768) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 774711500119310376) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 16845553686) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 9529851918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 9298239971626505338924) (lf 131403384971407) (lf 131403384971407)) (node (lf 990910679573217428) (lf 130854233006190) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144046262788341934) (lf 129752305074196) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 117661166649416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 8707529810309797806088) (lf 1007709) (lf 1007709)) (node (lf 65428660084791) (lf 828753601907441700) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12819095703) (lf 7527046286976412385308) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 82472767504396) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 1071947978161913894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3457353) (lf 130857453863016) (lf 1089541)) (node (lf 1044936279962452104) (lf 109962437656616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523139655) (lf 891802896575283236) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3539325) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862660497452) (lf 138550143057966) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511432038389123694614) (lf 16510050422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584194609) (lf 9076897043945958047764) (lf 7584194609) (lf 7584194609))) (node (node (lf 5838921751) (lf 639043) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 16912449614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 828753600028393480) (lf 1728667) (lf 1728667)) (node (lf 7986913369) (lf 972878685588357156) (lf 7986913369) (lf 7986913369))) (node (node (lf 88253503491431971867082756) (lf 131951865233436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 698140415009931276) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1107962482066325516) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 15570108464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 1099005860212703312) (lf 2617319431)) (node (lf 59926403915789) (lf 9298077839840896450600) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 91269867634726) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 8559964871516177481748) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593097067773902854) (lf 954852741669879836) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 129752774836304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 10066722838) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 16912449603) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 139654889193596) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 12349145096) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 8560262117887677497380) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 7527055295275178770462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 85221681004558) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 1062926485121794060) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1071984262045827120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 11543363628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 118757658394672) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 1044916484390125588) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 117659958689846) (lf 134702591025317) (lf 134702591025317)) (node (lf 729173) (lf 1071986464089030764) (lf 729173) (lf 729173)) (node (lf 139104664576181) (lf 108861718052886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537050976269) (lf 139646433083459) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056347) (lf 9371954912317672259668) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 891787498379329544) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 891813892429758502) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875364007) (lf 131951999451166) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321030) (lf 85222083657748) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577847527) (lf 6125057700878335901710) (lf 16577847527) (lf 16577847527)) (node (lf 3391789) (lf 118759604551760) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 14496235600) (lf 1335429)) (node (lf 128104447402149) (lf 95668786282536) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132727140365) (lf 137998776270870) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461608) (lf 1044913185855242254) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 100067235512366) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269854716052) (lf 16845946950) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856946257) (lf 9002902902068126203924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 139651399532616) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 82472499068936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 8560036937906308562980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15100797085) (lf 7379508363183486566428) (lf 15100797085) (lf 15100797085)) (node (lf 4228243487) (lf 137997836746760) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 90169349013516) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 1507376) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 972886377069412422) (lf 1409392645)) (node (lf 11611234443) (lf 117659019165736) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 1130531060825522212) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 972855590743834638) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 3691421747) (lf 954858784151945262) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1044943975603830854) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129454063665) (lf 90170020102166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (node (lf 958569) (lf 108862657576996) (lf 958569) (lf 958569))) (node (node (lf 88255274414894044026257412) (lf 7822338307344378200092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 101165472776204) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 972878683977744396) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 108857020432432) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 8781713156148537688168) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 9298239969427482083368) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226540220488) (lf 1062940781927301158) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091597) (lf 90169885884436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222795) (lf 10940039198) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950764785700) (lf 139650057355316) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106603593) (lf 138004682096720) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880243) (lf 1044917583901753366) (lf 16577880243) (lf 16577880243))) (node (node (lf 153933104447496) (lf 17047249022) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548459) (lf 8265096218100487585864) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1044936277747367944) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 8781695104366632828964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628540203047) (lf 98966650126366) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 16845488142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 6051198666989325418510) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 14497022040) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751537159) (lf 3309923) (lf 2751537159) (lf 2751537159)) (node (lf 26941189316623) (lf 131952938975276) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262711230546) (lf 130852286480432) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826438094895) (lf 12349243412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161191059) (lf 11543273516) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 139650191573046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729161) (lf 1130538762775740532) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 129752439291926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606860) (lf 1135023665269669972) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 9298167937122211463254) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1062924286098538504) (lf 8523603999) (lf 8523603999)) (node (lf 1040509) (lf 1071957877524906022) (lf 1040509) (lf 1040509))) (node (node (lf 8486285992611741450374) (lf 963857187447881758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 891797948303196180) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 7305649321597894688782) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 134152767570000) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 16375513168) (lf 1335431)) (node (lf 101716168319113) (lf 7895990182247599030312) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 1098963531296833558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 972878684111962126) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 9371765740242601426990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 16846094424) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913457) (lf 1098959680724140052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810733704834072708) (lf 13422362659) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 738665108900970504) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 11006246948) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1130531058946473992) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 127555697705008) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 1098987168514834502) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 139649252048936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 91269867372582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 9002983963562884136974) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049477) (lf 810737553593761820) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 8855392014166615818286) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1130534361642156102) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 9076536757075279380502) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782210711) (lf 15033172003) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416630964) (lf 131955757547606) (lf 12416630964) (lf 12416630964)) (node (lf 6510321693) (lf 9127198728) (lf 6510321693) (lf 6510321693)) (node (lf 1693418338862825560) (lf 129753378816036) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 99517145063557) (lf 9298113862040845713436) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 85221547048972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 118756651761676) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 118753162035248) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 7527055302971760164908) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1107976778201088038) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 91269397528596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 1080971123556745246) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 7896161325630509187124) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 1130533263338471512) (lf 6510288983) (lf 6510288983)) (node (lf 7852679253) (lf 12349259798) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269787) (lf 112163272900684) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 9298167931624653324364) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 108860778528776) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 11140464678) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811120685952352403462) (lf 8264961087021922041886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 137998239399950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 9002677718788222386190) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 16376070260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 11342520455) (lf 11342520455)) (node (lf 34637770711055) (lf 918828887218683948) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262711230484) (lf 1507483) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203907735783) (lf 1044936278552674324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1008906378532208694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 639585917098639368) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 1044917583902015510) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 698140414741495816) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 8559928838321111941132) (lf 17114587351) (lf 17114587351)) (node (lf 1040481) (lf 118758396592166) (lf 1040481) (lf 1040481))) (node (node (lf 26940786663461) (lf 8855401012569777553438) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303624) (lf 1130531059751780372) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584161865) (lf 747675606690611214) (lf 7584161865) (lf 7584161865)) (node (lf 3178801) (lf 1098997068683182168) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3293511) (lf 130856380121176) (lf 1597579)) (node (lf 828755251310133384) (lf 7527082322370501181480) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129756131049612) (lf 90170355744804) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040960235) (lf 9530114062) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688749) (lf 116559910174766) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366625961301253300994070) (lf 16846258284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194665) (lf 9002983966861419020308) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087519248516) (lf 13691543628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418983) (lf 14227767374) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 8560027915313891016712) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1071946878650023972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 10469621788) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 1107970729612066824) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 891789696731316236) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 135252279214128) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 1098997064119550032) (lf 11074183301)) (node (lf 59926403964941) (lf 7896107275837910876200) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434573) (lf 11141341222) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 675621311187435540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 118757658394704) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175186152) (lf 7305658333195195957270) (lf 16175186152) (lf 16175186152))) (node (node (lf 963870386419851410) (lf 16107462768) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 138553498501216) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1044909887320358920) (lf 8389369933) (lf 8389369933)) (node (lf 1007723) (lf 8560181053094384680996) (lf 1007723) (lf 1007723))) (node (node (lf 6641602578041397330052) (lf 7379454321087469649950) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1107970729880502284) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 891789697402585100) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1044953867785797680) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 108862053597232) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 101165002260500) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171597) (lf 13087604776) (lf 1171597) (lf 1171597)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 1130538760896692312) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 1062950677196406806) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302683) (lf 116561319460942) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 1144031961552699470) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 129751499767816) (lf 6510338127) (lf 6510338127)) (node (lf 8523800687) (lf 1044926379994775590) (lf 8523800687) (lf 8523800687))) (node (node (lf 100616656707719) (lf 10603839518) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333810761) (lf 1071941932995690510) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 828744804337893390) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 1044943977549987910) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122169870) (lf 963864884029276204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007239381) (lf 12349300816) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 108861583835156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007381) (lf 95668451000366) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258023) (lf 9371954895824997842998) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866671304) (lf 828743704423596040) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986896951) (lf 9002983967960930648086) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777399830) (lf 7379454319987958022172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 891803991053746214) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128487) (lf 6420241649148895789096) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 747682760361295894) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 7969741115451901263886) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 1099009163311087726) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 130855172161606) (lf 1106053)) (node (lf 57727649128457) (lf 8855211866882985787432) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053954476615417994) (lf 891797948437413910) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108474212521) (lf 891790796242944014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 9372026947921477763116) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 138004682702958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 130851816718356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 954862087988478004) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 123158724870216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778323) (lf 8781316786604770230280) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579351) (lf 95667980976156) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 16845438984) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 7969669056758351577100) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 1107976775717748774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3391821) (lf 134155988795496) (lf 872488965)) (node (lf 1400875) (lf 112161460944936) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 1130512369127571492) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 135249460641806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 1369155862660497448) (lf 139649654702126) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 119311441748167) (lf 16846340214) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722499121) (lf 6125057705276382412822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 30238650327059) (lf 1597518) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 17046683726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 91268592222216) (lf 2056395) (lf 2056395)) (node (lf 974953) (lf 1044936279626416164) (lf 974953) (lf 974953))) (node (node (lf 88255274414894044227608610) (lf 138548935098396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 12349177868) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 15838576688) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 1071986461069115472) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 9371864816135868874792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 972868789379727398) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 8781325800401094754324) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593105863866925062) (lf 954848888547205148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987412517) (lf 123157382692916) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 129750627352656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 891795194289455126) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877333) (lf 16913031292) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 918844280381472840) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 891813890416492552) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 8707836070477622345764) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 783713201815928862) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 101165472792590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1107962482066587660) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1099008059235991600) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 116559775957036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 127553751547952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574799) (lf 1062930883168043028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 1144021519011135528) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 123157516910646) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 1130537662727225452) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 10066984982) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478020865789331144716) (lf 139651063988302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 9298239993616737894484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 8781541966586139164680) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 101166210482214) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127005338427527) (lf 138549069316126) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101460473106039095304) (lf 101165472841748) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 738668407435853838) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 127555697705040) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 15570108496) (lf 1597573)) (node (lf 101716168335497) (lf 7379481348182792060968) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 1044920335768289302) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 12349194254) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 7379517380278345973806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1269840) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 972858889278717972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 13690847308) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 7305586267904576503816) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 8707610890496253411364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1843359) (lf 7527082315773431414812) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 972862740790706184) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 7305649320498383061004) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 108863999754288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 1044943972181082182) (lf 2483134469)) (node (lf 15772000427) (lf 123156577386536) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 1062939682415673380) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 1071934784022380558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11611119757) (lf 3473791) (lf 11611119757) (lf 11611119757)) (node (lf 3557187603) (lf 963865983540903982) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881943) (lf 1130531063107223622) (lf 122610110881943) (lf 122610110881943)) (node (lf 7583965233) (lf 7305649325995941199894) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 14362632278) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8707610875103090622472) (lf 6510321749) (lf 6510321749)) (node (lf 958553) (lf 11006509092) (lf 958553) (lf 958553))) (node (node (lf 99517413531813) (lf 1080949679992717340) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 10403020812) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 1062950676525318156) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 972886377069330480) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 9372026945722454507560) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078771788) (lf 1071947981182058534) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091565) (lf 7305649324896429572116) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 10603749406) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950764785684) (lf 7822320306140008218676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5973401685) (lf 138005084799056) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 1071939182068629526) (lf 16309182643) (lf 16309182643))) (node (node (lf 153937533648916) (lf 918844288233209928) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548443) (lf 8265105225299742343240) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1062950676256882696) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 9076843009546522525732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88858040197222780681601030) (lf 100066161770526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 891797947900542990) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 666610813397794830) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 15570763880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899020805) (lf 3342691) (lf 4899020805) (lf 4899020805)) (node (lf 61026184060967) (lf 138550008840236) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544200349672429731860) (lf 134150821412912) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 110620845065368920025317422) (lf 891813891221798932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7896125297933001785398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 76974940848136) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 130851950936086) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663780156267462668) (lf 1144030862041055299) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 9371954913417183887446) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 8781623031379431981064) (lf 15101321431) (lf 15101321431)) (node (lf 8523849841) (lf 1098979475289178150) (lf 8523849841) (lf 8523849841))) (node (node (lf 8486322021408760414342) (lf 1080950779504345118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 85222083919892) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 7969732108252646506510) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 1044953873154637912) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 16509747280) (lf 1597575)) (node (lf 128105521160357) (lf 8264925063722461151272) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 1107970730551590934) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 1071957875914293262) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 109962840309806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 15570526312) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211025) (lf 1107966880113098772) (lf 7584211025) (lf 7584211025))) (node (node (lf 954848892909928580) (lf 13423108168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 131955086458956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 828752500516749320) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 891802890870849572) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 319523) (lf 7822239228152575868956) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 1071941932593037320) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 8560036924712169029644) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 129754720993328) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 8781623065464292442182) (lf 11074084997)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 137999849750566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 8781695092272004923406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 819740898585133084) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 8265105211006091182126) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1098987171132375110) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 747680004737122326) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782145159) (lf 15033720928) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416630952) (lf 138552827412566) (lf 12416630952) (lf 12416630952)) (node (lf 6241820749) (lf 891787497708060680) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 130852890460196) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 9371900838335818137628) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1044920335097200652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 127552744914956) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 127550328799280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 783720898397323308) (lf 103915460010125) (lf 103915460010125)) (node (lf 7718215763) (lf 12349300784) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 747678907372978196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 783718705078321192) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 1071975468972752984) (lf 5973401673) (lf 5973401673)) (node (lf 8389566565) (lf 891813891356016662) (lf 8389566565) (lf 8389566565))) (node (node (lf 237595) (lf 954875284275494988) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 1080980466318344270) (lf 1564827) (lf 1564827)) (node (lf 9298167940976408625308) (lf 9127460872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548160517701820) (lf 891803990382477350) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100617059377319) (lf 8855256897381701435422) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 972862741193359374) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 6051207674188580175886) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 16510287990) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 7822338316140471222316) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 2056376) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192058031) (lf 1062950677062189076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946329107) (lf 11677491246) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424645268) (lf 8265105215404137693238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 828740405888663560) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1062931982679932950) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 34636696838159) (lf 9297870667660967264284) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 738675560167014408) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 666609713886167052) (lf 14967038111) (lf 14967038111)) (node (lf 1024113) (lf 127554489745446) (lf 1024113) (lf 1024113))) (node (node (lf 22542605918217) (lf 9371909846634584522782) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556839325832) (lf 1071941933398343700) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584161833) (lf 828753600431046670) (lf 7584161833) (lf 7584161833)) (node (lf 3211569) (lf 1108004267937939544) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 134154915053656) (lf 1335443)) (node (lf 1044936279962468516) (lf 7822230227550390878248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472097464460) (lf 137999715532836) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 118756785979406) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695688745) (lf 117659421818926) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 15973179502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 9003056024455457079316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 14362001486) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 1098968476816900132) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1466531) (lf 116558702215196) (lf 1466531) (lf 1466531)) (node (lf 1144019320927797406) (lf 1130538755527983112) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925351) (lf 76971183046668) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 13288128560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1108004263508508752) (lf 1105927)) (node (lf 26941055082509) (lf 8855337967672552390696) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 16845684774) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 828744804740546580) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794823) (lf 918841536836894748) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308920467) (lf 112162266251316) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 138003205521488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175169768) (lf 747680006884605974) (lf 16175169768) (lf 16175169768))) (node (node (lf 963870385950048390) (lf 16107044931) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 139653010145376) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 1062924286098276360) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 8707755005684329529380) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113757855906) (lf 94568603549726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 698140415144149006) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 1062968266563715120) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 100067101294636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 138001997414448) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 9932505108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171593) (lf 900827139132686376) (lf 1171593) (lf 1171593)) (node (lf 103916265447573) (lf 112162400469046) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 1062977065811017832) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 1071957876451164182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 117653516173379) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 1135030259721961550) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 130851011411976) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 1071947978161651750) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875314855) (lf 116558836432926) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 1130534357884059662) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 82472901722126) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 1062958376059502662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490266249) (lf 3244399) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943849737030778894) (lf 8855401020266358947884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237781) (lf 12349038672) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 9932767252) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704491029) (lf 107214061289518) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258007) (lf 112163608428616) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 81372987424776) (lf 778333) (lf 778333)) (node (lf 8523800663) (lf 9076770944255903072278) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399822) (lf 7527028272577902870556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 85221278351368) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 6051207673089068548108) (lf 6510288977) (lf 6510288977)) (node (lf 3187075) (lf 8560181054193896308774) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 85222217875478) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 8560036925811680657422) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 13288210502) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1138821) (lf 3359035) (lf 134153707094086) (lf 1138821)) (node (lf 101716168335525) (lf 9297933724652820332584) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 78070694674446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 9372080991117006307372) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098997070630109332) (lf 135252279517302) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 963869282075697204) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 131954818023496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007711) (lf 6124994647185017716744) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 7305658340891777351716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140077751713934) (lf 783712102304301084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 738667307924226060) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8560262118987189125158) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 135255500439656) (lf 1409359877)) (node (lf 3154485291) (lf 11274928168) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 972867689868099620) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 891790796914212878) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 1369155862660481064) (lf 7896107279136445759534) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 135804250415315) (lf 108862053679174) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584161873) (lf 738672805482364950) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832447049751) (lf 14228414548) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 7305658325498614562824) (lf 1663131) (lf 1663131)) (node (lf 974937) (lf 1062950678135930916) (lf 974937) (lf 974937))) (node (node (lf 88255274378863047984037892) (lf 139648446742556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 891813890684928012) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 15972810800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 8781695132953935151192) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 963862685006020648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 1044926383417786406) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 6125057704176870785044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593105864873598982) (lf 963856087936163868) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 138004547862608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 82468741185558) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877321) (lf 17046986878) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 963880277192065096) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 101164197216264) (lf 15101304989) (lf 15101304989)) (node (lf 8389566573) (lf 8781623046772594769956) (lf 8389566573) (lf 8389566573))) (node (node (lf 30239724216359) (lf 8855220868584682405918) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 138001058480142) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 8707836057283482812428) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 13289062470) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 138004279394352) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 1071938082557001748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 131953610063926) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 1130537662861443182) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 118757322850326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164980977407000588) (lf 963886874261880899) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 972852292208951304) (lf 8523604047) (lf 8523604047)) (node (lf 1148555359906676926) (lf 972878685722574886) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6715398561535624495238) (lf 139648580960286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535098123534344) (lf 10403086356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911015) (lf 828752500919402510) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 129754720993360) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 15838576720) (lf 1138823)) (node (lf 128105521160359) (lf 7527055300772736909352) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 1130531059885998102) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1049465172316979368) (lf 891813890819145742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 819750794927980590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 2056272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1044916484390387732) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136348821) (lf 100060793167926) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 675614716265152520) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 9002758795676143108132) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1843357) (lf 7896017197248293535772) (lf 1843357) (lf 1843357)) (node (lf 8523341855) (lf 1130522262853320712) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 7969732107153134878732) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 12348686384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 1062958370958999622) (lf 2483200005)) (node (lf 11745452171) (lf 131952670539816) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 1071946881670430756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 8560262105793049591822) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758603405) (lf 3506559) (lf 13758603405) (lf 13758603405)) (node (lf 3691405331) (lf 1080959575597367342) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415303) (lf 1062958374113345606) (lf 135804250415303) (lf 135804250415303)) (node (lf 111225344864161882050265136) (lf 7969732112650693017622) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 139652204838996) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 9002758780282980319240) (lf 6510321741) (lf 6510321741)) (node (lf 7852597337) (lf 118758262374436) (lf 7852597337) (lf 7852597337))) (node (node (lf 95119098552453) (lf 7896161312436369653788) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435608825863) (lf 16845471756) (lf 43435608825863) (lf 43435608825863)) (node (lf 8929278100447367282850) (lf 108861046964236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1044943972181000240) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 9372080988917983051816) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771784) (lf 1098969578946330662) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057627309) (lf 8707601874500905631764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 13087522846) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950764670996) (lf 7822338320538517733428) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973401685) (lf 135250333057104) (lf 5973401685) (lf 5973401685)) (node (lf 9224480056519836713138) (lf 1098960780235505686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533648904) (lf 109964249645128) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056381) (lf 1080976068271784012) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1071957875511640072) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 9076870031144286797860) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811084653856798556166) (lf 7527091324072197799966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1130512367651176462) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 828743704826249230) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 15839199340) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282953) (lf 3178857) (lf 4899282953) (lf 4899282953)) (node (lf 61026184060943) (lf 139649520484396) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 138005084799024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735787) (lf 101165002522644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8265060179407863906358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 6051171642093026263048) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 135249997512726) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537312397) (lf 1080981571400237142) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 9372026971011221946454) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 9076770936559321677832) (lf 17114603743) (lf 17114603743)) (node (lf 8523849825) (lf 108862791794726) (lf 8523849825) (lf 8523849825))) (node (node (lf 8486322024707295297670) (lf 1144001175227056158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 972858891627593748) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8560027918612425900046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 1062968271664152664) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 127557845188696) (lf 1204363)) (node (lf 128104447385737) (lf 9371729708147047514152) (lf 128104447385737) (lf 128104447385737)) (node (lf 129757137707210) (lf 747687708499165220) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449976939) (lf 1098979473678565390) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 16846225512) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584210993) (lf 8707836061681529323540) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519248530) (lf 13422362691) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 138552156323916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 90169080578056) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 972867685371478052) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 109961632350236) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1130534357481406472) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 101164465389580) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 130854232637488) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 1062968266563715152) (lf 10000375941)) (node (lf 26941055131685) (lf 900812289685913640) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 101166211096614) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 6051207677487115059220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 10940022812) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 8855401021365870575662) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 1107994370387132486) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990184) (lf 828753600967917590) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819742003734659206) (lf 15033172035) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416614568) (lf 139652339056726) (lf 12416614568) (lf 12416614568)) (node (lf 8389369941) (lf 74772159791112) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 135250937036836) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 6420223629252828135454) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1062934733606715404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 129749620490288) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 102158438002440724053245970) (lf 1269808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167116) (lf 9002758786880050085908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206178758790) (lf 11275624488) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 9298113875234985246772) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1130537661385048152) (lf 5973401673) (lf 5973401673)) (node (lf 8389566549) (lf 101165136740374) (lf 8389566549) (lf 8389566549))) (node (node (lf 253979) (lf 963882483530252364) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 1008923970718318670) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 118756383326216) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 91264834207782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96218610196615) (lf 109961766567966) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964745) (lf 1044920335231418382) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 6124994650483552600078) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 108863999836230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520453) (lf 3391851) (lf 11342520453) (lf 11342520453)) (node (lf 91276186993368266130636814) (lf 7896125292435443646508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307530389) (lf 108864000450630) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735727) (lf 1071957876316946452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509587) (lf 13087653934) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 119311374647496) (lf 78074452492296) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1071939182068891670) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551816850382935736334) (lf 6641584557038233780252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 1130493675550572552) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 81373255860236) (lf 17114587295) (lf 17114587295)) (node (lf 1024097) (lf 129753513033766) (lf 1024097) (lf 1024097))) (node (node (lf 57727112241189) (lf 9371954882630858309662) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258696) (lf 1130534358286712852) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047028777) (lf 91268994875406) (lf 7047028777) (lf 7047028777)) (node (lf 3244337) (lf 1071984267011932264) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 135254426697816) (lf 1597587)) (node (lf 1044928033423917192) (lf 9297969753449839362088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 101166076878884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 127552879132686) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695672361) (lf 123156980039726) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 16846274670) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722695729) (lf 9076843000750429503508) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 13691805772) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 15033172046) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 9002749773083725561864) (lf 1728715) (lf 1728715)) (node (lf 974965) (lf 12349374500) (lf 974965) (lf 974965))) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 698136016963354636) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 972854491231944716) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 655408) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1062977062656868432) (lf 1006706695)) (node (lf 59926672416805) (lf 9298059825442386935848) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 891803996086911014) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 82473304375316) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 85767142006812) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 12080234548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 127553751547984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 8781397859094644441110) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 16107724912) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 138554572243056) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1071931485487235080) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 9002902910864219226148) (lf 2089211) (lf 2089211))) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 738675560569667598) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 8707754992490189996044) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1071975465952673840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 109962706092076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 10402529328) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 81369229557780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155209) (lf 918841537642201128) (lf 1155209) (lf 1155209)) (node (lf 134702859493557) (lf 12214452278) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288981) (lf 1071984265065775208) (lf 6510288981) (lf 6510288981)) (node (lf 112434676543674628493180980) (lf 1098979474215436310) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269899) (lf 131954482479182) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1144046255204073550) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 134149546344456) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 1098969576328527910) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127004935774343) (lf 117658348077086) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 698140415546802196) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 675618014800035854) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 1071965575314260038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 16845832272) (lf 134704738771093) (lf 134704738771093)) (node (lf 1080995317913796782) (lf 118757188632596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704687637) (lf 12080930868) (lf 5704687637) (lf 5704687637)) (node (lf 65424633159703) (lf 13422411848) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 7305577260705321746440) (lf 761939) (lf 761939)) (node (lf 8523800631) (lf 8707908120375079010326) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 7822176177757792567324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 137997836484616) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517712) (lf 675616913140924428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 972868784883367974) (lf 3195139) (lf 3195139))) (node (node (lf 26940786647049) (lf 7379472340983537303592) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 101165137092630) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 8781397854696597929998) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506485) (lf 118760544075846) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p36289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7be0308199064207ba840c199210146ee2a08584a2a306548a8484b8932142c425889310a9420618a9080a2c3173c8b051b980be42428b1d163107d45ce2f59172a36f21cc3ccc85d0f3201c28dac065211d21d63cd88750bf14506031914088ef11dc29451b3874a018c25d83c890f3225c43c47a3912a1e8a43ec88d10f918e63a38638a3631f5c15042a5832a0a928d7c03300fd220e3ef8811110546b60c08138900f229c4038344a3570f3403f5161832a07e48b051a980e217641cf879b0f32204442e881d0fba0edc0919164a34f1b0c38a51a5885a46648d051a38b7a186c358865aa343174421683b4a33f169433f43c7874a177c1f683c6a33b066484050c9a2860312245c1992191121e243850f0915466e1da9199818a465e3d38818a32b165433f51938bba182a881c35905190a960e782a50faf440c3eb519186960a328c7c4b3231b0c6409d518b85ca0cda8c4c31906690b4e16e82d306c9461e3ad826d142d45062ef83a5228146162c1847d09f545061f49140a30716842d18020a3030e7c17f914b22ca45668ac881aa2ff1b1c1b2431f86360c7c1b2517d8d6245c28bdc19903d945e600b80b8a2ef186c32d517584da19b28b9c31703d945c630d867ea2df1ac42ed867ea2db1ac4852516b8d6219fa8b4c7b70f85459e1188364a2cb06542ec81d0a1a317848685163913a21842bf516184d6073a8afc1d50d0145760b7803721d1456e1cf85d5091e0eda8acc85d0fb9455e28c8416a2ab169434244ad895a12a42945153a1f221ba8a8c26d039d13162d286ee8987130c28b84c4a137019484d514f88b213028a6c2ff2275452e2ea8497076d06160c29128a29321743cc432b80aa01fa194c32906a20caa8a3c5bf0c1d44ee0ca913aa28b065413581cf0182450e3ed87a7911a1e9a8a0c4b1079144fe0048005026d44f60028138a277173c02681d087870e941e1513980be0f1a17ac1b302220bc617a834905e142060329080a26f12bc1e1513595920dc452b413f8a2614341ca8764827704fc008813a8def065c01c81ba8de7039c08946618dee165c379465d8cc2165432e47e5910e1f92899c6d90db62cb2898c22704f544be1908319043944b636186f0861b0c4c1868364a2570e44191512981ce04e243ac81110e90b6616c8112834f064c0168243034d449e0738118a24b043c177471d8c36197a38cc7190b3e1c72344cfb71f721a247da4891868a224444c5123833207be2f581ee900b224c40251218dfa2bea88fc319097d447622d86cea237066c1158020902b011440a5119802616ba88bc5d9076b0e7c1da488b873e01441db487f90fe222a88ac2b306c9444e0cc85e70b5d44463418792a21f03bc2548464a1ff0f4c87f510d841a179c02b81eaa21701c43e7c7cf112e1e523fbc88d0fed44262fc81cf220f1a0c4375103912a1fca87fd0ff220601c2882d0f9106920561cf83b500e22054881c8950f2521064498840a20316bc3a086c90a5143fe1cf81950fae20540e88701076d43f62ed860a9123229c40347898f12224287dc02d1aed43e644a8814a1ef14542938418a1eb064c0d350f3851a19fa878c4c709ed43be2ed8608a1db1d043628528a1d71bac3a950e981ce04523b3c57707361d9a873c5490831439639f85730e221d92871c763062e0a52870c157070e047c0bd50df82ae0e2c05f817ca1bb1b9c37085aea1b7127486cd07d0f891d562a7875482371cf43a987550d86170c2d74117822e002408d4781832e00d42e382e3042607023bfc0030f021dfa86bc62108090f2e03183ca8f5f224c3d743cb874a12ec2f483caa1ab0e643b450d38b82082c30650d183320c5410781eca19f16dc0d350cd872a1d8a865c47f09e943262f081eca18f16fc30550c585760d92861c2b30649430600b8138a17f039c09e47698e7e1da285ec4590a5142ee114825aa1732f745ed8528a16f21c485ac8970f9d42ce361871aa163177c85650af80760ba408c408f82be023a1e2c3a5078942b61d283c6a14317942f6828ea1370e9485047c1a1361f02855c43121531e2c3e350a78e7e1d9a852c61b0cf9428e39f81ef0bce17ac3b450a18bda0f1a84fc5eb03d942760cc81eea137229c42f5099821a041c010509784520a4a84ac5490905424e2f49091874a0f2a847c3a50bda0f2a846c1990bda07ba3d0c88d0f4120be453882e90f7223443d508b8d861bba844c5430831421e2a2908586f2420e39e8754a10317b40f6507f90be211e453884690631edc430478b8f1620c23f1c89d0fc541f63c4884aa0f71ff444987b88ec71cfc3b150798c36196283bc229051d184e2ee86088c2318442c98612a0eb167c2d2867ca0e7164c2ca867ca0e31e34450506f8bc61c5a442c78b11090a5e1968359052d41b60cd819d06c941ae1148260a0d302ec14b5067880214a23dbc89d0f6d41960d6906386ea096a3fdc89d0ff541861d383a90a51417e266845308dd4176159905b84520dd41b2505982aa14fc0b447918f22211c24e486985560c0a3f8c7cd0d0722543eb46818d021674341478f8f1e1fc23bec77d10d216423f6c8870fd91fa645387e8a0af039c010505588b2121244dc89d1135414e45387c0a0a322bc3e4c8670f91229645388a48f7b0dd412e478d8f1a1ef2827c3ff082d4136312835f0a51) (ReplayFast.packedGroup 6 0xd1c1964003800603123d4c7a90189372e7828f2d1126475c0f891fd04323aa40238f211e22109c2ec8dcb214547f68eb8deb9bd63cb28fdc5cf0bb23cea851c26b219d379e6f38f2c9d63176c30748398bba183a3d4c44d0f5220e2752cea500923ab47588ea703f6428a8fcca8d024e2a9a8fbcaad024e2a3a8fac5170b0947ce2ee91a6a3e30ae407851e79e4a3c0c0fd8f1080071e9c00151e58906478e28f84189bcf229c02c88871bce3cba8ebc0590789458602c8886a29715dc0c351098ade1612612cc23184a14a214bc391052d37c61ac832c9bdb1e143ee48939e5a01544498009006237b4884813902e637c48a58de9084e012c6c38f05213e17840f58267018e1e9c40c83b50baa3cda8a5c0551bda221c79551458b7a1ac4306510980aa37b4443889300123cb4453914b027137b66f691091e5a43fc6f451099bd237c402a8893001204f409c81731bda3cb40189109146e451418a8f1ea28b391c7828d878096476c40c87a70186031c040826b1b0d391e79d8f0703f63c526f8c077112537b602a83c49bd745147954de787b63cc2449c0551e5a0f14449807f03e2084410c8f111e06379c79085d9009209ac2138e469127015403f8055078a3cb46f580df112608346f38f251e423c4402586ab0b9a109c1da8b471032136441b8f23112e113a449c21d11263cac2138def22c237b427c818d231e1c946f851619bde08742be8b4d031a04ec18c87291be12d3626c8b4c9bd707c402a83c51e5a47948f3820d01be37ac87fc4271e55391e0e787db0f4e03146e5c08101be3622449c1f11c8e372c44991d70af613e487f4dcb9e0245848ee8dcb05ee42fa8ebc4e9112545868eb839f1bca3c046c38195222e4774040802b103a0bdc3c380e3027937ae8f291e31c8e0f448eb8f0b22c23642449c8931bde37ac6f186ab23df477c88b48939126113c41a868321f247bc79d91171e1547be44a8f0723ae47b62e683b4912b012413585cf039d224e44a86ab1e1617648a1889323b947ae41b844ea3d317941e451e79e4a0f4479051e59bde0f446f551e39e2a0f4478c51e18b9a1aac1da91dfa20a113a8a1c04904d6073c8a180c6a3bb445c8c0d15922c9458613580810bb2433a723cdeb1b1a02047838f1504d6012472380c501ce1e9c09e87db05ee07328a5c18d09f14426884914587a23cc2884c055078a3caa87fd1d71bda3c5c78490a38bb209ac726d0a3222d391e78a8deb1e0e39346c6819504d601240158081018a1e943d387db039a073c17b858d027a038c3bf40a1814200826e5d1d71c92372c72390eba3b6176413590a2a0eb41d438a50e38bb64292867c0c52286073a864c69104ea10a455750a3903a1f7c0e7504d8bce07aa453cf2f079e3caa44ed0c903a5225e2bd84f8912b3c543558f3a912705cc446c2f7027522262f683c8910f177c1e448778bae43fa436c049228921ae1ca90e290cf173c884485d8332428a42dc7432099216601f916090af01448c042d9873e452a074c0e905b120ae0c990ce90271cf4875416982aa05a20bbc15702ed05f60ab817c8e971cd43a541a5832606920d5c1930355068e0c981a28353064c0d4416b82aa05aa0b6c15502d905960aa816482cf05540b3417f82ae05fa0bdc15702f505e60ab817883a706540e941cd832a07321dbc39f076d073e0ca81ce8ebb1cdc3ae43b3873e0eca1dcc39f07711f2e40987ca8f7f204c3df480f90ce203a408c86710551ece43387b28f0f20443c347a990221ea23cdc8110f35115e42e84568f0b21743c2481b90ba206a414c8871051208e44388228ffb224c3fe4619913a1862406c89d10191e0e44e8782904b2274412483b914e20ea400c8a7100120de44688368f3f225c3cf477b912a1dea360c8890d81186643b86188b2321b42c8485590d61642285c85b0a15214e42a850a90a3215c285483b90a2142a407c8590a152036429850a88af20ec22b4345901e0d12405c80b0689202640683448f0720241a240038f06000a3bdc77b00051e163c280028f0f1e1c00151db8bb2014421383b4a3b317941e151a1809646828b2c05122c944e61d29138a21b0664886511d8e8244720d3c5b9034d443e1d4910ea22f014488b50fb805e43ea86bc3a721ad1d5639e8754a1bf15a486f50d38bc2434a078c15d01e11b3e3a086ce8467066c11947618e7e1d823b2c73f0ec907ae0cc81ea83d306640f44405874e10120b8c15902e1070e0cb81c28383065c0e041bd832e06f20dfc197037d079e0cc81e68c4b1d0c31247538e7a1d4a3a8c73d0ea11d3e39e874e87930e941e442bf833a0afa232c3a908c906ee0cb81ba830f056c0c347578e7a1d5a84fc061213d46ce2f491b2a1a3018486850e5872a43923b3c73f0ecd4236032908ca3af012c0288de2a3ab0d641a98324a3a70a243405081841a4202132c0c90041097e12f834b04c947462f490aca39f016485651cd81020312884c1fb2211472e02c91c98bca42b28e3c61b0cad41761c8905c83db083402b8199221a179c140828703d9471602b820d22e51f7e40887de83db07b48e1c30906c944260ca826d0d264422883d1070bf1427e0cc8321213d454e8a985f8a383099c09d8173018d46fe18b8334a37b066418b85eb03d145ce0cc9172a26f17a489b483f913a20fa0e8c19503a1)) (q (ReplayFast.packedGroup 6 0x3ec0b4528585e64a0e1ac825ca503203c457527f908211aa93ec4750a5149ee1d684a0a4f3048c1815277820605b293ac0d1052549ce2f081e88f1f1e3c419527190521eea937c5c7037949b62028528a4d71edc3d6526984b608b432b525580764952933c1d5051949962e081bc9a1b018c1e24d07a4ca3434028804f1a0d34369328d27009a3432932c0410086011475d52638b82498601a81bea2c30fb48b0525f8cfe1654304505780b6415a92ec5d9039d442e885920aa4b748bc1b2525980ba224a857c47f215d46b602d91aca4af048c8b2525581d6044a929c029221648ea404c5cf008610840e882ab070a09ec3f68808a4a3173c2db86ab0bf1493e1cd85770ec949362b78764a497017c8e447e185c2045a3ccc7990fb911f602e847c84e7169437a42718b6e00a42e7803f0f2a1e4c85a8683105606a442c842103a20aac1b4827104e6201c3f08248a33f167c8cf5249807206fa923c7dd079a1e62910c03b244149162e090fca487082c0e0524183d641748bd523f80c20c548bd523d8076171c17481c0897312e4848523b8b6e482a86bc08721ad48e62f886bca46f00e407052358fee0a82919c5cd07b200a4918c5b710e948be3118232a45b16942ca86f4a45716dc2e586931e9a482a914c025007e01c2913c0250b961a4443ac87500e112ae25584a50a5148961708112a2a7172c348842522a5488e209882910a13cd61058f34a2a3174c8a85221842a170490fc2e10381487603190b0a42b17440129214a4370ffc312521985660c9a90bc0712222073a90ac4251029484e2ef921187d2183a907c5e10c1d48362f681ea9e6f0b6c79b5153a2a60ed2902c0492409482e016823d21e9482625891d6a40f171c0e051e18a1a13028e0c03500fd46661ba906aa32f02c420d515b80ae01fa851c5c1037d3d3685a88710bf13d2e21391e09e93086403f4f3784aa06ea79ac5e10b8245ec0f581c120ba06fa755c35304c10f1e02c83c69c9b00d40dd44218b9e07f40e7441b883614442104de98bb2014413684251c99224e144886d8bce4272132c0e704ca44a223ec289209911de23e847683cf05cc0c840c79bd2031c0f3821100ae037c2f081eb04ce21b41f783cd1e5a3aac2138f350096224c851919707653cd6755804b1e5a109c06381e70422015c06f85e103d6099c43683ef079a427c79a8d8f1e9202042ea919a9e6b109c0258d8b1e6e02048cc915a9d57079c43683ed1e553646356844a91273cbc2488eaa83cf031c43683cd1e5a224c213804b1e3e471406f81e71e9a36442ea8081076a20643d380c504ce44347a5826f1e31079e7968893084e012c43683cd0b9a0ed440c87a71e3e031c02b820d01be079c7898f35221a099c8514f359b16109c0408f411e690216129861f01093d0602591a104de466279cc2b305d53c162f581ea9127031c4368f0509920fac4498f39238a1c947a04f3990da3c141f58f209e0b031c8e091c51e0a3cec79c87291e81473615d911ca3833c1479050a39d56362c02391cca11f08c42d741e7862a47040f3507584de19b2783c59d0cad3c160638057211d35f63118085810a08ca449c8931e760fbc79c489387d60fb47a140c7818e37a2446c5e320e9031e7828893009621b41e68f2d23b620743ef85d91e2609ac0e9842710321e9c063811f1126012c43683cd1e5a476c40e87df0bb23c4c135842710321e9c06280811afa223406348939e0a3cb44368f2b00920fac1f680df1126363c7a18f171e0e02042e781fb2145224e02492071e62173c0fd8893214602046c552078e623c628fdc17323d715ec0c85073a0e643f2446c173111a074a87fc5db0b7a1ac43054f4f8b7a182a783cf3900b23c1a449c0590852224c84887290bd217947a750eb8a861612578c39506c927ae4f5811f15e13d1e2a2874e9e7f17948484f07885242442f28f469d4f0b942404ea590761ed2725c5410905391e02490ea9b9705bc08b4d878a86105a449c429212217947a5486d9bd221b402b88891e5a224c10885e11b0e109c79091c5228e3cfa6c3cdcb15fd224e43680571112372c4498f2d1d56011c6c3807f00663cac2138f131c8e48247984e479c9605147974d879e5a224c6e5886d1d56011c02b8889041a3c842138f131b0e48247924d879e4a3c8c2e686ab076a206427491ea968f0424078486d9bd23c144368f2d084e224c6e591db103a1f7c72380df1b0e2d1c2ec804b024e481a723d1db10321e9c02584271d4e09ac06280811afb037c6be486d90da4584795486d9bd2372c4498f2d23ae43fc75280df23f6109c79d8f071e2a363472385cf010228ec090886ca3f73a9451b8e471e0a011c8fd91db1b0e207408f87df240f074c1358f12a1ff475c6e588931e5a43fc752804703e2037c9038f0523ba047c6c352098b9a1aac1da84f9103215ec8f552079e763c1c78a8d8d0b9e481604090a2a40702044364ea59d5a109c7525201947604844dd51ff84d6073a6f3c21100fd372e6f48de711263cb46e58057111247fc10885e100fe451c0f5803104ce3aac0238f1f238a13e4308860f0af61a1c2de8f3f084e362c7998081081a1ea279fcf3f0e3e3d028ffcdcb00ae22246f54dcb91263cb48eb8dcb01be3aac0238f2b084e3c7c19a82f71b163c4c0408f05113b1764135889ca3fb) (q (ReplayFast.packedGroup 6 0x444a9b0c1f718353a9e0ae81590a2a148c08a8ea702254d560ae815b096204e28c1c1b704b529d60f8820318aa487c60d4a5982ba057c8c1498386be0d540af815b0bb6178414780d691df167432f441f8b7a149c28a86b10c36106432d400198ae000464c41a78102027a000c34d06be098447781a700022e0c5d685270a2a107c9b0803317ce090499d80771402080403c8c95006a00cc4c185db26aa451a4c1c15913060d3428a835b0a460bcc2448a59020629d29aac159130600cc01a834d06b608641759354a41716fc304400180022eb25f2c04502be056c06b8289174e21ee0fc85d9242d21d6022869f0b6608141ec85cd10e91e8664a8c3b040a2f92000d33b0f42149c28a841d000201a40d388ef00460d341af826102be056c070887b197e329c102924b079a035c1448c4317cb010c2e7921690f7090443d4a71879a0f7c9258caa8f43149c28a841d000209041a6835f04c24cec3d0887b8d4a1af453c47a1875601a465f83d907ea29c2000c1a711de008c5f285b903fe0004022910b0c730f4c6464001a6ca07fc2dc920b0fa221ec1208069004600041e680e12496329c65a86a5081a18e2000c1ff0b72482c3e887a10482442c000933b013d4d960ff85b924161f443fb87a10482008c99d809f0002442c1e685bf0bb609043048687054d2f960d3824111de0d341af82610a4e14549b29369007606cc10a841f267605644c18a5901f62f929b4c24100d20d341af82610a4e14549b4841d1e5a03843528a790c0e492c53883d318454da62068f2ca6cb4d949b4536b8e8e281a9b4c241069a0d7c13085270a2a107c9b381f918754d9e99d8a00a6cb069c42d936382be056c913c28901ad216e03480e0834f145429388ef0a3a148c42d835f06aa489c14781a703e24d8c0ff8205001600341a68261192a31cc2f0835b0a4645cc61085c10b5e06f4367536397060d7c1aa922726bf037414941a7a44e099c477935f193a2eb4346824105421fd485a81a726c32e0c01a8c20a6bf489c13388ef00464d7c99c8c210b7243d43e887f70d460a829afc35f06aa489c14788ef00764d760ad8be702863004639935b862a44fa9accba102862e8a913c8ef244e327499c9359174a4d6c0f8820103e62ed49a98ba6a6b716e4346861700464d6c87a5359a44e3274346861726724d6461085b9034e4d6e3e8887b267618da9accc2103e208040f98c9526a630ea9abc0d72171489e9138c9ca6ab03ec52c53538bc207aa913c8ef006a0d341af826126a62eb41208b8326aa30ec0f585ed0bc2322464a804507b216cc102922719194d5613681f913f54d4e346803503e22eb41208b8326a630ec3ebc26d0ba6010c15087d7039d4d4e1038c72a6a30f7c646534fa676326299ccc2d26722eda616c23d048230b29a6d34d04de09ac626534d8a4e147428a8523178209b485c534b82be056c06b48ef91de315a9a4cc3b04d62f22478c15d02be23c29a3c1f1174e07cc0fd8ba521462ed2477cc9911de09045d6534580fa4d0e30383f4a42f057c0ad80d704ce485a478c1bf032e166401048ef869a0d7c1308c990a2a149c20f933b02ba057c47788f100414d069a081f303fe2de29a0cc1703f22dd299fd33f040207ec60b533f985207cc623533d80fa087a99dcbad081a323299cc23f17494cde09081789027152c1bc8812837b0b8c0de5335813605aa999c67521594cc631e86470b5d4cbe21c852f013605ac938931aa65b170c240532b8e864ca63108528a64f066c0cc828ca64b14cc9435323825604c4010424d8c96153c22c84ef049a120482790dca6430ba4983531f845e0a4a98ec3a7082d4c6e29792d6a633191431d85aea62f1b8c37485aea62b167c2c986f4867b0fe41f985df212109362fd83bb07e102d605a8170848f093419e8246a62708f4167531183aa0a42987c61d08094c361bf8752a617435c29452d98aa64b62953c34b068e075c953530980be131a983c5c703854c160eb821aa607142423642958ae61d92148c29506a60a42980c64b082d4bfe229883aa5fb19dc97a51d5a3aa0a3a97dc5c103854be637e92d4a5ef15bc97ac399214d4bce0488412a5e317ac0f452ef88c203c2976c50f098141462b5838f0e0a4142124c09b04914bae1b481a1059d1e3e2e281be84f702fc13d878f086509ce2e182730cb54ba63648464846f08dc1645051824e1d74828817ea5cf024412547ef8fde09ea972c5c503791fbe3e487eea5c7071c13b52e1a5b641c40b652df8b8e17143ab52dd844e0a6c12452db8c6a14ec3a552d986fe420a96bc3fd08254b5622984cd093945de2e19176a5a7078489552d18f0a2152967c7090e1e4b3632492cb8c7e16ba958c37d25614b1605492c4a59306b417552c78bc21822962c0a300414b0e0d6821aa5830acc17752bf8a321072450c3fb0831203e40788a0a57b1be495dc5f10e654ae62a28752a56f0ff420752b5870e1594093870102fe0c0c959c8050f894ac62a29294a55f179c0f452ad8cee0e6414792ab80ba0a4a7adc1f51eb54aa60f092a7819e0a32952c7bf10894a8e2b480bf02fd4a8612d929f8b8a070294ec1ad05d94a6e22c84bea5330ff4219529780ba008294ac64d21054a4e32780b104c14a461728660a51f42a4219528d8bc61c52945c5e907854a2687686f4a50f) (ReplayFast.packedGroup 6 0x3825f5cc9917d6149c28a841d26cd2fae64c8b8318e608549198687184216e487a8bad8fa21fdc1534ba5991221d464a4ba1834e00f45d38a1b177129660f890a32681286e13691b122a127ee851934113f523f6120869f054123e62de860c91e305740ac8027246648945d041a7991a069c458819918ae05740af8bad11e207c4108820911f20e9490b48f9992a1aac5078c89184217349b685b71e9923c647c88fd11e2283e1e88c8891e323f447c88b111e2179c0f58267175a198c0e28c8926ae17340258081084e466a47ec8b1034e066447885e702ba057c1d28a0f004123e600088f121fe3252478c527034e22c428a8199083223f4478834d06be082412d800100ee23e2501d36d11f748d43e848f1991a069c458835f06aa23c401a8a5911f523c662b81a7116223f447885270a2a066420c800106be0d3412d88f9140617b4507c0792159280e4be8a03192a0804610497d9912109464e48f982ba057c01085990b4e1aec32d48f1846a23e401a88f091fb069c458835f06aa08442f088fba6be07aa47ccbed175922c650d8c57269222c2473cbd704d6311a46ac61b22dd22c646a835506be0a341a68beb04b6056447d88e71162026c87b88f891f7323462b88d506aa0d7c14688fb069a2fac12d81a702ba057c507897d079a008447e933f17da01dc4fd48fd8a4e147428a852318f623f2507cc5706aa0d7c14688fb17d6069c293815d0a3a1454291815f12fa0084507933f244e0fb45d25227a67e149c28e85150a4631ee8588ba5987607cc6124a0f80f201dc50648d586aa0d7c14688fb17d632340d38c5717622e9c5cf8ba503e609ac1d2815d02be23f452c8021215a01f446a48fd8a4e145420c807900ee28445068437141d23ee5f58c8d034e315c1af815d06aa057c47e8a1b051a31ec5d38b9f174a07cc213826b142223ec90bc077004131ee1aa835f14360a341a68beb04b6323462b8c21179230ec11e842704d62952611c35f06aa4d4247eca1b11f92fb611e8c2091fb0d7c6468c5706aa23f25f5cc8d034e315c1af815d06aa057c0cb8035004225f450d88fd851a4d2447e8be5884e2f2250dc0dd034d260e1f7860e92fb0e94644495f98f6488486887a197da050c60441a7834e32323cdc1f90bb220520d3cb832642069c62b87a126fa3254000879b086e21ee6448045084a109c64e8bc90c361ac42ed867f051221ec61d479b97064df43cd8bb107a6315c3d08c9512be17445dc8be501c1257e40a81f903fe2e9c5d28bab244243449ac479b9706069c2038c570f424df464a800119120f4c3cd91a3193a48540fc81ff187625f4610479b98ae1e849be8c950f362e0c64483d300020d7c1a6825b12be1ac464e921503f230ec4bed38718e5257e1a6835f04b6065c00087a1192a16f40ae815f12be03840108983244d1e6e3568c56834f2e0c9be81a7083f0f4c64441a7975a315c3d0937d192a0004293835f069a14540d3819f03fe096c20c8c892346485464e41a79846315c3d0937d192a0004293835f069a147428a8523034e096c612841f03e24d0460f90d122e62fe42638c31092e43dc53b441fa42a107a0d3cc2318ae1e849be8c950a4e145420c81a70f36085463b479b82be05740cb81590f3628044be88df004200ec0db8beb01f6286a3cdc1f9270a30fa0d3cc23004a315c0229217102e206440e879f106e1e6c0d3807103e207e46c8842526af32749ab8bc8a42f1e8464a921700014d5e23e8c3aa42f009490b8c73270e4d5c88b8c3aa6af109421390ff0a4e0d7c28e83550a2a148c0af815b051e4d5a9c3d22121a22f9c0a18c0085b30b6465153838bc2182a90bc04503e2082c10a8c3723b6176490b8bc49847315c00087a126fa32542938515046a308c3cb88370832468c64e869908961094644441f883e30ba611c7a126fa325461180450086010461f8c0521a231da611cc57047a00943d0937d192a01c40fc9383187e308c9c2cc7721a24884602814317d54e0e62b829f270a112c41a90f9076a17449c15385884a4e0e11a87a1192a000429385150832468c64e5381985e320c9108bf4a6fb1e849be8c94a6ff32441ee8c8ca6fb42c41f4937b8a2a14742c2937982b2056c0c8537784b619729bac14918894446038911122a14dc60ae8159007648929b1cba7189a30fc7a08bc0a6a30a3c9a55321804a2eb260fc1ff183d494e107860aa47716f432d859d0c1148ce0148025174948ae01d9320a453176c33e5227835e182a5eac20b0c151e863d08893a6a22e0a3d0cbad18ae2e0c3d0873119222e0c449815f02ba065c1d2802100762f9c5dfc14326aa3002449cc57170608143988bbf1126308491d922b17aa1f549b891490d5648a46644bbf804a08140af815b0b9a011440a92531e5a48542138c2f177e485c06b8289182d224e10285f10a4e147428a8523184a494c9158043007e01046588c3f179a301423e8893062a088a66acc89246630823d0c025040a17c40af815b191232342e68815242a109c64e8bc9244e1e825eac20524a648ac021803f19aa31149b18bd4a6e7169432f5229804a48a4038804300824d545fd936317794dc6102823d2476494c3e8803f00821fdc150826726aa4d2c5de536f974a2ec4919c04524653d06040842d1e814db6100923aa6d300ec08a53658c36)))) (q (q (ReplayFast.packedGroup 6 0x31524bec1f116e62df40d38001170625f45f68b8692fb28840f885bd16e62df44be9192944328845b981f116fa069c00290a30b7a070400a80011706065c1ad8523151a31c40fc8c8718a60b8c2f086cf1701288600081f116e62df45c181a700c2018c02d90ff00de28840d3803d171a07e45d48bc304ea02048d28c5a971b4d8c6194b818b7a2e02546c1f100022e0c1aa835b151a17841968335170d2a36546937a970f30dc0fc8c54951b2dcc0f88b7d034e001485185bd038200540008b830a3a0d541ad8b87064e2e3487f860f214e28841f4875b151a2c925c6c35f06aa01740f490ff05252e1e0cb85bd06b6148c17186cf17034b2c3054b7d80722e7a5b9c5bd000207c428e83550a462de45be8b8121a22dcc87f8b951742429c5c48b9b0eb62e349098b87098e2e925c6cb9b0e4e2e325bec00116f207c45be8c1b183e43442de851d06aa43fc5d08c2f214e30c43ad8bb324261c9c6134bb398623cb46178bf90a4e147428a8523098e30945d2c497084a2d6a5bec1f103fe315487f8b7d17430d7c1aa91bd255645ca5bec3550a3a43fc8538c7116fa1c7c6364b7d98e243442f085bd24a6451c3588c6b0eb62df41f4872718c52df66358c7117fa14742918c5b098e28ec24b8b5a96f34d046198c1b03ea2df25bacb7916ea2e425bccb79188e07d46144b7983fa080c60b4b7596f207dc5ba4b9f8b8a09640df4aab80ea2952000c00118e529c606c81a694b309d421691f7138900060008a5500aa3002000c0011377001401881a68b1b05740af85a70b520082000c001023a07c41aa835b14aa014c02b8059137616f452c858d07de466a2c6c11d0a3a148c25f8ea70b1a07cc0634a59a1fe16f402c805700a6294c03a883894ab037c0d34a538a3a047429184c706aa0d7c1468c5f1786316c6198c6b18e248cc13a89fb892e2ab24ddd33f18ca4d84619400183e217140e08001037d261e2f1867e800309640d382e10f0207c428a85230912261c03a8000930f315c0d3805900ae014c1aa835f051a069c01e91ef26f215ec5554001800218422c6cc45028a2f820e6c15d02be06640328020824b09d42e98429219d03060ca87a30d06073c0e680c10b1a04943bd441d83ea0f7c2e79230800300044be868706be0d341aa81a704c2001401e80e126f2015c02c857b051a315c2938515083a261c6618bb317a2310c120826b2676294a4c3c987173e2e9c5d8934704d6489a4c3c15913762f646258caf010209ac21387a914aa026c4c349bb881a09045304001800222c606781a6883f15ac0be400192fa0d7c1a6800104c2107a000c0530001107e45889fb08fa25f4343841f19862ecc5c48ca7004a26ec62f824114b126ee62185d9008632fc4dd83d9236e46c220fc8b108fa25f420f49fb80be4d2a43ac3d314e1107e0d38b83000a017c20f8ba117522edc5d889fb2672428c478887517692e862938515083a2e0c0d3800517422e941208c98974b107c634840d0486306c8518cdd07ea28d25d0c5270a2a10745c181a7000a107c4fd8c691866103490b8a011836428c66e49fb970629645d283f513fd22c64be868706be0d347a688b104c21adc002805300be428c5c18c2d17424d646348c4b13f6338a5d0cba9174e07e499c8ba0a6b310349ac93390486306a9acc5270d6e0d341af82610a2a107452c8a73147631aa616c34d06be098445880052146317c5d98cc9188627ee616826d13f5485e12181f5140146c62d981fd0bf13d360af815b146f017406b49bb997e07f4621497d9e9a485c0d3805b00ba0d541ad897d079a46c24bed2171e9a069c02e805f00a62e0c02d8013002a02ec34389bb146e41444be86baa6af317c66491f9a2a2310a4bec1a7007a00140ae834d02b214741aa851506b6056c0c88335066e15ec2c284f3065a13c408a91f326420bcc03890a30f2e08d441b91f912fa113a8fccc5f1992286c62150518a3a2a9e1aa90a6946f26ec28e8355069a145466e8a210bf6429c5468b250ed628dc5914a8d947607e46218425187d28ee62f842518b528de31d8753262e0cda4e0c127147526ee28e835f06aa0a3c1ad852302b61aec2de8839214e0cb426389bb1616288451b89c1151a2a9c8fc8a3b8e0a305251bc66b15fd288663581f9189926ee50689bb146e29045108a3b0cd641429a8ca37141a02fc4dd534997ae0f445e65235a44a48ce214842719614836032920ca44b149c28e85150a462f4485c84251799485e0d3921700ae038290bc0e1034e01547a6835506b601d48d8c6bb0b7a466e41c832d06693d36343835f06aa186c35881a7007a3d34070937900aa015c02c80750af60a348d89217233648945eb8cbf11ce32ac913c427142148960ad922517a22ef45e683d1240148960ad8c8d1e96283c9008c04a3371474291919aa42f1454291933f0f024dc424491ef15572aac61f81fb195547be5eb81fb17812aae8f78cbf084e2aaa8f7c1fb1e96310a555c15911ce2fc44c380fd15553d2e1e88f4aa36331945e18c5f1866316c21383d123dd466e26385e3066a45be87286849e9b069c358805f00ba014c5c18cdd07ea288c449c8931929337666e8c33040a311a66ec1f903fa319263dc3df194d2fae9b78bb4974b069c0fc8205188e2ed466e8065004a2e9252cc1a7000a2fac52c8bed80ba) (ReplayFast.packedGroup 6 0xbfc3ad8a92804b00941058c88804b009406d83a5016e07341388043007e2f02138c355074a02dc0e6835f051a315c225858d004a010464c85df144245ac138444b804a010464c83a5016e073462b8a2106be0d5401e805f051a09c420ec5df22f909c664e8c8d02b2057c34c8271046a02e42038c3b22a21f6c41b844b08522f22138ca1b1875009603481a714ea288462b820b034e43dc01e8013002a326402085bd00d22ec401280710f261a0c070805d187e4544658861b0d62176c20e420b84e24c8413880290416308220ec67d0b1e195a105cc990082315c510820b191a30ec72380db179109c620e8271008a0eac51080db00e21e4c87c8587244a48d48d08cc88b0f288440a85d11939082e1058b7c883b09c464c80410b7a186c358841d0cae02c432c441d8082176c64c86b10c3609c462b80b70b7a05640af841d0c7219fc13385870172101c0228a2100e21e5c41b8c990b7a186c2ed86390756323443d8d908b0f01145108c9904e201c43cb87f718ae08d412c82a118ae01042c386ad1e59161e0228a2100e21e5485a83ab193243d42c38c8d10f6205231cc015223110762ed86b10c3616ac2d6863884e3326402081a7002a004c138861b0d62176c31c841c8b1f186c5cf441d834e32640208271083a01742de85db0c361ac40228a2100e21e4c341835f069a196412d867f04ce497487f8215186d10762ed861b0d620d7c1aa90f321fe176c358861b172a069a138c045144201c43c986830f2a069c1cf8c570082149c28e85150a4609c420e80610f36161c2c785d1177242e4608910b01021dfc07293808f37149c28e85150a4620543cd90b9084e33223cdc425085a2f42138c04500e21e4c34181a700ba09c43cd842523f11e6e02280710f2643e40d3805d0f360edc02d8683189a495c608479b8ba21764626441d87562e349a6925c84e31e6c40a85d1189902de62b800500460104510835f06aa09c420e85e1016e0b64404829303d6083c63b8c83178a17445b94809800a1e6606d81a6816f010420e85e1000a069c64c85bd0c361ac405b441d987609c400281a7193201042de8a2105b2107430d86b10bb602de05b861b0016003431cc34d0a2a2e6c33e441d838a008c0028c23083a2f345e88de917b5107602181c500e21e4c34190f922a24d5c8ed8cb085b318e46444271800a069c01b800504e102de32b80b70cb109c65f38149177e3242020c0691126010464a4153832e00e40104041991a0b6442c803726ba0b6442c8037000a215c3cc8a2102a601c4021804117c22fec9aa937482a70b6442c803910ae02446108c3b008616dc5108795216a06a44158369229221cc3c9868302a6494420e842116e21a4411382711011216642b8799074a28840ae815f039a216c43a80710f261a0c62b8c211876065c42c802100be2f2243ac15d02be00f40218021032e305a42dc2d910ae1e641d281cd1442216c510914910e6315c9288c3a90b701c4021803f01b62f0242bc799074a0b640348c99004600a401381cd18422f9c2e28b7d04b2070c17082208f330b645108c9918ae1e640118027191a1aac66a8be70b8a09640e182e118e51e666468a211912173440a80db17c90b6651081a7151a216c02e82d917021e645d38c3f189a485462147999442069c42d805d05b22a345c087992642173c0d3803d144201c43c986830842215c1368c5b1476205242bc1a7007a28842e780710f261a0c0e882f721f20d5402d851d1962304442b83b719d2123485387188f33069c01e8c65176a311c66f802522210b663cc8c990c36069c42d805b00ba2a34510887511620b646558c47181a215c4c38ce085b32a3442d8875034e00f451082d90fba4524990807085b32884546885b0f3222c464c861b034e016c02e898705b230fc602914d196d0b660d3885b00b6017401e82d890eb21d465f83d9194d1e6664c861b034e216c02d805d151a00f43cc897b019e23c24bdc687034e216c02e8a8d002600540348a211932056499885af0b8a19241fa8b81043e2fac4bd89ff013628d23ccca210bc60b646558bb1187e30146538cb7004a0f7c3cc914c85b328845d0802505b22e1c6238c0d10ae338216cc3d900e21e4c87c82d917f6302443b8c1497432ed45d18ba717760f6442b48f1834e00145d0802511e22eaa5d0ca21034e00f4546885b00ba016c5d08ba5170e311c8d48c0c974b167c64c86870c36069c02d805d007a288428e835507b21734038879322921a0c87c88730d0a0edc2fc87650b6a1b0c6278c13024644ea5d0ccab176230fc6028ca7004a0f7c03887930d06453465b872b0d8632d25cfc34d0a2a2e6e08d851d06aa1d925cac1d70cfd2e065c083d9170f0f4c65f4b8198f632aa5b9c42d10292a360d3806914eb017c0704a21993207c44be8b7319ba2e045be81a700ca27ee0f8897d16e62e045be81a71442337402e806106be14741aa852314ea08146558c0d17ae2e1c5468ba10526337c2638ce104de27ea5c3ccab084e32fa53ac97d16e633740f88b8116fa069c0308a7497032e04632820318352e0610281ff18512dce0008b82951b25f40f88cdd0bce288491f8a75040a07fc6068c290b8a2df40d3800503820b840a18bf094eb25f40f88bfd18ca080c60d85c516fa069c0028a7502862f8a510cc81040a)) (q (ReplayFast.packedGroup 6 0x724968519b80b604da8cac575030d329e1598ca6a2fb14e407e84e308e545ae2ba8133030d454e33487eea2971c0422984cd024e12726c8c7bf1b21337666e8326a26f170c2df86b2a24b14842898482a23304740a64f5b8aee4182671c5db19c53c663808453141f15945074f01a4d6054269dc5392231344e6898f191eb634ea689cd1303fa080c78051238bf61ada88cc0fd02d1444602980570519442e6908b38a20f0d6416b825ca1ef1cf492787670aee178c61950f386ea0ba412c81709a431dc459e4cf386ea0b446794d139a2607dc69050db81fa417a867c5a10b4e19f2661c375036e330a85cc00d003e0452847c3750dd2194c3a85059840a07e47b44de99bd21f127a6c37320b13cde2298a0e9d4f15cc97a4e2f85660c8a6f4c7af029d2f4602a8bd09b23228c3a54cf384a20d92674c055026d338e2ee876899c3071c7a84cdf86b2096a66ec5eb00ba07aa66ac4650a51333e40087b4998700c412d4cbf907e1eb265bc0571e0932d602b917a9963088c10e8057224521b602b886c995f03cc1794c1587323052655c11d10ad329e09983269947047c1814bbf8a9a2efa64ec56b21c1320e0798c82992b08b412e4c2f8aee0e6c61740e7856a039c1754c9186b20bca644c7110ed1321e1bc8c6c990702440b248f18c9a23c2640c6f90cc61d7263dc1ad04bd305633d8679182931de0d68c738c9e097a638c64d25b130ce830811a985f30cc6178bc098db192c3aa4c6b833a305a634c1e320ed31963a1822d06c903560ae82b520b5034e06a80d298b71dd459c4c57896613d205ac10b016931563f287ba98a702ec42b4c4f9f2a1d1c7cc4c4d80c207aa2aac5550a51312e37782ee988f04140858020988b1bbc1784c3f8a92105a61dc377224930de30d825c85ab0dd41ac82d504b530ce0f7885d00ba215a618c593232930be92c885d00c2061a616c123029930a60488892984f0d641a5835f17f930961ac834b05d9034e069802098472bd409089d2984314dc3a54c1f856e1b3a60dc03b037d305e15a8020982b0dd482d906d056e16ba609c549175212023f7d0df07161fba608c3fd163d30365be82f297771c3c5dd4c0586ee05641598c0187321cfc387870917fb41b4847836497f700e48514bf980ba45ea5f8c33517db06b410f4beb856e0d920bbc12702ed2f962cb85930e352f8e1b2906d045a16ba5f0c1b904bd2f6e00b813c97b31fc40d44bd78d9216ba5e8c05310ad2f361fc83f100b242425e4c08904652f160db825e97870b441b24bc18aee0e6c3b44bbf821e05c25dec67b0b5d2eee38485ae9773116c2404bb78da2121a5dac67924352ece1c98364976308b43124bab824e15940bd4ba98a3e105a5d3c1b504452e9611789c0902308a43de47e790221f9a5d1c22904b92e8633886750b5d2276028889c88970f44225412580920492280c50126052e7e1b7932e9737012c8d242d985b232525cac43926352e462b29336971b0dac943473b86ea4a7239cc04923fd115e1d184568d831ce436046198e7618625c3c36f14e1224e1b988929707014492e41bd8b8e06f225cc5e509712e0602a912896e70dc496d4b718b82490a5a6c0391e6d22560fd889495570e9489b466d885a1a342e8826f0c2e19b2415c5c510552a4e2a9930c951b085c931488980ca222253ac3990cf6076483b4a718a7a4cd252ac10d02e1294e29b80fd06e605a251dc56f072a1d9250bc1d90cea41da508c6770ecd283e86d817a941b0d4c1a3825c94131594090817a93830e44933497b87fa14d428548f186b20d240d6825c91cf0a3c1498083252d22c61ba928305d9224e29f816a90f7017489148758caa1d5242dc777161121661cc86770ec5215e1cd914a905700e412c81c2902b081c8b943078b864d92182c307067e0c12404c569215605e2210c04308411e6e02a90be8f2f33c40f98cee8b1f37946f981f519e5163627584e91699161e719872b1c5d054e0ae815f02a5148e30d85e50cf9112e0289152839b441c0e7403f80b6035a012c025170600fc0298a70807f073452a8059007e10766448c91079e32320e6c03f144229541af851d06aa148c0ad805900ea015c02a8073051a12fc506920117fa2fec1358bbc807f073401f805914a900fe0e6803f14a90b665078c8c807f00fc16c8a2106be0d540ad805700a60a342258ca7179a283c20e444b80a62f2451082d9007e0d5402b835f00a60a340ad841d07a2323220ec07326a100fe01f8cab004a2e446328a2106be0d5465f8a5500ae014c20e9349051a239c213807314210b6655582d8883b015c0298c471c8e2f5a16cc3f5007f009401f83ef170509c62f09252816f037c10d403f807e02dc0e680730c21082e10b825a839b00945c140b7804a073201fc025144232641af851d06aa0d6c29186b1214e00fc2f085dd0bfa0a3c05b81a71706014c02a84c7065a082c9a68a5317f9082e0ad89b7142e284c4e08a08816f009405b403f804a00fc0e6c1a7016f037c5c1403f993216f40128b8300e6183a012c025007e0b62020c42d194d00fe034803f14ea069a01fc0db19320e9405b81cd00820d7c1aa828d083a00941e68041243a0e9405b81cd18ae4d341aa835f051a00941e6851d06b630ec9bf8c9d226e1da4196803f17923004651842905fe2a3a01fcc09199e) (q (ReplayFast.packedGroup 6 0x2e26fdcf891bf638c41368e089f133e249e98f58a86b005c08a543386de05aaa18c347064d50661b79418a85f003c00280b8a85b2e1c52e542b9a6e07d47ab54299ec207e46a149f58aba157c2ac89f48793018c1e45427840607d47c05425a822355aa11c3790ead50861a8834705d9507e74b82411af503ae0758114a83b07cc0ff8d28a827065ca09541b8aa61d5aa0cc37314d9505e8468220977f0ddc5df4b4788ba2d1a9f8c2b727e150560ff8f2c9767056c5d953df8c9a4b6a82cd05927bd0a9613682a4a823504480b541383360972a08c3d91ffd503e297852d161d50363b98b0aa817171432f54098c4e00926e1c23f047a370a262c5c3098a197aa03c5bf0b820bb2a02c11d097d0a962e982a4a80714c42968b2ca80303f40a6510786ea441a9ffc379262e1d5a69ccf171eb207d469c5059a0b24ffc0fd8d22a7ff41646a54cd5856a33529b9c59726e533561ae82b719a94ff61bb8c6b05de0bb40cb8c46a7e70b849f953eb832e4faa9fdcbab12594fe60558020a7ef0acc1ca8322968f0ad45a353f58b8a4982477c59311dd4fce1718488a7e31b9488e527d89060ba4240447b88f649f29f7c2f105de0dd40df4be386ea2f8a9f6c8e9053223ca9f5c19904354a161ba9284a7d30d441a382f2a7cf0e54384938ca7cb1f040bd4bc385b62f0a578c73f05662bc29f1d3e327ca07dc1018d22a7cb34540fe8f02a7c73c947b481f51a954f861ac834b05e54f7e7a88d3103fa3e4a9eec4d109ba2c9a9edc59f08c940ee36b903a9c5f016c02e8e2ea7b314c42978b16a7af414c87053d586ee056460bd06d182e0d927c4c26f04d63e229e9c2751f7d4f462cf85930ddd4f3e4dc89bf053226f29e6cd9f04863c5a625c2ef0d8647dc62553cb8ab212625edc00f17b548ce1cd923294e3026c3188a70a7930e2c5044279853209e2076c15b01da061a8bbca9322ee4b6213cc22704f11bde97286f708354f1e2a590dd0ea54f1626c93c38242484c504533b8db64cea9e0c6f90cc61d82611c159278127c64f88c22a783154c6194ca3870e328a83cc5bd20f12d862e386f095ab2b545b08ad895ab1b6456a40ed81da0d9292dc0170572496a921c39b02b21cfc1bf9242a3bb0f348ee431d86320cca076c31d01d90afe0e080110b2e0afa5ebd06117ae14a29dfc19d003a004c09c832ca77b49bc972874ea467056c39f906d246503b607686cb057d4ace1c392b2a4ef0dac93b53bb834228b293bc53924ed29562a6837b016629529dcc171247a096a9dbc1f71ad14ed62b1845312f62c7a9d9c575229d2b5636b8ad4a763117c29453af83b24dc2134c269060144062f49100a75b03fc82f53ab993a1bfc651c7c5100a328a9d4c22706d21e0a651c2ab19454e9e034814ea74b0db43a551558b3e45529d1c7fb05990b163f18783058a09129d0c37d06c94e7e0d8825ea73b0ffc4c3539b84b6186c9ccc5c50cad4cee1b5933b26914e5e0458404a72b0e6c39f815b20da420c32190f6985b15242444b618db62d823ffc4d918591fe61b581550ff21ffc403878d0a062e32405c0fb06d605549a382c90a06202a9c9d07b17194d1e1b580fb268e2e329c8d3390ea14e3e07982c8a71b0aec192507783aa0e4483b538b88c61b3a9c4c46301e14e1e3a082bd06c921d61be8874a70b065c0cc821ca677040c99d53818c961d3a6f6c39f1bd94dfe090814ca6fb1edc0b2537b8c0e1af29bcc75922154dc610e9371044145ae368916a99130e5464453758db60b3296ec5df0b5d45ae313874e98ab0e4c8b54a71a5ba3154538480b8ffa202a6f6c0511bda2e0a141d2010f7102261418088a6e300d498347b38f661ffa9b7c25b26b317149ac536783c20a329b1c2b906c94d862e081c0a6bb080c7c95359806a07029abc6270d794d5630585bf090d4d462e0825ea69b189c20d534b8ff60b2a5fcc5e117f14d261b58539020605a25d5c38717554d1e3dc87fd05914d060088112a567049c2b28303256605ea99fc5bf0de108961128806a67741ec1664d918a7e0dcc6c88892a673098412e8039240d4cde01c803705d52db637f870116d92ef633c8bbca66b181c111532f825e215a990c00502294c6e177803b05d947e60b791f8a61b15ac1c7817aa5b70de4375854b0ead107e1c7841e969713ac2718b4aa5a7167c30552d18b8216fc17849f18246047c4f852cb8b4a167438d52ab8f5e1f1294ec4ef08b2425232cc5c30cb14a5e2f5871aa50f0184148528383360664147527983c24b4c02d82909b2f3e5478882431b2d49ae1bb8bbf021e47e2933c2eb23ee06fa931c1d90521459e3a19166a4bb116427792578a921202929c59d0cb14946097812900412fae3a08beaa45f00dc01c82f0a2f70a4c14685e722f5316e62d8b3aa17b152485e4089811248ba918d2311675490e836855302b24b6487b861b0ecd48ce2a787550c8243da629c11d18a502d62a88377016948c63b58b3ca44f1c0493c521788b2122290ac4610a512ffe5ff878298771bac61d52138f8a48063d7814ca3ff03cc82f51f9a3ee492417551f785d6171c1774bb385662eca8a9c22722a53cde2b284cf1e6d47be3e48344a3b722bc3ae51bd89c211ac8dbc509081d427610e822300ae42728d8c033022946a630f865aa34b153c3258756a343181c11041c98396) (ReplayFast.packedGroup 6 0x48a464f444b991e112c64f84250896327c2e885cd0b6a325c2e08c8f05fe014c3a18741032e18a430b840d11022ebc40d83b5008a1df2225c5cd0c4e16d464b85c1040e1d0c1b08741069e065c2ed85af001a06fc130820708fa30f42258c5903f21df606c8b848c2f16d464b85c1032e31643be85c90bb6178464f8c3d0c2e45d23bec7430e821cf439f85af0cdb25843b589648c532d3c5a289530bf616ba2e6c5b5192e17046478053032e2f2c21386291032173462c462980961d0439f83b5076617242ea848d0e2a32922e6c4270e861d0439e873f106e21f4227866d193e176c2d789610ede25922dac44b18b2081c10281fb18ea2e1461e805722e61c0a290c75b1691112e0298207191e112c5f4923d0a42325c2e685b50c522ebc5be8c9b0d3a17e443790f90dba036c5e546dd8096109c8f646298122112c5f4803b22920b8463a452185fe014c10387430e7a065c2e088df1936296432b444b991e0bfc1d58053040e1d0c39e81970896326c5be85c50cae2ebc62c852114b20fd436e8c9f1e8218a236ec7410e7a1df43b588e30db91df63a0873f11ca1b769b28c3d1c8e18a606e8bca8a431cf439f8a8e889703cc64782ff00a6081c3a187410e7a1cfc0cb862711be325c2e685b30d3a17e4437844b11ba28fc51a8a3d0c6a27fc35b85211472444c65286291879148602982070a261cf429085c70372122436e8ca08897237c02983ab07ea112c2c9877d194a222ca3e8c3c9117471463a477d91be2f1a225c8df192e112c381d0bf194918a687c8683073e06548b2888b0e061c143be8a4f0c522912225c8df192e16cc64787430e82065c47085af0bd6178c61e844b193d238646f8c97191e1a7431382070d7a238246fc2ff00a6081c3a187410e7a065c2e08a59149a32942ee85af11c6237c31688e0949b065c10380530b822964647873f18b21a9452693830dfe1bf48c08c3c980f520c63f4c038e821cf43774a598e861d0439e873f151e17ec2d788e30ed62392520d07f0afd28e687c86830e861d0439f88dd148216bc2f585e3187a327c88b866b170528662e38a588dbb28fc51c86dd14312f1e85f8c9696c300ec90f4a59840e1d0439e923d14b12a3e520876b147d296689286ee80a7014c52c8b8507a6323a52ccb6119150bfe10385250a2610645be841680a7081c029803526c22d84a398c9680a7339c0298b6100aa015c00a83cd040e1d0c1b0874106ae0d740cb828d28e629646548bcf1882301c62e8cad04d6170441c85af065a32e42ed82ff151e32ca52ccce716c251cc649805500ae014c00a83cd040e1d0c3a0851b0a2614840cb8c970b8216bc5e393f314b12f1e2c9883921e129662c9947306ae0d84146851b030e0f341ae85210646325c60188390bb6131c5e38c3914b23212673c3cd19cd37b60ca8dec9927322c64783cf192545261038361069e06ec0e085c504c12d861e68b61170a081c6284b618842325c1f087410e7e324c85f8b61194942fe3908c7529063282673c20723811f7e34981fb0092286a2c8c1950d7e0bfc2c887df03a5314602c91c08843065c2e092dc840f10841038c74884331d4a3f842129061cac6284c6f8e821cfc5b04421a8da31d4210947f29061cac5cc4b618bd212bc38a487399421cbc649442198ea520c210868310de51fc0f885b510e60f7c64748738b9e17e462c86ab191d1086021947f03e210841e683df07b2318444a9151199632a49258bd2884331d43a0873d16c231d4a3f8c6f19ce010c0f88c7528fe31bc439914910de43e48a888950b9e074417b842104ce327c5e5946b229a300c02d94711916222c24690bf00e2009c5f4546b993e1d0c39f946b1949339e2da81f1008645442e781d105ee108413385f90d0e339c39087410e7e32948378c9e99cf1cfc3408ce6a9071d0439e8b6098df1d0439e872b18de2d861718b60a903171435e547f98ea085464b547d8e821cfc38a8717091a0bdc8c0547b960e1dd45845181a302222a96ec7430e820e9496e54798e8614941b1851b0a26329464583a5220151de2ef8220a8eb12c4686547399160f4464754718e861cfca374a8f88522a3aa37c5e50d0951b61098c74a8d7178c34245b58b6a328287ac23f21e951a60078404a8cf01240fd826b0399363e11f8d8ea8cb176c2f3821ea8c7013c24b83b8a3c715248f18488839b173c0e654618ad60e3486f866b0f92476aa2fc0fd050634ea8a9c0bf22a5305639f8c14a8bb047c90990e0805f00bc2dd81aaa8b70dd482d8c650cfd4a6e243845920ea1204286929aa0eb01548d74883910641d2a2cc0af0835222e2ec888aa8af0eb4591545583423c42a29c54123ea1202a28c0df0835513e02b81eaa6430044990544da03a1d1c80c544b8c62281aa24c167288f20c42bf54458a86455c2c251638a5a15648b1905ea887151c0b850558a8213b482a54419e9a45a40bd543f971a45a4504543d87321d8aa1dc5df0785486e320921aa51f02fc947543986d605a2a1bc05d26a550d61c7817ea7a71bf4250514b8aca452a7a5c04b1e9505de1c38176976b08c45da532586d64c929c5c2bd271512e603184b8a70f0d7c0128627069a0982941c0291e59239e94188e68183011c060426580b6099243bc05110ed3e0610081f31f013e260ae9386879312c41e44e09a86a))))) (q (q (q (ReplayFast.packedGroup 6 0xea42c180db002a069c830834f06c2014c12d401b917a24e41d485810b060b6400a800d00361cf495890610172069a469cf031e2207e468a48d19ea207dc7c948c994e20ea2280c45301fa140441d48bd85b216ae2d5869c912f04640b8476f89be28fa34ec773129516863b7894a85b32fcc61c90cf13fe168416c88c9117a10ec46045a18a86206ca04863685b3225c86789ff187225fc00f801505b2168427984f1217204e42c18637124a10ec468895512ae04845ef45a192fe433c61c889705b2168421f844512a516864bf90cf1872225c16c894d0876253a16cc8d312a21a742d08599074a150430482d90c6d1a764ff8969217203f45f3869c91a7234c4ff801f002a13cc27890b912d204e44b780fd02422f7c34e4897a19e225c4bf48ed917623b45c3891e98af02ec04880e098732fcc49f90cf12fe160c31b8c5f0d4600925f9c931127129c62b7873f002a069c53848978b06225a5a4c05304b929c62c1906094b30dbc53849778a6620c248cd44726910f661ec8d54920734ec07e8f0091b70e645a4489782b62fca381c7b71a751736274857e86c70d8c7f245ab8b9a233c4bb8925112e1c0c0ad8bf30b5613242ad857b0eee251451e8767249e247c33183fd11b602ec21988658f1621942bf48db98ae215a381c15b18b22fca2e6cc39112e1c0c4bb857b10260de449585cd0992296462e45cd874a17342d5891921060fcc1f8864d09ba2a342d988ec912f14c42978945147a247a381c977112e173448c8703066e13a47f1489792ee30e44818599001a132462e850d0ae6225c38188db03823cb40d08baf11d93176492855b12ee4bf447b87c18f82437a62cc54b1871310607f945c906315fc41893248f831f042bf4c3d871650fa4bbc977147a30e63bb8944981f048ca2f4c0781f605324bbc977123d2fce39f8f5a97d3192c96c4bdd8a721b6c82f4bcf822612225e3c37d0c9a1d425d7c37d252928f62a78a3c973b4d24952846e9733138403781508fdf089c05f87ee972f02bc20c4b8f88764b5a5a7c0af177d2d2633b8292968b19345d14a8f8aa202bc0b84a7986fe05c252cc57309e9293e15587012565293678e8f0f03f2347a522c73d02b2154c830495581fa255251fc0fd289124c63bc893e8b570ea449c8931117615342a98551123e16ac4bbc439124916ae4a2892b075224e42cc85ab0dde137481d4931875224e43bb89450a9624ac26e892b02c242e407e8e7e875316642d5818f11760ea42a28541128a42e449586ef0dae138c07e8e9a8753063c1d38977074a25fc1f980df2112247c00a81a7117618dc4a583a90f861edc5c388ed25621dac4a243a9831a233c00a8977074a0fcc06f81a70c6e252c1c789250ace05ec504811d075224c251ec3a7260128e610b81c0943314f4a1f497f92fe16842cc83a51432182251aca35085a10946fc4a359f06109c6ff4a1987e601f430549ff82b2151c31b497f874a0fc44bbc5cd123125962b684bc92c3151488448e1840207cc7c343a9874a0ea42b684be91bb3ec478a82431b351dbe3b78944911716e487a45cd9116173446e800d002a46ac2e648dd91c2086446e48e1874a238480083db1ff923861ea83cf201923761d28fc9079e3f1a445c5cd1116238446e82191f9523962a288e38ada1612470c3a51ffd222e1d28fff1116237246fc23d1b8d237680583d1202d222e1e685a10b32183a441c5d528c52206a0883d707c2400243ec5730a5121be1ea8d588b9b17344374873a2b20ee2437cd57074a402c1e98ffe9037150c98e45cd8b9a0e9440d486781be36ca40dcd53079e35523bec375035a3244832472185660dd49644703874a4d1234ec5830c6f1cfc2b790608c5341c47a64617a8523e2a2e6c3a507ba0f5c7fe45cb8ade43aa2d9c0df1b823cb411e8fb28b170c3c8e145898b26167432d45218e72162c31b451b8b96519c44a84290b12220a225c0ff01f625fa210ca1d01fa25da1b1c2011f1d081e84192d90a8a06420e6c16103210366213842517b9014e1b18053040e467403285ed08420364034835706ba073484d909107f212c425784ef181e0c9c0a18bf300760b846e59148839b31d41b18053040e467418b870280a7112c1b1842101b217340298c970d3a16cc62c8c3d00860734433826728e2327a225cc9b032e0d8c2e28421089618a464b40d9889603642108c8a81b303641b1c44b19150bfe2148bce81b3036464b8b850efa0e9417f8741032e28641b1872f0e52339467585210c2e17a49664363874a1d0c29283630a36144c0cb8cd319ae1714390910119b51df602c8035040e206a06cc0d90efa325c02c8035040e327c40d81970e821d0c1d285e50b5e171c439481b87d601fa3bec0d9074a1d0c3a0819717262e5c2f285af0b8e2e64390872f173a31bc5c740d9970a1734331862705fe014c1038c9718b21adc2d9868b0cc60d841ab877d01b20a4c5e5920d28ce30f23bec62706c20d3c1308baf081a090453c41cd83fa010c0e64629a17e51e22e6c44b195210846608c070b99185e3a1873d2815173666687210e5e33446378cbc8b6b25143b5894a8a431d0c39e939888970bfc02987430e821cf439f8197191e16d464b85c10896326c32b86b1193e109433685af0bba17ec2908ca4889716d464b8c8f0e861cfc22586870d16) (ReplayFast.packedGroup 6 0x1de43b989271276251c2a587670d621d3a724c15b06661dcc4a3891506f2347a6cdc0dd043d30d61f9821907e125ae1bb9442922b1cfc1cd906c920b2a4c68f48c39c9235d41218e64916722cc461890483074fac0c1807d1229060e474896b023a4fac00980dd00d207c40cc819b003a06742758183027204dc46589c111e630d41928395128e35066f4930c986b1be43888d41128d060e27583cd01ba06640cd819702e606340c18935051a23cc61a8d9b026613e42d9843d1241366e27580dd0b4606642d681970e36242c2598f910b663d9c709843d0396450a61ac773249e251a4b5d3eb01ba037c0cc8197186a0ca4485896b023e232c0c688571b0324d43b9894694f3154c53c4c35a7d6037406f81990336067461a89c10646366c38883930df2251c46588f31a8351844904c358b4616b40cb871710ae242c465811f12d73b04754823d1b0124fe03e8608926306640cb893118ce30740fb8c34926306640cb893f126230aa484cd2f12121b6c4b54d2f8db21b5c4824a4d949a34bc7af81f51a813c9e78481fb1e8536b67938f95047a36b278ec8d31e2b34c40fa8f509a5f07fc0f98d2e918703ec46145a98b52168c3b28f150ec11c1638288689e33133c6074f15873219fa787c54111c522ce07e80ff11653c0e67e8e7b07a639f26ffc1570ad237fa723c54521d6192c95f4e2fa7f6242a714c8b72692249a6ffc3fd2445371e0ac873d06fe41b26cdc5a3033216b40ce832306520e5438a4d2b8ade4bf268fc7771281189631d8d1f214e143428c90830696189268fc34706a6420c288862499d72e6c8664ce78e1a327a672c43b2531336e33b876899af177c8dc4cd383aa430a3ccc15d02be00843cc932699a33b5c73781431a8d33361498b49051921be4378d5299970a0c7a64cc9899a3c62663c7350a6e2032660c53d01fa19b43dd87b9105221049818410990b32143da4cb98462486a65ac535237932ce2df908a995b118409584c099531c3438385ae8b3308a42cc4ca58452425c2ccc28d20d6166412d4ca189c6517a64fc5730ec1324e909817a9923142424d4c8b86f21d4a642d05321bd31fe2b785450eca30e48534c75a51e437a5cec53902062e72637c1211e6d31ae128825706c931862ee86cb0b5d31762b7868098b307e48a84c498482027a623d3f5083530e62f190830c36046a614c5db2289309e02f83c4982f186c2f285ae85cf157c9f2857e84ab00e412a82e7260d305638d8af10e29021e30e8087080900360069056980b00349fe4be3801a2f8a600c00d27fd2ff60068c6a97ef003460b4bf5801a4f525f9c00d278d2f9e0068c4697bf00349284bbd801a2ef2069c00d01a52f4e0068c14977700345fe4ba1801a309a5cdc00d17752dee00692ce96df00346004b5b801a3012473c00d11cd054e0068152969300349b24307801a0c1a55cc00d25992ab60068ba0954f00349914a71801a4c62126c00d049929160069330947f003498b4a3d801a426251cc00d2589099600682649407003488d49ff801a444a4bfc00d21b9046e006811a8b5f00342d74021801a00824b8d0ad0b3a101236ec3d123be1b724b7c96f1c62109c81a496f884a10a47144969806a28e24adc5e1042232d249fc053040207ec60c493980a608041028b76926308040f98c48917b22f4663492b847a1f5a492c05306c214941a785130e7a10649bb491f83e607fc5bd48ed80a630d460e81f516fd230646088ed156e199455c48ed8cd619a45b748c196b62ab43338b589177164c38a469d88b213b4240466d81fa059a31bc00d072208a4159905d01aa057c9c39337004238bc9b345b586e6026c97045ab86b20d2c17545a7840208f450145a181022e6a123c1a1048d112e00680a527f1028600680a701411086225842080374f7400d4599801a17149b24579801a054c0d343a9801244f21d3c77316310366361938c808300349f38bbc803f40646d9840d2015006e59484cf166100564208826801b00340c688ec801b003449889390752160c2c08636801b003400a801b09da1a7449c401b875223b200ac01f003600542c185810b6a1cf483087990082249200fc3a9003724e40c885790035003645d800d0b5624e200dca450b41003645d801b0b4e16641d383a90b06160431b800d20c21cf4336801f01b61ae448f84190cbd007e00d80d8801b007c006818f022a00543cc80411182256c07e8be68c6f006c31b48bb803622ec47683a90b06160431bcaa70c6d23b64988938917723b41d4818f0b06160400f800d022a006c49588bb127e03f45fa8bf720c1255e1cb927492ab15bc3b0494b902613d249fc93f1296199449249318b5624c24a9c395214d2546056825a929f0dbc69d48ed91da24e24a6cf271a9a07fc7ca4945871e282247bc6fd209123468f388d1040207cc7b448ed8ef21dcc4b848cf848608f47db427f84fe162a45ec0531e5a08fc63043a586c22d2217fc3d107be354a06cc2ff01b2332c2168bd285ff006c1d28cb305fe32a2020c01b074a48d491280411991206e32f86b885b33cb4a0e942a803722f449c818f05b2006c45e8939103628f42a18627004a18dc2da48c983fe07cc1008d2a803722ec45e893905b2006c33b88f7124a063446790df0f861edc47692b1128a30a4464401b92961dac00d8944923f)) (q (ReplayFast.packedGroup 6 0x38ec2d1859b032e06640cd837d04b6037c10f8609127e151400985a90b0a30d434ec56d212116a646b8183016e065c0cd837d04b6063471d893f2826189c01285a30b36066406f821f0c1216a4197881309e224522d4c33322ea242a05bc59b0b5a02dc37885a9128223fc8e0818f0016007445b811301f639a205bc19d11ae060c1ba8197016e0bcc368819b0f7a4194048862712a222dc6c88940816f235c0c1819b016e0cbc832800b003a03cc697816f022a0634465869d1ea102de46b819b030641940cc8197016d16a646b818311660df471d890b032e066c12d94130c4e066406f821f004a46742b79175235616a248ac8b71196249c07e8f509167235c0c1859b0b5a347c6ea9173188a25040c788b306ea23fc37891c1116e14fc47988d703060664005801d022603ec7af8e570f7e09ac4518dd301b646f2459c8b70e7e235c0c1819b032e2454a09825b1196189c04880251b22224c83691750da21ed44598e3720a638ba8f3c6072679477e23b84f6a387251c37e892ca3831b6447f51bd8336065c832825f11fe189c36c93a4a227439419a4ead86f21bd26ead1131281242e724893a8283232c48589210b46004c00e8197212224b40a081271baa068447f88131186249a6eacf2d1d5a109c6ea51ab8b46166c2d689610e3613c4304519d92761de449a4dc783e2168c2cd8199032e182c6e351758e7e0e54836517392761dd44a051138ed6251a602c5412225246e2cd800b002616b400c86ef180a246a8adc5a3179945661ba8af09e6f116427684c09e2b0e5c7b44d1f9a3e24d2469c199032e234c79b8f14974706c45d151538076121a8a8c09b1b21453695792f10ec1452635d861b0d7945160db8bfca2870394023877a8007011c0408002a12b0ae497748fb911608fc47d4c838a32145c8738c83212944f629d83fd0a1544b62a5911aa24b0dfca0d511b8b7e16f43a751178ade1504307911389e61612880c2e3240d43de0048005027943d601a915a86130c5418480f0a1e3057451c9386a1bb1dd451750cf94661dac518436386c63cb2652c39104520a340f0873d06fa329451c815d26c532961be873d072208a49c390c5194942fe73881431a9136761c8835905763332467c8cf1b3942e62b193d299ab245466a4c6b80a631aa461c387118519b629c866c8b6b14f42da4bdd82062f7279ac29b22a531660298f348087010c62c4c61833a318283cc6b120f132b62ba8cac99b70e6466d469d8a821a7284cc5bf225900be163802ea0ff15aca1a4ba186a62e82043c415010d25a62e08968874b0d3c1d24c1980a630625bbc05316ed30ae0298c2a983b014c60e42c586d20b120e4c195039130ce39e8c3298471cf461150718b8209c2831c15d24b541861bd93b8a0bf0ddc8fc4cd582b643da1adc35b19a9415e1c393aa99e7014c6794bc380a62f0a82ac37d27292e861b08ba0a09315cc86a8cb9195140ee2b98ca90ec93ece15d86ce9f6311742414f9586ee2a3a71dc37d1c7531ce0588c729f0f249c4a0859b033216b40cb83ef0dde1b5c5264f698e7a4e827afc53f0336065c4498b8d0122418c47f4f5b87320d924a8c37b12a13cde0cc81971d67234c0f981ff1a4524fe2d1859b270a24fc9f54e498ee2251a71dc64d282531160cc819b18892d161be8b449b8f0cd49f14d2f85ca0cca669c391065931161cc8eb29237166c005801d0b5a065c08a8c44920b4bb42c246dd884e1b72459c01d001604540ce8197068e0e5417983331a5e22cc73c479988a62e7216fc32f19a5060e3cc818f120a060c2cd85ad05be1bc41998dc7072a360216fc799031e06244828183065e0b9416f8a8f121624d4465891b09d2047c1c3852f05ce10e44904cc989d22d2a3ccc9050306168c2cd8013003a16b43cc86f10dde0cbc16f8cc902e6064409b890b023e38dc49690b30e023bba664c8cb031a360448ac15b1229230e08f8cc88f333924482818311d206442a2879909921364471892c8f33064445b836f11961cf42d1859b0332002c0cd8013003a16b40ce81971ed223fc37a8333022603ec71d88f313820e443cc80dd01b62eec10f874d1ebe230c9df91f3283e34ac279920a9c7722dc47f80fb0a8a0dbc368838b1e6e38ec7af8f5a9ed30cbc375890b124e047ca2f4f5f8b3616b471b86f49eb71be44968f510dfa28ec4a34e3b8332065c39985f1043e01a44818151124e1eac71d9053141224b279bc88f20a6437c4904e49920a1b440c18199033a065c0c688b7126a13a4724832f072623fc99280fb0f721ebc3c4814d02a20474034832d257a087a787c54f27013ace33b828e9c7715b427685849c6f13b47874e29823e3282482c1830016004c00e819711d23cdc4658905126a063c45b836f1d660cbc47f811301f638a482a892d0272048426c8e3b1c6e053411e937d0f5938a645b89271c521b6c3dc884122f93ace1b788cb002600744858333026e047c7598ca1124d3ace485811f0a823acc079869d1ea3242c4968e2f25561ffa759c90b0b4616b40ce819705e641541bc871b125a38bc4a087010f8614fc7688eb30f6e08f4a1949058af624140c84f4184ea09bc7ab4f37833206740cb818d031224d445b84e91c920cbc1c988ff264a03ec3dc87af0f1205440a6877700d204744a0821f065a17c437c87330db6) (q (ReplayFast.packedGroup 6 0x241e1d1839f120d303636d847097872f0c0bd4c0199c618221f1c39f0be610fc1f14bf38ada3cda5e1d0d9093529161e1928b0ce625524b6c6270da2449200ac40f002a11aa4b3c42f215243820bec0bf02f9258e1aa834d121525761cc890a92b315142c2490f8db62e72483ca451092126a429c853118f063446648b5a54a34ea429c8b510a62f0c4b0894882fb0e7c1d08569215605f2462c627224922fe2b5838f117d22d65e188530a8a16142b6856b071e063c46288b50a72231c45fca09099e303245acbc310a615142c2856d071e22d43da9053117d22d60c788b5123a22e45e188530a8a161443a892919060dbc47548c59786214c39b815707460e842b5850b0f960e3c2a285850ada22fe504892e916b2f0c42985450b0a15b42b5838f0e6e055c1d183a1031e22e429e88b51076308c1bc8813107a04843a989670da245f245ac56b071e1cdc0ab83a3074214f441d8c230f6a04845c6890690a7214c45a8bc3128623142a088be918b1cd40ab83a30742243c4628967118e14dc52987b5107615a44ae48c58e6a2444462853f180124462b2815707460e842678cc717e5243e2a388bf8b0a15bc4a448b58ed6250a429cbc30ada16142a3852b1c6e12344a188530ad2258c45f8959121e03f4271811f1995214e39a815707460e8441d850b0f6a1f2c87088b521ca214c3b5896c90a7138c42948b5916a294c4884c2382ae0e8c1d0850b182f1f2c0bd4c0d8f8a41f45cd4c0182ae0e8c1d0856509b220345f9c8491735243e4ae90e5121d258e2b4856b12c52f7e3808387024e283a5ebc53710a52f0e27884c907462f0c41f892f17ae2f7c5f9894917ea22e429c80fd08d92fd62b28b9b109e1f2c1bf890b070628225f9c56517362f9e42787cb12892f7e279892897af13c42798bc3125e1594494815707460e846638942978713c45e185690aca25725e1c84909922e6c4974bbd872a242a429c3a307421cd436b927f10a52e6e1d1839f0242126a238c47109fe11ca5bdd23116f31ddc3b98b4291c323847934acd849e2f0a55cc6e5016d034e0698186955b4b6c3758c0c954f0acc96082f3065e4922538cb8d199e21a2522c3a10746203251fc641016d28f602f8886947315143ab48cf9b86233a4d4c5bd0c1d124e249848f1da9262e117808e930700ec9b0497f81a20a424a3ced51dc2123c76c4941928203ec07f89a89283262c07e8acc8413082487a493f8b86187405b493b840206a2000c001194924d600090f09263000481d492d80024122493c00119d524860008c16923700046544915800230e2485c00118fd18de000863681430004050444b8002112a020c00100810036000800c9213000496e48ff80023002479c00117ad23a60008bf291af00045f348d38002308a465c00117bd22de0008bbc81a7000406948b380022e6a3cbc00116f516be0008c328b5b000455c45a980022ab22d1c001154d166e0008a70849b0004126430d80022912132c001147d06760008a3c8337000451c4199800209920cbc00112fd046e000811a816f00042d740218002008200ecc6b037d00668bf875280270d243a686ce8017037c12d40018026002c05b81f101be069c000893b003a168c2cd81990336065c3058e49061a2342005c0190332065c05b8b79000224ec0f8819b1b8e002c19b837515e2392200cc001016e07c42d1859b0332065c30588d080030074000819d0b52063400c45a9816e07c40cd8d81126a13a47c88c63061b0cdc19a837915e1006600e8e3b003223cc465819d11d200044b089471242050633587ee803302dc00c801d1c7623a40008199033631146c085450281067605b8019003a38ec47480010332066c14c819d11e615140c681418b0a03742b6828d07220502000c01d1c7600640cc80b7032e0c3446881f1066e204c19a819b06f21af40008af11b02132403488e9031e22dc1b788d6861b02dc0f885a30b36260a00cc01d1c76002e0cc8197016e2de400e873d03e2168c2cd800b0336004c00c88e911a60cdc19a881306f22fdc5d9892715e20c341c883111196138c47982991a2616a46c0860f09e2470c49681211da116a605b8199032e34e20cec0b71b0231149f641838f2e07e40ff8de2803b375400e8d1f1282066405b819711a207c42d1859b0c1e445c2d48f87124e1b5c2718ff2803b007405b81f10b46166c0cd80130b5a06740cb8dd50e7e45cc6228335066e43941ca909111e60a6447487bd13f62f8a00ec01d030602dc0f8833705ba0cd46ea80b70332004c0cb9175034e037c5bc401d8306066405b819711a207c42d1859b1a3e375488b800b003a246c08c4183830602dc0f885a30b3606640cb8d1f1baa22cc46888ff0b52445c4848f98916702dc0f888b291ff02dc0cc819711a216a417848b3866a0c6451d4183816e07c42cd81990016066c00985ad033a065c00c818311a2344c49880691a3e37542b788b300fe0cd46028a3b0e220e54377915b17ea0bcc26488b706ce235e4818926916702dc0cb819911a207c419b4183830602dc0f885a30b36347c6ea860f222e3e1a0c1cfa1030616a43968e688b5302dc0f885a30b3616b468f8dd5222e1bba0c1c72d016e07c42d1859b0b5a347c6ea91170dde051476740b7816e235c0c185a91c7646722d4cd1f016f063c05b88d70306) (ReplayFast.packedGroup 6 0x182287ac4af21e93c561148f14a24b266455e896715b944660ae9214a22f08b41304f5b8e7e08a47ad4f659a8e3d940fc8f8ea1eb2f049258856a1e30af497750c597a6239a836d11910ad41263109396a077261c8534f87826a04b40104f5f835a1ef27a8c47d1d9d3cde8998ac90dae2b02793c39b0c7e19244984ee186f605641b28c6504521a12768c50f23c13b3e159832c8c731c4c385863888df1b5c23743d9a01a0f647fe48978a1e118444b40d3872e034a752c9710a511b3e22f86ce9caf005c230926c9c93001c08c8a789c77194c37a4e2f8c9a41aa6eac2b91ed10c060e383009b8f10149444dc3810e14a26c8c8b310b136060088005023134e62d486b899a7078c6694d1f89e60fca14bc29703c62eea675c32f0e311f763c287dc999f0ae40104cc78cd244c2660c6530c8602da654c66919c9329e59b86ff15c532963ba8b32863f0c7c365929694f7437c58e4949929229ea53bc62d0c5e29da609c4f31825328e3a090c499071dec3e64c7f9166493a0bec17d2285000e0be80028b2305f42c841c982fa07223c3c17d0f0d1dee0be877a90ab05f442a478582fa1e123bfc17d0efd318e2b48c2295a703ec07e8ad2988b13846604c23870e047c606c0fd28812b461f885e91799291e29f8b8c9483193c20d4949948e068456849438ad22d5a497c11f05cd09a63e187c50f06201413449298ad22472491c37d1215247633480bf21be42a4672490d99464382480c337065104f6030813c91eb178c39e898728b60acc96548eb837649bc8a948cd8a92112c8f248b98bd2308a40fc91b109918965cd80b6894715cc1a3834d214e4cac49843e38ae611642a5873d0e9e420c3738347069a24c499490a68743177435d439f8b7e1af21a0c6010d7905f61f1881f02fa1dcc3bb89491286248c2ad8341214e1d9c3b186250ae6233437c892f09a20e7c2518439121a247445991371e1d0d061f1881f0ee62524491877712860d04339866f0742152c0cb83a3175e3c3c31388eb173e24721d0c3e3103e198c4918777128624a445c83e30ab60d042998c0d0742240421c837918da24721d1c54b032e1d3a0bec34707c6207c3b987771292250c1cd8399119a23d41f18c6d123a05f421c892282fb05f4491439f86820f8c29983a3073e29049e54c39887a15fa611d0910796017c42b44a387c615641d1839f0945241e86f80bf120d30361a083a3121d2fd62a587530e9e0d2432886411166249c88e88b697af216433b870f0e12166c35c4bc3872a1c243b44b9b88be307a2d7c73f214e41441a385af0a521874841496785564cea49ec66f0c49212e5e084590aee215c42584c0926f034442b40ed81da493a1a0c34107c5245e0798a7892230dec0568170920f42a421a48d98aea168c0c348c7845a08ac93644a3824e2eac86c84a2917f246c4988c9f0732179433f48b989ba24a21a0c4e9068122ae04384aa86830d043b983e2911f11642a686eb021e12221a0c34107c520ee2a9921686830d0445c883b111e25244a18865103d223e4a4883b12860d042b988b907462a4c92186d1103e24a446692fd0a5a11ac47a883d20a6437c4914865a5b22a4c31d819710a719cc673484d8ae611641cd85a31782061c9d9884b898e13bc9254341868224ba41dc77707c5208e1cd8711194d132e06680c900410e861cf83a110ca10ba1a0c8b906820484265434187c60d0426588b886830e7c1d185590936213c3e5815702f60d04483852f0a6222e44a1891d06fe31b440fc77912791ace33b907687c70f8c49b44cb83122332207c1c706090f9607f8c0c87c70f8c1f2892f10a6245c26583a3081e22e40aa853901fa11b441e884520a61efc359894914a6253c0b4894311d60ce42a2905514122332359c3a307421cdc2b1883a881f0f8c1f2892f10a6245c265818b119a22fc488894917ea250a1f1c8c707ca24bc2b2840f1292214c48b84d71736213442788230f9628241c588f51a5624f41f18922893319ac3ae440f881e0f9442983a3073e245c49788b90ac6062c466838f0242135c5e1440f82aa207c4258929081e247429f8943118e158c1d1839f0dfa214c48b84d50932211c447907d115615041c7875d0ee2198c49e864b0e9e1acc428c6d12575212e1f2892e903f055429e840f87ca214c48b892f09aa1cdc1d1839f0742158c37e884a87cb0f942768929081e250c29b84c907461b5c23588450f7e063c52988b8881f103c1f284ed1252214c48b84c90746063c45c853901fa11b442287bf129e23ac9588875127a111448e440f9246231c2b483e509da24a4264815717ae250c42989170ada05f447a840f127a34ac958894911d61cdc40f818f1171207e1d183a10a723a944a7440f8ad20e7c1d083e3103e414c41790e1085e24343318665191225221f2c39f07420f944a4840f031a2334491856902fa23d487292f7121a198c4b3417d871605f2207c3e51292103c2e5891c881f214c48b843712450f96429891707460e8439b8c33123a0f94222893d031e063445c8c23119a14f42b5883b0f6a2e1c47592b11286294c71b892887cb30cc48e873710a6245c1d1839f0742063c0c688b9119a055429e856b101a214441d882110521ed42078411170e2e34313809111d6240463d88d900de13ac1f24c338a86238a611c1551171)))) (q (q (ReplayFast.packedGroup 6 0x44f62fd86ba9c5b099460f49c9a85e03824e2c9c50cca2722556cfb91f0609ac71642f985f20d1246cc8d9236d16461bc8aac8b1f1cd489e401d8b8a0072026c04d0b21060e0c1858ea4eb10e493a469f8d4a1a7a87ac4b121e947e61b591f887cb138c1f2493b8b6e24ea382c3890e09316e8f28c5a9c5f0df471753018452270216fc39105bd16462eb8590a2c7134c8b1470582461c1231bc3750c6d146e349851a91a70dfc46952d7927a0de489282650a1e1d44322859b1236307a909c0db02e11dbe07d944086070c0c3b792170872482a8dec787103924be5c38a628edf1dbc49783a6a24b0de41328752925f0c0c3b7886588724b023b7c303125e1dbc872857b0e1a46f44ec8add260213a408f87c50f5e05348928865161d449607e80ff1332449455e51bd8af61c34872843913b613a456f90e1023e1f143d7814d237a2c6c432c865032146f607e80ff13362afc892d1bd152524be181839b0ede490c49e893121ca19141f191c1125e2c3c21c8b1a925f24bc21c9124925f266c96b8ade8edf0c0c220c441162a10e459044418882111c58643038ede0c0c54b89bf0a5e4bb48728a8b070e24ba3b7c76f27b20c0c2bd921516f60e2c872892f18f31ddc574476f98f21dbc3b98b190a5e157c27493190afd32265c38a6e8edf439463c838b0ede4b2456e84e9023e3224173476f98f20c0c3b7492f89d224ba3b7c4e90a5e43941c5855f05ce15fc08f885f20a61dba63cc30318f231f63b989e698f30c0c4ec90e5139a0e1429784e90ef2278c8f58a9325b231c42e189bd2426089c38686e30afe272c199885f05560da463c8c7d100d4c6642f905321be2c9298bc0ad177d245e08e812d029a028448b5303845608b42025301a1c22b72644c533281e21944cc410b82b20e54388857319121cfc1598af102160414a2d8a030bce04d4767476f939a437c56f470d8ab6157c4ed4623970e2e3452b4295a85a264a131d24f0e0e1c343b3839b02b60df446c876f20aa33043a882950a96188c9168c6505ae098a3b7c8d9073624f48db8bc70b8e24c2181c1890606482c181921706061dbc274855b27b215fc43087b725e345c45c3881f8eee29b23b7c3030af62dec274830327b247942ad857f10c21edc3b7917127b22e3448c476f91b2207c3b748d9873602a405180db11b1207e1ba8f27236e09840db81b9045608b440f476f86061dbc8b9c77716591dbe9ec876f22e31ddc4d2476f86ea3c9c1cd876f012246dc13081b9106308b4498430383120c0c4cc8b0d22e2156c29984e90afe20c44308abd0f6e0e9c8b98a611026253c5875171a5920c0e181898522e24bb63b98aa4a2e32a642ad852f09d215fc43087b7170e29444188a8922e611ce3bc8aa0860745c4181847325c31dcc4d3447389d214bc960855b0afe20c443087b7107e2e1c3b98acb14de4f7c5e38b2f0da203f42395171a3c20c0e1cd9171127a439492789310e1a19141d191c106064b764cd8adf16364b5e4b38abea3830de4374875086070e6c49e89310c8a493c38683a309d21d9c33186f90a5e156c2bf885f10c2218c41788010f6e1ebc93a80bb10ae047487291c113260e141828869029a0c0c0e3898901e60aa44bc83790dd206d417951c1971a2e1c8e0940114c947068e0814d259f03f45605171a49e1d9c386917107c64b3c3bc8b20a59f13a43b386630a5e156c2bf885f10c620bc3d792750176215c08e87791346500459552cd86f209943a851b79e4e097a236d1b708d94b263bc8b14a58b199c59052c18ee62c9295fc8d714f14af60e1803b007229e28fbc8d723ed44d69069134857f0afc8bd52bb89de453a955c1330e22212a94cd26f0d794a5e01a80330b56330a94ac57321ca453261bcc371e594a3e385938ca22f02dc6609116927324e45bf527f8e7a4b642a9927ea51319bc05b41e983d24abc2f086b49a6f34dc76381431cbd49fe00c8cc0a4eb156c94c4f819406096a705c603016d30de7c08c369be70aec19643b98bb20ee26f2cde51c1607dc6f94c379eae07dc7da4897845a30da14ac681130e0a52261c4c3097a44fc22c889694e30e14538487d8e7e21f2937c5bd26a1455e2869156a4db0d640788a02a46b45c491a5269a47a097a92dc5731911495e045930ea4a308ac04752498066120a91ad1170cfd3ece22f8fb2a46307bc25f522987d248a27acd09b1eb148a61f59416a2630ef4033509584c2486c32b5045825a42527acd4771eb13ece3858fb29eb30884898821a91c3238478b8f5903ee3eea820d21d09793c1e2c98f068d131a2434f903f0d26411234fc68d0d3e4102912d26904bd488e35d91490d0924e649c8b929acf3a346b381431de1487e69b8d2903f635a290dc2610b8a096a90bc777162d48563bb89e4a42724f448d80b70ce6327a906c36d06d62692905c7771645481e3bb8aa292331ddc56444db8a66136c48c51f9855603ec16643e187c235528f6cac71656268c4b38ae6a3cb1de43bb8b3ea3c31dcc3bc8b40a38715cc97e50d58ae6190c3298bd3123643525d4c50f175147065e391bd927a214c13251aba27e43a28cec91b193d45fe3769256a2eb116425e8063229d45ce2ba839b0eca1d9c847866f1235456e2a788fea2871b6c2828b9ca26f22dc49645318a6214cc4d251338a6614b44ce51318b82) (q (ReplayFast.packedGroup 6 0xd941198bc90b211c36432810d0af647ac3868e0709a621ac49e855325b2252c89286450ce6249c09d8cbf1dcd21ae086886523d61c347038c3b0cee2164269855906ee056439f852f242a482c09084390afe0b9c42f838720a631e45c888d305662d6c05d822f10d649e48fb4c3b821a21943868c3b1c0d4ab646b81709c0f15ec4ef8e0702762b8c08f8777166a252c2748b1d08723bc2386c10d10ca47ac38692ad0ab24cb461d88590df2246463c890d24294cb665f913d8276134c2bd837f127a0ccc76c84f509f223a4339913ca55b1c3426985590a5e4ab433b885917ae1be49059215087204842bf885f20a6211c5c884a1017610b414883211ded4ab61ca81590e7e30ec638893d06fe4b643228e49924e19cc83188e90b36328c6be8e49046530ee269852f240e482c61d92148e1b277c561855f1c0e2b8c48686f910b21c32703cc7d17ae1c36274870c997f048c09089cc94e3048c5384cb58bfa1aea386c70d0a5e277c58e8a9d08721f0263ec777166927d64cf8ac31c0e2c72280c84102aa1402432d32d031204344fa877318fa4ab4753810d1b2213a45bc932d25b218ec5498cbf1596204c132886502422a4c36892d90c4e14bc2bf82e710c20e2c412883f154a2e5465a4cbf8a5e4cf459780ff19aa32fc3de533d95261b4496c863b0a5e065c4328369024215fc173933d10be0e2c0d09053154a28cc5c880bb22294cf62bf82e710c20cfc9a5532d821a4ab46c8855909a64cf2956c10d1b222de45d7854b178e1b4432692d90ee6269c59780fd10ca458a6c8c773166d30ee090838b08720b9a569c93d1b22191484149afa59650f209ec39b02b61cfc11480d501a2417442b813d051916465ed88568167001c00280b3257d043e159810f177e30ec1978590931f2b4c4c780ff135d0426716810886030e1418051ed978e24f492787670bc6099246dc73f07320354114837511b64ab406589350336460c5fb50d582461c047a8d32510d20e144c24e2d835a38b2084c73f06ea2ecc11583950566056c632810905e61b943768be3116619cc5e041098222042446584cb10ad38b639f8375176608ac1ca82b302b631940dc81b71166232c5e08f5110ad245e48b807099ab1b6c9d64ba5a64a45c41be893d0c9a33543a8854b0da24eb44ce45ab933e2e34561423186fe270488a823111d1041e0838ba521a9076e056832f035a41942d5822b11ae01cc0ed92c2973f0d641a582ee8f7b134c9bf424786d20a7c0d08247048a02441a18e2c848f0a7c12345cd88722c72181cb8d157904360868303074e15cc97e92c8888f4e9c070410d821a173421c844716411736181810d0872470c960410d821a0c0c2e6839701a246540c48c550af6478462d924f0ece1ef438384b3096e22dc3bc932d14d647b48e0862716422e7c4d1532d8a964cb41f145cd860604340c491c326ee1dcc11a852f0aba32243db88610b994dde1cb80d1232a04c40958773238615ec537937716f54e163188b3ea6eb0da415580ff26e94e060d982228abb156c2ae8b24a6fb01f40705377833638ba86ad0d515254d5e0679356a6cf028495f51158cea498a753c77314dd234e1c89114821b0c0c2bd91eb021a15cc1cc91c31d4e1d9462d86790cf6234a086c10d18fa157c29784e910ca15fa5cac675227904368f091eb18fa217c829855f21c204340cec77315d50436960843906060e442bd8b7b25b218ec322862706fe154c39e8861104a05649608b95012204342d4891505760064274822f0502101419684ad2015043653c80f325b2189c54986d126a2218c3d78861107e20943fd885f20a64d9c53784e9033a043465a8acb25d61aec3038a32a6cf0e4496c863b0c8a4d441bf8553261a107c08e80bb0522367498881e310760cdc08d83268caf0dec056906b26ca195a0f2c1e505214d961bd8229015a486a634c39102b20dec11480ad20d6486c65185ad0b5231a2716d38f14f1245e3bd8792821b0dfc2a9839102b20acc41d9167021a23fc2cd845f0e1638b2086c3910cea1c4c1488ecf019e245a083c10d020e4d8e06580cf004137c60ea8df1138143162a992d90b124492667c39102b208a40008f6914aa032c0678cce996b2cbc65a8b0a954f1c2c2cd88fe90771cf40ac837f07220acc1b2822f22ce154c0f181e111fe099495f88d70c8a2a9a0cec37f0aa620ec06580cf01b606740b8483b86fe20ec86286750ce223a2862c39105224c7c0f0819c907729e441d90450dc21b9c86280a0a6af07841485351815a38ba86ac19d0dce1b8406790c583c216a414847bd873215cc97a867912621d94383867b0e7a08a41be87bd19822e8c9c847bd86fa0e6411480d5218a145401293870c4e02a43de875711ce06e437188b6a18b0e6411490d523321ef405481b92189322664489a6a68b181c9ab533d8a5e1dcc4d38c890f6e21842bf84391649137e2af84dea677217c99bd05321c22b9a998c00101b638ba3b7c11f070e1dba13cc385038e09e213dc29b044e0e2c1fe866904f5110e5c38443288d4ca608f8c92a64f0474a2f5323a7ae1ed298ec0fb28b90be617c827ca63310e4a234f4180ee087a703c43912ed31061b7890289bf137c6204be18c922f826fcc6030d792ab65568f411c0e09b46fc4c4d8bce3132918c0e100ce066a8dbd2310979) (ReplayFast.packedGroup 6 0x28b4117845300420a7c2fa814d03c21eac3d89053108e22145c892d5093610b437c842721861abc17288c484e7278412382b3072a0de45898b1f04f623d454f92811341039e2a982b306f20b7c19781d516b624549fb9279036a039c09c424794d209cc1238ac513c22b940c882ab06d20dfc54780f3163e15a4870890d28ba1f0c3fd87230599091e56281cd13c209cc4d08b1f1e6a2a7c872837f151e03cc05783690a9e2cc409084d9029a1eac3d690530fc61fec5c88247017628b49788b8101c109ce5348273063f485c5894273934227841398ac516262b948bb8b1f04f615a454f890d0df250f2139cbf5134243941ca873d02b20dfc8bb92d9152650f42c485c304e61b845b78ba1063e0a3a5fad1f71625140e281841a925b24b45fa86410ca21b8445b8926973705545cd432181a2215c1c99233249e0d2c190828c976b0de49194b9b81f60aac11c4b4986f224548418b49218524b65da8bf507461b9c33d89268a0725b492742c5858a1904328913712360b263718b9a858b153ca118bb522b61ba433d892c84731fec3db816902ca0b241668503048608e416249438aca250a978c1d51be22454148496d8c8219444594247848e06844b652df86ca0a0419652d78ca2456a4b6c96d059d4af6267945ea54b0ccc8a58222a50305648b390c4a4ef24543b24df1872237c2881d1030659452e1bf855325be4af286cd14b21b205da1cfc39f126149d61a88ccd86b20adc66643a18cee0e8442c527186fe2a4c98a916287430e848b1c93d10b24bf4286811a959f0ff486a49ab927a0e8c0cb864522c6166a429c85325ad04fe49e8acf027e1c3c4d5521791ea2c7a8fbca9f17a724a458f48ff8f7e05b2473c37d0452097483583990e7e03540dc88e70cf619e45e9851511fd2f7693b92a517b947be21d92b6995302fc65451ed92362e6a8e6d13d16514706534809b1341458e45991cca27b114c266890ea24f1cdc37e845325021d72237c45308dd43562b092fe85db0cbc17644118a6a0ff421b8410a0d3429c3b2919f0bc6261c38d84a72655242e1bc890a8d6b177435a427b887615a413d489191222dca82ad1ef21bd26a647789a89f1315042424f518336097a74bc6490d793a262b783951476429c3cb87090e1e19bc35e926f016d398636b874a9c9315bc1ca8a3b214e1e5c384870f0cde382c35e458f8f96163a704c8b31475381e371859a9297252c1e14dd5a36a0a426bdc5452249335688d86bc990b32145c348f58a7a18c404d8b8724e22e3a131c39b0ece493c0ad908f17a6098c47a4ccf91661da2657d10726710a1e11481d7050e3e240cd4ba3810e0382569c37d0ca616fc3ab4a7386fa194c5d149f5866e234c19a488184520e446ea486fa84a2204437494b8bca222414880cf078924be1fc85df07e5142e00280d6892b0c0c2d5813d021a15ec61d893d0aa6490c211813b1622134c4e78495129644943398ed90d7617f419a4495827a16ac1818c3b0846490c0868b11139e44f2211d2d90c8a31c42a9893d06fe056439f8395159e2b4c7244303827a4b2409e89990b5604f408691eb0ece19cc61d830308460de42c844238a662c442698add02460a0c55e4303987604348f585ab249e22e43b3866f0ce614cc0aa813d0af627d43848b11060621ac2cd855909a61ee43db87bf07461ebc43084f5022e24bc2bf8e891d2e05345f7811d092a215c28580db1cc2108c6bd824114e530ee09e92168b23493c2c8871a974b0484141c28317191e4627f8790939f048c09089ce959f24f489288658b262192538c315168d27d649e8767249e19cc4d5c7091166166c8e0498d925e263407f89aa925f03ec07e8ace90cb19cc493465ba2d2253a311c3870e02283a280c5010f690c0e18189988b5704f41d34295806e382209ec13d03120b9a09ec779027a0a54297810d13462ccc535855909a616aa09ec7790c460b9c14a810d1666134c8f08b3320aa152c59584530ece493c1cd89a302b6243c563813d11e916ae5c387b710c216aa280c84725a910e63da85010f710b9e14a82e706371de44f142e7852a10e48f5862325b22a4c2e1837f02b20434432865b0c3e186c3bc8b3308820484269855f0e7e14bc2bf82e710be4cec1c1838b20a643341b28aa117220c6c83448658ef20a548f58623021a2ccc54986d10a5e11040568a7901e6048426982e722c60e2c1c38b2b1542333c573470d8752449a311c29523c916ae220857e88730a548f0428381f60a0a14ac5ab10ca1c34435810d10ca1c3427485ab2486493c37c87670ce619bc508852f13ea1c6c2c88379125e156453884390afe217c43088010f6e188c14a90d5131129c654c899b157e29c456f49f589d214bc38488b30b360e8c8e0892f0ab227d421c857f10c21edc41f8623131233544ce49f593362afc58d8453121d24be58e855b13e921ae3b386730cde493c3268bc723da0e8c361839f0de9218e497899a8b572194386810d249e1be43b386730cc6284429784e92416156c21c857f10be2184431882f10021edc41f87af24ea02ec42b811d03124bc42d5871b18f21b0c3658f5112320dd463e886b05de03cc3ff486b86ea04748c4814d035a32ba2d5c7670cde493c459812f0252066c5f085ab174a24622c8c7670cde2844927839b02b61cfc36186cb178e))) (q (ReplayFast.packedGroup 6 0x1efc0b88089166105c639b93b4826b04fc09a408998aa03445e480890c761ae209ac3790ece214c3398590825b1ae437185a8821f04d454f810f15ca27840968b3d0dfe2c4c04b80b5023e32743e187c50f6e1ebc402878910262e1c1828b291342138c0ee8a93029e28b436881fd0e6504d60878ae513c204b459e86ff28c22c7a096c09706f202d4429881316622ca486c80bb163e02fc54f88590cee458c2f58290821f27840c88097021e2ca42a98159016a04fc59e82b306f21cf410e8b3102e22a7c1c8883b11a6459c117812d065a1c4c553412d826a04b49b34171816a025c09f8b3d15264b64371859b163e05c40a08299145908761c786fd18dd077654986e90dc616a496c8cb50b3505c62a98379065e07742fe821d044248ac06f8170846f192c49e8c6d07460d1c33986b50ec505362a5814c82cb032c98f414d8e9e1b9c3708d38825f0dbc7144097812e29a2083c1230535025e5628107134203ec0aa809715ca0aac0a68369016a0ccc4b38b2902ca28440688397167a1cdc1c486ff046e465408e8869100604bc5cd423795ca2cf437f83890e6e0aac38c8b311f361c14097880282cb268407d815515ca0aac1b480b5153e089c1c2880b033e06845168237167a1cdc40387b504f605945898091047a192c6cb4237a49e1d9c11b86b1196108de49e924f0ece178c1d1414d820e0642097c3690ff608dc3c1410794d2025c05a8107158a0dfc0c483a113c22b9482b8b3c820f041c04b833322962b1454f8a2d05325152083cac5016a025c1998189020e04bc54992d90dce1b8431d80b70bfa4eba097d271025e2b9482b89e0825f2d8c4fb8afb01fe138c08f93750f660532083cac5016a025c199810715264b6437386e10c7602dc2fe92a526e221b435d4107816a452c04b833315264b6498a909d0c0e1ac45a584fb1f223c8c7f8823d1b5605bc06d8e711c2603fc1378ab0812f04bc4d08a69158a025c51680b5020e2f5c59e83910206064459480d118aa2cc42b186fd09b209cc08e81870a3208e4589824b8c9630fa11cc9a114d2040c594854b01f606841b48b87238214f43dd87b9268e1f943fe8343049645ac975412f94d22b1404b8a2d0342452c19b8f1e820f041c4d08a69158a025c51681a1153e089c05a833702060644594839304722cf41c6812f101604cc62a82a919ba0c8a11cc93d10ca26aa083ca69012e2a7c05a8423167a28b414c818913c2050458f4097816a025c0ea8107055a03444bf911513823154338834b11d208e2156c0b5012e041c0c84231871e08c2083cbd7167a2c7c2b381d5020e2f5c59e818913c20e3c1bf8553158a0e4459480ff09c6324c08e8a9325b248b498a859b023637ca118d053114a107c98680bb023a4c446408df0820f0dfc2a98107242608c214fc44b083509ee4d091c10a7a05b2123c71f0f861edc3fd931302c904ae31d88e8812f091c0c8815b02561cdc05a81f105ee1cf44998a69158a2a7c4d08369071a089c07d812f091a04cc62a85750176033458f85670cd609ec2a584590a520fec04b875d0df24aec263924b21621aea04bc155044e0da445488ad0f6e1e0c3f6878b02ca0ab413e84350126025c8c09165075e1f7213dcb1f0cd6159c62a80bb071a268456281171652411436d84e312064d242658b9d0f6a008c28488a50fd220bc219875d04fa21dc21a412f958a268407d838d06d22cc42b186fd163e19ac3ae88a90f6e2e1c0b2812f162509ce07d827b0299091e0c4812b03e20bdc05a8a69158a2a7c4f08227071a15ac1238b1f017e19ac86f87c717d21fb43c58b1304fa0ff463a8435086e4602123c157071a0da4113837f0aa61cdc4a293c50f8603cc3f193a925b205c4161862725cd08e65628b31239a2682095c0b502562cf2097c0910c96106a095c93d084621940c8924f0e1222cc2cd8df8816b02d459c40e788b221f205aca69221602d40738379246609ca073cac502560cdc516829f034217d4073412b958a02d40958333047203440c48c5513422cc426c831f163e04bc885423982562a7c123910b016a2b1419990e503122c7c4d08b3109b204bc06d8502825f158407d8857023a04bc094814d0506112c3d584ff108e126c1d6937d160904ae56280b5047209cc8858189134203441b4815b0e7a15dc42b8b1f023a3284594832115ca0a6c59890bd026204ac200844b004201dc070429b81f613643ff87010ac209ee14187910f5509ce05a8b1303120b7a11cd10b158a02d454f82470312268407d8155044e0a6c1b4827315ca0aac1c289670ff208e459482cd0f5a1fac36887ff1662497458f8b05198e13ac05d906c84e702d42bb8ac50312268407d854f02b61cf41398b31227a1364594924f0ece25b44c3874f07fe11ec7c84273a556045c72d4247816a2c4c52c81891341040e36d8103269241ec97540e79f26499478840b59a4229a405a824713c22b941c3811f01ce2a7c13d8b130a9e0b141398b3084f718c413d82dfa42e268213dcae5023e0e1c13d8b31111e2ca429a84e3163e0ff421d856921c2324c3e180f3104a4bcc53c427b8aa6047c1c3827389b2230c9e28623165203cc22886eb0911039e4f08f35163d02d61238273163e06444f08f35153e0b1459884d9024215a41ca837902b2043c05a8a8f01ce2bc459480f3020a) (q (ReplayFast.packedGroup 6 0x15ec62d838b23c2439457388131656137424c89a310ea2c84535865b21bd12662af8379021a11ce547811f01e6324a22ac6d308aa1bec15886c086432a242398321190e481a13cc251049e106a09ac279026a11ca190c13d152d04d61908279151204d49034321a5da09e613c82df04f20c8409e8abc864309e4190834312310c8613c82ce85bf1de456342cf8ee62b2a156c8d11c9a416213cc2cf03120c0c13c832103120b0c181427983120c0c2bd827905be0c8c0c48303093204a422582ac8933062409a813309d215ec89984f522e250649058767249e156c33786731166108c3dc87b7108221842bf843d09322c0c5808b0901fa11ba24cc6011799108e69d917284f30624181857b04f20b7e5da8c5a84f330bc0c483030aee1cfc0ad813522e2207c63c8767249e14cca0c866f0ce609e42a482df09d22f9438d88f30d861264079811102d2108c3dc811d240109e63b3866f031245c4181839b09d209e44988777165a303c59a42798ece198c0c491710c8e1ddc5968d3b0f6a1fa435e82790c0628c224cc51f18590b7e2bb839b0e7e056c85e82df08020ffc27790f50932002400280ab02220a7c8f186470dca24fc48d8ce30ce617ba24cc5a3084510ce2808d3a8847215c1f0cb4709950ebe091870109390e5e33592c4871b1bf465343898cd22c92167cb7906f20b3c2d54343a49e153c78782370c961b0c66a86f486470334997432181620dd492787670bc648d218fc379059d0c16048841a85f3191c35e412982522d1a099c39b18aa496c411871102663b3c197847c85bf15dc39f815b217a10041ff845922fe246c4269175195a044446642cfa46631b48f042cda6322e1a161c0b114810afe5088b7a855b493c14dc70f0e120a1e186841a84c70e2c95142258ad60e3c38f875c83fb07f46f141e983ba355a0efc34923f907760ee83e1201907761ed83dd1ab1075e6a68fe707a63f7209fc05b218200fa087c0070a15025e03c8075004102260448875012d02d681a8fbf208e38c47a59038812f02241be873d016a025c0ad810f0452255c06883971e2a2fac2cc828d01aa02a40cd85e703ae018466080d3195e1434a11410f827e022404b8189016a0df439e908f10260774326886b178e2ebc883850f0a1a09ec0ef833503d2043c112826306a6098405185a301e2066c26580df0d721af48988eb084c7056c7b482630456168a112c71909ea006c1128af522423fd2131c0f10996061a087d23d21d2097412f8353021d077e13d8bb30456077c131427b81522f12131c22b0726143428788cb24da03340c341df872648f412f80a91196077a112c71916da13d400d8ff483bf0acc172811524320894191413f811202d40d6809702b60df484781dd0c9a2f1c4788c7b141a1b8c632813f016d077605a8089012e098c885413f8bfa037ca3286ba821f036c0c34097811202d404b8229021e0642096d08f0c9a04b45e3410f815a154c549906520c1025e04b819081670d4c41840978166025c19a80890aa62ebc0ee89e12216022404b8a93016a4b642a990f30c86423c08789511d820d4c498813a820b178c05b40b3811202d404b8191035a02b453c80b325b22a4c08289510c8634bc1328a0300e6077c961410f8112193404b811f021d025e05a8089027e025a112c0111e0904fe39e800120ba033c49a4097812e04fc0c841dd953e2ce414e8a2c827f02d4044910b0c9a02b453c81db24d22a4a04bc0970321042e28a851d24ee414204bc0b5027e02241be80ad14f203cc08589e1012e4f141c58a9e821f2a440ee89d281db001408940b5811202d40769351032238bc5a28039266208a41be815b12ae03441cb8f150ce20a3415f828714e627fa076d10b021e02d41cc808904520df439e819101a215dc076410f816a442c04480ad14f208a44a8803b26ca07040ac837d14ea0e6493f40b5816a2a7c589827b021e268429e8ac515ca043c4d080890c9a0aac1c2837d05362cf439b80fb06d605549a38169033e1ed4112825c85370224326837d10d6081a13dc0b5153e2c4c13d808915ca2ce44d0853d158a268407d836b05560e141be816912ce1ed43dc8b2910021ff42a58771244e47e459e8b310da211643ab86430ca6246c0c8884b023a1204264828284f72ce40c48bd313c108e606d826083bb2be4577892915e505c603e8220816b022405a864d02e22a7c5628b1313c2062443589a1167a2c7c1b580fb0a7a2e343358567071a1ed43dc88a50ffa1d7437e871f16620b3c62a819f01b6097a0b8c0b503ce043e6388088816b4de405a8b3d16722a7c5628b13163e27843348189134214f45c687b5105e043c5988c55255602ec5948ce509c6450a087c53d171a1ed441784d90ac20a0c6298ce4816b2fd459c409796ae250c55a8b69123a2d42044c0b5012e0de46368a69012e02d40878b13026a204c59484e301122b940b8818913420dbc07e945f012e06244d0836f04f61ed43f4878d02aa02d409a8b3d07121cdc0ee80bb01a22c7c54f866b044e0be20eec11d012e06244d0836f04f61ed445280b5026a2cf437f8389232a0e5c54f8b1f0ace12620b8cb3d15ca1bfc59484e30a6a1cdc38c8b3109ea158c091845319b24b544248c111019022604b8813165202d409a8b3d06f21cf40c48bb3134205541b780fd04f6) (ReplayFast.packedGroup 6 0x140c43a89a314d6134c573892d164215ec62d83990ab2134416692c90a9e21243cc86d10e9e1d4c328896d219a1d9445b851700250b3629982cc89bb276c47a89bc89a714cc26943038ef20c0a269c4d30d8d0c0e26e857f092a042c2bd8ac713462a8426983030a6630f436389e315ce1fe40ad854f092a042c4d18577249e1d9c191870f12da44f43a78849032e0a7c22e932a909b0d24a184773995242a4131457fa3ca1256085884d092a321c1814495909a1254085855909a24b843b98303074f152c325874f074e503482781970bf61af2221c7bd259d0e9e2a58baf1d4e110c1d3857f087a4b022bfc54b0c9614cc5d78ea70afe21843db8305860a50ca221c5330885216e37e870115d51dce4268495021612343b9854f0c961d3c36893dd10b24b84229885a8ee7213424a810b091a4f7442c845325c21dcc7538bc70da2216e5ce82ce8ee7042c24a92e110b20e9c04d877317ba2b2a42cc773165d21362bd849516f509160cf934d0489212e8dc80e08f7b03ec07f899c8aa70c3435c4495892a042c8fd44958216154c3de849506051ef608585530a6615642689215060628443b381350cde482c4bb86c7087a31e442d834118fd1b1e09182828aa725cc181834322e112566438343046e272c89e89dc85cf22e4927410b892a15ec3fc82e72486042c26e849525b22a4c1bf8553091a15ec36380af151e0c6c86584d30242212c1ca896d0eca146420c4185830a1ef4a2e8ade8f7b51745738f3514b91b1e281849585ce2fa424a45ab8ce61aea173d1e50af62dec0858c3b015e062490384dd058648541c58a090f8620fc090848d1232207c113836905ce439c28c85ab072a0a6c3b245ab923248540ab813b18f20ccc1558bfe85cf246479b9403275a45ca0c2d45d1515042e2d587bd07424b6454985c306fe0e6439f818902b212342bd82e710ea2a3c320810b063613448658121109624b445989270dea36043b286c7030a4b7a425c13b06663b62424c77916550b9e1d0818905ce4b221d0c37f07411ef68f285ab25fa143428c8b97092916ae2bd8b7b0b5615ec5f487f8888311043de89c687130e5c1c4483b954a02fc592483187565012412c73f0732142c06a88e726c6189c3299275004a416a1d7c4d9075d0ab60f882ac871b1d641c648238722475215fc2bf18b511be29b846e901b15a463a47dd800a1f72405d27d11d513fe1c284fe900714e486d43418c8e0d021a1cc87068520062b192f88ff7165c8f647f9a3c2442a285c0a90a151fbe2af89428fd7167443247e982ba220226ec2c109b9108e1608422827b101c09e4269870a09a23f1c15d1cad1f7600488cc8b5f16bc3b040198e8200623e0c8cf1e5906860d08f228f7b11044e247b38f664f341208d8e8f673d1446f8fbc8de3170c37847b18ab2157c4ef47918c6a4e123bbc38f07162a923b1c2ab25691d5e14981e317411d5653d8a9c8e470e54196470590c62c3237dc70f06191ba62f491b88aab10142aa449ba596197a215ca7d14ee29fa0bac1750856126a373c6d713391b4e02d92868d830b8c8a946b5a83205a2357cc8916310996132837505821374114857b0cf621d49498c5a8cf7125428145518e7e0e6406a8375016215449c38f5a8aa30dd411480b1045e142c130921b0d5e0082132c10b092a09942a8810b190e0b0426e857b16f64bf428c8b9683cb078c767410b83ca30ec0f282c109ba0de42d5867b05660e640859167218a0c0a33dc1e50b56043416084dd060643148bb89ae83cb15ec62d82c109ba0de43aa854f0c8244941178265015e478495f867b019e0792132c26523d508be11780cb0802029404746af819e3332333c36f28bd19362c9859525ad188e827867c8c3f18b45c745ffa14246e22e6d1b520b1168e06f8c468b3301dc9c0459185220a342ed8ba08b1f2d5407e89ac8ab7037c20c452f972a0c341a08d388a5b00d491b451d8bfe181405b41d983b217fc110431f929640aa132c31f092a0b0426e831f01a215ec15f83790c96469437486e30b5232e414886b70bc2099218fc57b063e316a285c22906ea460a18fc189063e0c0a284c58f04c5140698b819089bb14042118321026a15ec0c884dd0716125450487c50f5e3e5407987bc89bb137424a4501a3ca140443a85028a0347948f081350af606441bc8423026a05642a9831b15264b6437486e30a020e5457880850c3e29e449382e516911406246881315260de409d85010a0704f49644501951e02bc174848d0af613d427481210a023614757823d0ef229aa280c57b09d213d476442e7880e0b9a277c2990fdd1106220866b0cd227e2220c9ef0cce27b2211c4230a5e1104190813513be157c3bb8b3510264f7453d905310be17342bf44238882108c5884473a11a46da220c10d0847108c2208777190e2cd2211c4ef08820c842398c870af62dec2808c872416157c86f87c320a61edc42f84228a030dd494980b117c202ca211cc8722e214c4a0c816901e6108c94e877709cb139461c8b088847108c8b844ff844e0a649714473990e15ec5bd90e5190e31e427483770716157c23944e589ca2c22277c441026a1376643921489971a142ed86bc893b2d3c0c84441864204d422084998ef22cca220c77913c615ec62d8813165614b426e84990abe2c8422087c08933)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f421e856d270e2c8c21b8c8f1cfa4c8487480eb022a160c0c68529002e27944b88411098d10f608b8f370cc23a1a208cbe10992104463d88390d79104631f891b168615ac1c7932915d21c2c38985ac8133004c59d856d044a2c240c789a5090a2cb427080fd0822130c58b8db31cfe026c04c8117264210f487480eb097e4744260443d858208945848b2d09c200cc01d8d571e5e01bc0d187d10fee3e8415386870879130e0098c33167510460098b3b031e12141128b090822150c00988e31675104659689a5012219b43dd8829162e10445914485802638dc59d446980262cec331866525ee2d0a1d3c5690ee508960098b3b031e004c59d83a71c6e089216fc11f15d108960098b3b074e13c42b690eb0026269459680fd16760e9c2788225167e2c5c16f8b230876138c7464439811e025a16fc117165a269421c801309c62cec1d384f1044a06344f2811f15d22c8c58b8539167e10ec49482df197a32ec82e8aa28873004c59684e3162e2cec1d384f1044a2cfc2348013165a138c08b8b1716760e9c278822522ba43a403c803b07f2007c32e85bd06ea48921d3c01316760e9c59a84d113ca1594090843909e62cb422984c9031e2f7c4d28ae901fa28ec24c86f9067210ca21cc01316760f8c0098b3b074e15bc21c91bb165910e60098b3b031e0e9c2b782250b0a004c59a84cf134a048459f8b3b0a862c5c21c84699de210ec591443981fa14e426784670aca05cc09d83a9147643a437c8bef18de10e419c8168874f089416242df962e2cfc21d8a6d28320b7c32e809b198a2e3c81b8dff105a11a447f422580262cec1f180131676130c59682251c6e2cd2149cba1052508960098b3b09862cb427983a716860e3c591856902e6089424684d90242282437e87c50f925184507907d115e2a8c22890b90eba2e54212842d1de240f4715805b2252469c24244d3831e2692261c013074e2d0c1128b3b043a2cd42b684f10b090e9e0098225167615bc0c78d2b134a16146028aa309e22cb41c58b3501fa1262112c01316462cec2a185470a822c5c4d28b2d09a227941128b35074e2d0c6958aa301fa0e2c261422580262c8c26889e50ad22cec2a08b2d0a8e269407e8225168634ac8728aa315d20e2c2719328844b004c59d8547134a13444f28541165a03f42788b230ad2150c58b83fd0a2a144c286850f071e138c26d87b5107a4d2469d8ac928324ca4574905d154619ac269822508e1136e00984d113ca0e3c59d84f1164615a4286850f20a6229464e90df083e4c345748aa3017604741c88b9509821be4385875d0cc61aec14986011741134e45787c9115a1e2c2b480bf0cd6098c418843489a3004c0c68b3a899b1f242b591da8987004c59d8541165a12662b28121099e324a24ac013031e2cea237c121217110f635486a30d2e405c80c901b084716f48e343a780262cec1d383e3831a27921d3c4530ac61cdc0ab838f12f61f2c50443a193ca1db44f1439f8e821d0c05b439795162a644c28c6315350e161cc924c86ff17045ea4345868e3aaa1a1cdad047e09046c443218b82085c306431b802602245bd43058aca437c1fe83ad086e02fc85541e984320cc20eec1e903ba405c1ef900a8607004c53493bb15890be617c8a490db2287217cc6d70db6287a16fcb3f14da18c458b42cf8eea1dac5a042cda1ba28c2162cb430ee22cfa132c01315ca293c4f0424d8ed6279a11bc62f0c5a29820cfc4cd08dd06761cb8aa10cca2a620c2c1570a1105d62f08328827b143428b8983090504d602a8138825b180c17c410d81ba031a009c57b021a2dec3fc867b190e2fa478782cf25c21b4499287b90ffa47e4009812d0339004e086857b0ff22dec0098d910cf615745f492e1074e0934273940c825b04342bd87f916f619ec5f492e1190e0b3c0098d910aba4b0478786d10a9e192c42c811709d248b409e9045173a50342289157082e106c20080ab0896025c7c383bd098e0fd43008638821b15ec0868c5b0026126409a812d05be0b1421141358026043424c90e5026a05d418d855f0ef213a44d1931d15cd05d609a857b021a316c096854f0582004c24c90e50ae6056c927839b066605d41f1811709d21ef47389069096624da0bac6510c82246a09ac12d0af6043462d88750582004c24c90e50ae606241bf92d9015e0c6c54786510c82157c07988bf123624c4261839909920612096c503021b004c0cf8175025a470c429813506422afc4e590df0f861edc086823710ea2fa43258a57131244cc182412d9586108c508812d190e204c1d087b114ce2c449ee8b1d059a267a0cfc013033e24f4132810d18da3c3c3258347073d0996086823706862fa459389df133e4d244b387b515c6414c5eb8754833f0b040098c7d238643949038c7905560e1433d82650a6248348b88155268e4c940cf87b90f6e1e3463987fd10c2207c8fc82270da23cdc1a2925d0e6a141c272920a84cb19ec0098c7d21ca31e48e192070ae61cfc0ac8189242a157c26f890d22e61be485e8c9f0eca482c1fd8663068e2034547857d01e651720bac91918fa470c211413d887a136a086c10d027a2c42009c57b092a1fe43bc8013092a0994563410b86e61cd4090815508a603f469d94410f6a414c42390d502ea2e42009c303092a042c3bc857b18b6) (ReplayFast.packedGroup 6 0xf661ca8cce85ff19ec17f83d88dbb04844cf46c7939a264c5458ae1071602d457146b5939e047c4f446b3866a0baa34fc775162919ee1ec8d5907a64002336c77513c519a655591d912a918e60d8838b09b50e260ce838915490e9e5838afd152a2bfc1d389d686bf0d7c46346318ee22c62312c40d1b69100e11580a3011e100c84a422d8ade0d4c114822d20764932311c08918b517fe56380ff136113f613984fd050516ce22c846102310a5e1c882968b631514645458781e6332a2bfc19b24dd15f6044868718b515ee6998fa107ae3e721c6c38d10b62cda2bac43f088a2c322b3c18d0985157e3b88b0a8aab1554541876b150915563b88775150d12de2c9925289673b6c73a81431a9912166848ed9029238f21aed0a50c45075e090812313a906d61ae805305d506ce26c88f6819b03349274131836a1892066c0cd0ecd0346186829e819b0e6c2ba80cd030e12dc25983cb023a1a1c0c480890cee19bc617891b0b62034419983350c0606d446c821f00d201f435e85c302621204243852b01e6052c3d687b70d6a1042098c0df199236cc2c381311e123c5c6f594671e8504c62c3846f0b6608f47d685331f750346337891b0cee0e6c2ba80cd030e12dc25983cb02621cfc0c4808902b606cc06f81d707e203420ebc8d50c0616fc300841b253601fc003855483670e6c2ba80cd030e12cc1e583f301a3130c2758fca819b0e6c2ba808901a2037406d80cd19c6493c0d987670cde235448d85bf24de180426191391b4a075c7c58fd304821d1c24240cda49e0e6c2ba80d1019a217406e81b30442416421e41b381a230bc0c080dd0192033419983350abe087c16882e103664bbc010455f866a180c48d866f0ecd11c61ba836517ee451405484708abb4f448a341c78362071c27445598d3e1a2434c86ab209514d678581f91a3511c61a48cde88d715a40bd43af8362437c11241e587221c4c0f2418b86f21d4c368846b16422cac58a8b330a6a0ff4229856108e2211c1d78ae7177a2d0439b880121aa04840aa89e30316268a238c83d1006156200ac3fd0a6a10dc00a446b89920de43a986d121061cf42b684f10c4e2c845958b15160e14d421b92b7191a209c420846b22fa11c422889a301e614a4043896a8ab3063c4d140b58aca04846064013802602d2044c0130111153e0098ad48a67004c36e4531802627c2284c0131e95141e00987a88893004c224450380262d4a227c013089d13a60098ae489cf004c59444e580262cc226fc01316d5136e00989e089af004c49944d380262cea268c0131625130e0098b048983004c59c44bf80262b1224ac01315b112160098a8088df004c534444d8026285221ec0131459104600989a0859f004c226425780262d72112c013163d06c60098a9e82e3316c97b82c481b3018c02a83f480f701ec100820316fd01ee5c981ff18cd010698080d1036201f402081d520ee0b3c06c81b100f6059c1bd822920ca4c041c88225042a4d8c0c883f50bfe411471b811680f706bc03d8224808306c40ea8041035e01ec10d404187220754167907701b2059c1a48325225606c4980817124de01040658f87111905c60ea817083630b3c83b80d90362176c937860883630b3c06c907702ce4c040ea81b104ae366a0d8c2cf04be06c406c907702ce0dec98080d103220b1433c8e0887c716042944225844a097a06cc1d507220b3c9c3822920ee0f8c2d48ca301b2095c358821f01ba4c0215dc117208a13da06cd30101960b3c12f81af07224e1c114907707c616a450b839f0d660aec770867120ca4c0482481d50d7a08543038217271a0364947912b2496232c00681910822160c2c088f28823121c2088f03131e135c7e54411928239aa1f1c649273d0b3e06d9300858b0b3c1624305934a0b7e3b589a6844b471c2de821e82cf08a49cd906a8133026420882c48133004c59d83e300262c8c59d8099060a2cd42768b2d092a269429c80fd02e608945c6894f02ce2b24536809105860b7c21e8469800e001428580d6844b004c59d8099060a2cd42768b2d044a2c2424a89a501fa13242088b430ace0e3c9948ae90f6a1ee482987af21be2e645518231146110f60098b23167602641828b3509da2cb41128b09092a269407e8b17086e311404882df000a038473e8077235d10460098b3b031a279404c8305166a13b459684c921ca2c8c5748569070e4ca407e84d2860b004c59d83e3044a2c24a2b8b23002604841828b3f0aca026459d843d168634ac2088aa3109e1f2c131443d813213245f3846e860b0c1459144118026132459d84a10df21bf43808b4314762ba2182c121091a089458483ad087e0c1468683c30bca104477b4305844a2c2421f8fab0d0e1a8c3548697205e40b481885bd21dd026600984d113ca2cec1828b170b962d0c1c78099166a2c8c1128b09075a282421e8121063f1f1483e90b8860b13444f28099166a08945848b23075a10dc1828aa3063e10f611284eb16111046334846915450b7e0098b1716760264276822505be2c24596816101fa10f42088a6d01362e1c6bb87b9031a43a43d789e51b06047c5748b991b4a0cbc51842df80262cec04c84ed165a03f40b0822516122cfc222818d1cfa279487482c51dca439416f441180262cec04c84ed044a2c245968b1702c2)) (q (ReplayFast.packedGroup 6 0x12c40b5486f88ba1222348c6911f2d21760d681b70c220cac0b548498a3e118492880208abf4b642af47cba36a46e414643ad875a03e23d8c4d9180d1c3e07d80fd14b5159e2b383c483b301f40ec46718cc2108417c8e788a0b191c282830c8acf3cfc89190908ac3351476a81431cd914161cf93b0898723742618d8d047e36fa261c23d04823cf2250d0071abe0f4c809449f971a03ec78043f787a640221d8cfc91a860f4c7e3406f80de03e21d3c3f710de03e215fc18d01120afa17fcbfb02d70fd417f80f8825f1284282849e820f0ddc956410390921ec41e783d31a9103e626180f9160638dc58088f1132e041c58483730986040c56d8e29025d040e07c8b030206439458540f9898604bc57f856102062c2c26180f90762101c24688f1132e041c584853f0ade05cc26c812102162c040b58a95074e437c1c58c3d0f861f2c55d89530f6e03cc3378b871c1206e452f416b82062c2c26181071a5651ea07ccadb0e0213642b388f1132e041c584853f02460a0c55d8ccb01ea03e41d8837302062c2c489856517561f0c3e287b70f5e201483e8b8702d6053c2508a5f012a011406a877f152a1e54207807087632bf433887c30f8a1ebc402907d020e2c2447889970f6e291c55d83730a7e05a407a816b005602440818b0b09861dd458383b10ceb0a6c51d43b18986040c5858d2b152a13640488aff0ac2244c478899715b61c0409184a1081e053c1d88a230cea31dc52f46758126245a338caff0986040c58586711a56063454a90df13ad19c6a3d810791e2265c0838afd0a7a130c3388813157619d426484ed16062e942b3c56713ad19c6580870f0ce22aea387c1070986040c585890b07320e541cd8adb13ae230c5818853023e0e9a33ac4c302062584585467182062c2c478899712ce44f456d90e51605041e26181031616258457f84c302062c2c4b185450ade23c44cb8671102613b455d8b03020e2b6c51d895312da1c3c5d4932b074519c658084c902062c2c47889970cea2aec42e845316064394338485d91e2265c33a890f157519d657f84c302062c2c43a8a5f190e242c583839907362a5479a89d68ce3259c56d455fa10a045a081c4c3020604be0c689d6820704bc0818adb0eb2415c2af885c825f130c0818adb11e2265c580812f11bd040e3ac885d0ace275c2b588f1132e040c58181210dfa087426c82731602157e4098aba8207130c2b389d70ada24042768b010a8a23c44cb855f175e297c4a787b520a6107c0818a95017e2bfa081c56713ae414c20f80bb098615145d78a5f0ad623c44cb82311446236c08186750ce235ec55d455f960e1d642af490192b2130a47fc0fb158d23de07d93c491e3063c26148eb8c7e19bc35c48e98c9e1af2473c8e70e3e1cac74f48e79d3a1c9475148df8eb21dc442e8a5f25622c1a46dc2910d76078c88d860e91b3143c8fa48d38ada2412467c59b1e8d21964328e7c9177063404448a1a5620222432ce8107a239ea416c8bb1dc920962068e7c901f101423283e2901b3d1c044468987fa20322acc6890ab21a9c3508fc08e23226445090d48db71cd41fe880f16e519e606d8bbe8caf06342be84c10e2203321f0c18107c115469508344837319240dc86ed2509100e02f8f3e82cf1b6c56340d5904a026446d8551104a0e64285873f01aa4d8c84b86790cae059c3ba89a282cf209404c816711b61dd459041678a161cfc1cc80d526c608a4412855106ea236c201847110ca425c0b38091105a15a4467853f11a6224c3dd88290c3e224c99b87b491a71544114873f073220941ba88db0a1603549b1840308e2219484b8167012220b44678add0ad24c8c44948cf904a0262416c8250132142c39f839901aa4d8c114828d104a15441ba88db080611c4030885713b2236c2a88375104a0e64285873f01aa4d8c84b8167012208a4146840308e2018442b89e30a7e18b45c7882d0f7e224a238c93508e123361b8846e86d712fc1b5841086cb0224269408d811a0d92465d39323f1231e27285610986163493d48c5a1ca139245fc223258e086a45dcee907a23b8a45cc949115f048409189d08d6b1ad44e78aec915b165c45d46db8db21b6c5b248a9873e2eea452c5bd0d71223e60c8c1d03f22dda442c545011122061d4807e86870d0c6cb487b84023f3243bcf931f1a14cc700486b8d9e4e2c09c486990d221aca258a4290d718bc3168a0090d32c545028635149521961c892a890c70e4488148618c7e45ba3aec73d0eb9217e3b889a68f7b367c6ba81451afd110e22187bd131117fe56380fb0bfd1bfe4ca86ff13692176584876b1615216e10f8223062e21ea42cc33511a1213e2fe8e0a90933f6476a81471a8900663a99083003238ea27dc4fb19923fca41dc651147d20c67e48fcb07b63f32390c32f0e411d562b6875513bd209e2fa8681033a38d43b8883b13cd207e3b889e6900338dc5ac47f98c1624bc30847d18ec20b123e5cb03132e159409094408f633b5c6a381471fc51ea63408fd91fbe124c4604203885235920fec1fd19f237f40fa8dee83fb07f467881f719dd07f610181fc8f1b254c8a647799e5a509c9db8d288ee70e54162475d8e7e0b121c4c0bf130906761c4819d16811d0e1ca88b31d9e2402179c2f305660cd233dc33522b20cda249c4931fc1) (q (ReplayFast.packedGroup 6 0x3a12054ce431c7237243ef8e4480c7018c7738ee901521ca477c40a9852202a46ec8ecd21923ad2054ceed1bba146c75c4063852205146fd80a9024211044db8063138d02a64608a13156e018e2fa904680270fc407c8865105a05144188337066a41743408012803302a403b8079006a0ea412d80f923ae18444b8822910ca20b4340814500270b5c009400d81122214006801900c6033a074c485217e05140a38cfa80c72214006801907c6022495881dd15a6088c0f883b108ce06340c7837d046a1d14031825d02064884107896701f250ec30988a701d2117423c9231094225c42dd8113058206943e9887f0dbe13ac35f83f71add03a600c8885001a120437581dd01124ac45698223020648840c6818f06fa03a407081af217625fc08940e9910a003400c84810112063c1be80a901d2420c00c86eb001a07744428ad301124ac4111810307c6259c12e943b01f210742bd83b1031a21d40c782530d5a3da458a8ac713460e0c21b853d100250fc4f643e38dc22ee2111c7f903b9040e044800d00c6097400c888503ba2b4c0c792b106fa088c08185a50b3a182488b833d01524d02081c1dd07c6120437081970a3a177c08180f887c7116c92a851d117d088e04492b1110a4b6c37581ad0e76190c24088bf0d9a088a1d8c3b100c600348058d5505db051c772406384ba0064044800d031a063c958837d22520ea409d80630de60fcc37582b310ba0bb44ab43b1803222140068089019f23642414019910a00340ee8ad30112063c95880190bbe182412e833d00c64c8406782b59ace0fe40a281491a1d033e067825d801a096644288e30111033e006888503ba2b4c04492b10032177c304860b031a258443a818f067a335c0319321019e00043908681033a110c4b68e99028e3912067c38d0e323bbc48686b5197e10ec58e40a3886e2c8200cc37d110a1d4c00681dd110a2b4c04492b107e618242ed80cb01f215ec4ab818f262a4b0c1728f031266260a006c88501120df439e800d01c2160484187530c4e190c3298087004a11ec29490ed221e02dc06580192232033a00cc08925620034442837d2106038412c80a90ea6189c01285810e7a021c23d818f0a5203ac32990ed0dea190c05b8019221e032c051825304ba0bac33d868110ea063415a891d073b24b451542b5910a0a2e0c5808884bb0ad41ad80cf895648c2065c5ed0bc205aa051cbed0dfe177c27b911924610066329837d000249d4359946524c5003600683e3073a028c0678935019608a443a888506fa02a4285921b20d6190c6e38752801b00341ce80a3019e24d4065808904520afc01087e904ba0ccc00c813b09e212c4142c3b101f10066442837d01b6486c3a9801927121bd212ec0a3019e032c01087e9001a0f8c1ce893501120df44ae822910ea221439e8bf717fa0a14145825d0fc6101427b852908c61bfc19a86b308d20bba37fc51d17d911a638c82e3071a3f52232cd4f1dba050c73b425d81461fa41ce80cb04520afc43a808925620df42ca859d0c8628e412e8bb112ee06b409d860b11b500361f1839d0146033c49a80cb04520afc43a8089031e22141be873d022e11a45fe8021001a03ac29484050c3a28e44bb825c87c71604044401986fa0d4415a8018873b028c06780cb011221d4958888509da13cc4a5816b15a618242ce84050b0224d4442837d0e7a0e72051c089014613b42798c27110a0224051837d07c624d40c6873d01ae022c2c0839c87c722140b58ad30112028c27992b10c12167443a837d0e7a003c20280db0b024e1c1cec47b0ea50b5e22081211181028e442837d0ea622ec1ce80a301ae017c51b803f01124ac4491868112fe043c368888502d62b4c0518089124621d40c792b106fa1cf406d8581022a4e1c84186270c86101429490ed08a2119437a84f1094e3b3c07c8f0305ae050c37f893307c63bba37fcf9f07a63b121f1c4c9162a0f8c07e8b2a87c71bfc00a89ac85af34cc499818a814722141be815f014608ac12d8f690ea60b5c00c439d917625fc04492b1110a0df439e835306aa0e74051808b243616043a9852921da119437a84f109564194308816a873b22ec4bf810f01ae017c43a835502d6203c1f1839c901f2214569808906fa1cf42b790830c86235420287610a52246c97443e392d605ac1aa83e30dc60224958888515a60d5443a818f0e7a045439086110c1613c42ce880e93072cac07e89a287c70224442816b15a621d439e86f5245a1b1420283e292ff005c00880d692ef147c20280f105d248b2111c51d044525c60548970835f06bc4b8d0bb021d25b66b68d05028a34424b5c88506fa1d4a4b3c37d042a14743218c9487f33a3472081471a0107760ee83f901f1258e72f8e631ca237348648e6692af03e430881dc8d27111407c46918d261a447c746938d561a4c7f4495192921aa43538f8e929f17d44a4cfe50d5a3e4a4a1cfe50d2a3fda4a0c0fd165d24de432898d0bfe11147e449338d5a1a5c808492d937228cc10e8a28923b245c48e89278d2a1ab478d8d3f03ea3d7248ed10112331a543568f96922f0b648808f649227279c59b8acb16321ddc50c490f81124ac4486c9e302422cca485c7772785241658a89a30a7a05a4480c9e316660ce49e248f1973e2fda46fc2170c2123762068fc891b7) (ReplayFast.packedGroup 6 0x40aa0f3c3fd044e180c300843d086e0a64124419f8b8252020b6c4e509b214fc27384f501fa067c36b8843108a21042da87eb249e1f943df889f09a21c240b6874b061a024412082450f650426044841102aa134c39a853f03ce136c0998e2d0212139463984e709a2067c41e8acf04491f4e0ab90548f97223c48f88ec8f530fac1f493e28f1b0d1c8c8476f884a109c70a47538cde31fa3a7c4bf0db2232a39dc5d1084a1a6428546ff872208a48884671822e19c2379caeb0ed62ba2370c1f305f11b7e10088688d9b381c28e46bf9c1219bc4a9426584ca12fa359d1d902d51a760008f068d2316f4a28450b8a160ed2224d1050891142e40c883707cd05be0b7932089270eb4097431f8852109418f907e84eb09d4249826f04d63afa249cdd704da378213aceb51d9a09d46ec4413928e104c7ec84971fe9104e248849284b70acc1ba93870452142c8cc8391003a096a124c6350a7609243f384128cd704840c246539b0e2df4844419f81fa067a075d3f105de03ac60f4643874601bc481461f89e22392124c36f04910dc61b98371130117e682983ae82ff11bc0d884e709b6089427286d70a6e055c1c587ef017e0484229817f0db61f0c268883f23fe2a3a209c09b0c6a104a2fbc76b0131041636181048beb0d4c9b783448be70f4480945ef8f821ecc1e784c28aa30d4c1a385508b633ebc7be81f31e7516864708c3707b60f367ba8fa303e63cc2038c3cd00e1113e1e685f888930f3422443e7879a113a1dbc3cd076d0ed61e683b487670f341d940f987ce03e2036c06d01f110fe21f80f8886f10dc07c44eb89d603e21eec3dd01f1135626a80f887af0f5c07c43d587aa03e21e9c3d301f10f461e880f8879f0f3c07c43df87be03e21edc3db01f115ee2fb80f88aeb17cc07c4361a1421f2a1afc36106bd03360c680cc830b15a40c244698bb211a22b5c53b0c3d152e03e91a08a8b4bd43c643e38a960f8a211c6b108450dfe2f0837e8a4316943fd434f910a44920dac34f036914762d880888a372214a1144e18ac6449a118c56b046112861cf8be2890b0e7c4794479a0e205aa234c05110e6074a231c76b1649111674888251af103b600880ec88830ea4379441d89b612fc11284e9082215a43b743f9875e136a1fbc10f12fe04521d8d14f08b241021d1c4e101f10e768418ead0e9d0df602d9308865308fc2dc826b05421fd43f988790d0614820c0c181007d0b5e26984db112609768b483ae84a72fc419940658bda019434e422d82d6492c35d41b38bb6151488d858109e61824358874f074611d499541af9e5a351c0ff8f8e831701dc03980208297015444040cf802e044a031c77115490056004801100fd004e0cd8f80801b13cc23f80f923ae2192000c00d00d202240c792b1110a0df439e80df002613242c0908310ea1d4c32180cf0002005440989a311fe028a00ac089002621d4958873d06fa221400680df0b021d4c8418643019e000458a818f002a096c01a878100c603e427b87e3215e052c03981ad126e4c54856414b81f201fc02c88651f9210dc2c74063910a022403e818b26b1005639e837d110a0224958800d01be004c2c088750ea6420c32180cf00021b443139387031a01a40c79303045a43b4660801509e2018a00ac35f08a208a43409303162a132407c84f70fc612ac25385ef00ae280c01988650b1e005421b8ab316ce19ac80840cfa70e0fbc30888df00ee01cc12d8a0326061f8c23d84f68003004c006837d110a02243a988752106194c321858101be4e1c0c6873d019e245400084ed09e61b8423d91d701f227fc981840504b6003c00b878102720ca40d74001801a0df444280890ea6037c9588001045a052c12d4001819e0df444280890ea6420c00680dd01be4ac48528681262a08a40009065034b0cd44a840cf86fa221404480130ea61b4443a8581001a037c9c380dd031a01a40c792b10e7a069412d8229260608b423d825300fa13c442f80cf0112063c0d9425386fa221404480130ea6420c2c0800d01be4e1c39e8875034a096c981847b21da33041af92b1045a08a406e818d031e03e427b84ab094e17bc02b884900ee00cc43281b390be03f404492b1104e28a20d7cfc9105a111435a41a586fa22143a9800d02971e044a841038d22250a00cc941134d004e044800d256221d4009807d003203e2051c9a3162a2b1c29e8f01287100662758019162a028c80540198aea402a009c0892562063c0068069031a258443a88850b0a15b400c806310be0224958818f001a01a40c6896110ea0df444287530da216142b6801900c6420c32980dd019e03cc07e801320e64e0c8f98291033a2c9c0d98b2e819f02a426c81510f561eb4829883f100627744a28b2e81531dc459b40639656260c48287b90f5e138c0a84019811222142c2856d06fa420c32988d90ea621d44b0800d01ba037c0c68069031e4ac49248813066e070412d82290032268c58a8ac70a7a03eca1c87b90f5e243c0a540198d021a444a483c70c224e0c8f98483079a2e043d48919155a3fa46d485a11c21004e00680df06fa0224958800d12c200640c788850e7a004c02a832b027604e45e683f100023ec42f280631306209c1ce4063833a3a12009d387046a004c8eb8059236a3cfc1e68ad10522018c4b180a905ae)))) (q (q (ReplayFast.packedGroup 6 0x10441b282f101e6044466583e119550c06179857d0982195c1b282bf0ece493c337830121fe0cec458819f189d0cee37681048603024c15f8c2f10b210f2179c09306ca0624208853f0e9e13a216ad29f26c21af213bc6bb124205aa137c21b044200ec97d408b88920ed2041c08b01064222120cec70d4e3b2a08dc569075a10fc26a8c91023507360e6901284771ecc00f8a6082eb183c41c817484570f741e78d5283b718441768612839b0f746af41c9a67e1bc435e41a38a7a03f41d18a530f761ee4414884108d905fe2a183ef0b0a037c28c9088825304a430882ed0732184c2698760825330041768610823715a426a8121075a04bc9e0842e823324f408d41018242350207bc569023e37a487040a1823e136a049c31b0312042200dc1a30202046407b83650e8a024c32b810906ee006c0bf86770d6e4d5c1bb815905660e548b3867702ca0cbc46b812919b6145c286810701b602841848290825322cc65985c105e5006e049801b09ea3f2a080c627020204a40d1c0930cae136c27384e5118613a2094c0f706ca233404986570212136c27384e508de08940ab87ef0a6e114c36b86db0e96134405781288203040408c83770cae024c1b280f702fd05865788377021104661b280930cae1d142a7866109ea006c26d84e709ca12fc09080ff1df61c3474d41018cae064207bc0930cae03dc29884f5003604ec76c8333066a06b475781f105823b2411a8687020210440568d85005a2eb40d141018cae073207bc10901ee0d94049865706f631a454784db09ce139411281b109a2114c33540f78212024c27a83650e8a195c63480f709b6139c00d8225036202fc36b8e332522384a07bcc69027e31a44bf810f015a0dec0ac839502320b548ac81db17c231941158a370e85024e1b291c304de024c20883770cae136c27381b10a6e1b5c07b80ad17c20ebc080862709f504063e288050f86226c3a5833b21ca02cc2749065023e0c0421e40f788de233404984112386139c36b85370cae136c1d787c311361d2c5b9862728b21342049c4e704de195c26d8161021214fc1b9857309d208941c386d70ff61f0c3e387c90f6e226c3f6845511263d343a5809101ee040431392fd036202fc049846f06ea2f8427d409381260904319862b0476072413b47fba5fa0eba27dc0b304c109be2b992fd0cae1d142a7866121ca0ccc27d8f990ff6385c0d8826b04de3db47fd886d255e42349a147fb821e25fc08c919b1cf23b7c0a180dd1aa1195e92781890cae1044084836506e6139c2748f1909c9134e2ed925e86db0db426947f58fea403a3fcc3c72032403c1e790028e73083491f45598d6e1564260468d805207fc0384605a042400c1e8900e89271a347cf424384862982176c49305da3f222cac7470131155659080bf13c50ee634b82a4874b01441dc42ed8ff6086424985c10b7a07c479684fd05da403c44587cd0d061552176c2ed074a124c10c91411aaa39f40a18ee485db1704249821909fa3cb43fd820f0b7a18140f883d72016403c6aa8f7111161f3434180432022492c70d87390bae40548d982ec87af402c6aa83d71ff90e961d285c109263cb40f887fb043213f42de900f11161f343418219092615566aa86030b7a124c2e0821909fa3cb43fd820f03e23dc402190111862099c5c1902f0d4623ea1d2c605230a45042de86030c0a164c1d2841b287642b4555862317e605ba1d2c6030b7a124c1d287f90b290e9639f873d074a22f42aa47f9892632322cac6050b2a164c3fc47fb89263e7a3fcd43b215a51a425546a58b7a16fc406468b8fea1a943458fa6892716f42df86030c463d1c3d886030c4616f42df8f470c0a1fe431182c50ade2c8421b8b15031a43ac20d84c9012251644d188930f6a414c42382c50cda188c590856921be43845508ae7070a439437c890d09262cca3fcc6231e8e2cfa3fad00307a6356a3f5c9df023e2b8a3f4c6bb080605aa3f3c07d26690e264cd838912e50bce17983368fcb4fa476747df9f92350c1ef8fcc8f631dd404c479194d628bc59589a30ea70dbc32147118242159426c88f701f61ec4139833f0f5a1c7c9d143a18742279a387cd3b0f72210440186d10a39137e26f90128df722b441c408d811a14a2317c3dd203116e62cf85930b120e72287d315228d140e2dc900e89fb4a0c6aa44dfa00e0f4c6af44bd8886045c79b8e78892b3f3c46e8da4846f026411b8a6b06d718bc3c88b14864726cc07d829995ae03f44c8425d8e1e260212bd0cf00de13ac6ab424981321dac58c42458ed600620f2c1e501ad079e286850f223e12f20cfc1b108de0a6421e41878fd64334384855282db180c5d3413381220b5a094c6770e6a1c442868cdb17861bec20d410982120afc0c84109872a10440848623025206442bb8089092a43943b3924f05ce095c26f87530df2136427e811d030e037406d829b0a0605ac3008244825304a4208810909b612fc12e8a468253188c208853f02120dac25f8a470db21ee43df878911464394927874b09ca1be431384d924721cca084c6230322042420880892832134c23781b1044e04cc0b6812906461fac3b3924f05ce08943a98709033e079c06884d083cf493c27284d9036210440f3816b048a01f404b843d03d60324468918910ad091621b83ad09f2) (ReplayFast.packedGroup 6 0x4a131c541002509862b78012849f15c400942478b0a004a112c583002508862a3801283eb150c00941cb8d3a16220e4c01312a6186c70441c7a5961d820dcc581002506c68dc8dd4833f176c05641919c6e004a045c4250ba2022a0c7c0130a86176c46a904f0cfd063600985430bb60d720c4c9650025061e0c68012830b39d40bdc495131905de1728481236105ce0c7801282cb004c2b685eb0bda131a0accee9204e125c80041579d023ba40a290168283016479f4133851e100c146412f878a05aa093cd1f002502b630882ed0c11004e009862281433acc78e409380ae4132044c349109a3134192408591a24d6482c401b8c063a5a009c12f00260284056831b0cee022409381b1003602141b2809309b613a411284bf09a20db436c82ab017e14ec95a84e50266189c3a585f9113104ce2b9866f0e7e1af43018607109e24c448d835106aa0d1488e83b121ae11ea097c0a1015a0c6c33b8089024e06c404283650e6a024c26d84e90c7212fc268836d08de055c36c82ab044e2242009c127097e04cc056831b0cee02149578127025e0d9436c80ad063619dc042843d038e089404481270362024c26d80bf066204cc957801b0ec613947b68df50ae611640e486c3021e25fc3b282d5068e0df40094133810a13a2050c08509d2049c056831b0cee006c04283650a9202240d887350126136c11284bf083a0ccc0ab80bf06da0aac3b180a102b20502097c1b10662059421e4127824e02b418d86770cc602141b287350126136c27481b10c72089423788cd02ae089c05f80a104c61f0c3e387c50f061fb483e84ff04fa10f417d813309ca231c26c860700fa04bc1d583f4826702b418d867703620214274809309b6089405f8639024e11bc11386630142098c3e387ed04fa072c0ab83650e6a23343e18783055e0ac426b801b08ce1234099849d09a104ce13187c31136089c31a83fd030a2dcc30c84570daa2152093c0ad063619cc33786770036021498b84e9026602dc37293f10a421be4272809309b606c411280bf02ee1f1440287af024e1044044840f0ffe0b5c21e80f301221df2099c31b00364c5c20880ad0cee024c044813317c105865be8bfb0d79039e68e81f91e1902b618d808509d2006c35c8627004a1aec2de809301120284056860709d605840c8854d01ce139409d84f90e02099477e8b4f0935058635d80ad0c0e0214050801b0d7216f404988eb233a04ec0b08501066505960cf8ce0815b021419a801b0d72189c01286bb0b7a024c0c8854d015a059427280e781ce327c30e891a82cb13a404984db04ca1c0495982a924d502b600d8085012602b498b8a5511d61544132893109c905862c684f91db1050613184e504d2039c7608e01080200fa084c4cb0d7102be1b490df28c2091c0a04085863605cc0448099119a1cd423781090126136c0b281b10716089c04284bf0db20584331822507f202fc3e987c30f8e1f14154889b0fda1ebc5b9827d09a20714057829b0e46231408e8093091a136409f844682c3024c26d80890132496c27293c90f86226c0c340858212056400d8bbf02c235f404286b882cb04241ca801b0cee05940bd84bf056619e45df93110522029c82f81e114e200820bdc08921ca139433b846f01321b640bd818796e6061c268417b8582024c26d81210aca022404c88cd1132227c82987fd02f62e4419f80bb05964c4418141738636006c04984db021231a498b80ad0a9a29540d88911071603cc9e284e50ae6496c2d9867310c2106c056837b06be09820adc5fd0b55028604980a109d1033674f81fb1cb103267a981f51a65024e18d82f30afa130404982bf0cae15dc617839b019203340c4817319c6493c38d86e502b6152c17a858d07c23d9c7c88e1304d606c20adc2f30afa130432b8093057e30bc06480cd031205cc92785770736338c38d82b70dca2f940ad84e50c1e13647c88fe30676067c635824f05863fbc268840d1b5505ce15f817309ca13640dc80dd03b906e67b38f911fda384c0fd826b089905ce2be84c102e607c42a58599044216341f080df1ece3e447f68e131b56173c9014189812615f426080cd05e603241b286570312104429f8373066a06e41f08857023a0b9c034879b00fa16340a787ad11360c043138bb70e950c06049857d09820cd417382190d790b9e179857d0982195c0dc83e110ae04740498335019a03240c4841106ca0b9c30383010b1a161a173c2e7074d0c061cd857719c6493c85984868373024c179857d09820cd406680890192195c1cd82bf185e15dc08890f70fba1b047a0885723ce338c92780db0b1a1c6c859877d26e61ecc23740c981260bcc2be84c107320cd41808657057e033427c80c9036e01e408890f7033e34c476081431cb50326049857d0982032406684f905e60e6419a83010992195c0c4841106ca0afc1f08857023a332c07981b9033e428c3c78f8f01b2159c43b41b9812615f4260857707360cd432b873f02b606e4161824f01c22f441d7424f86ea0e6c2be84c10126056c5be824f17d610fc05b871b0cde2f0221fc5fb0ce615621d7c37508e223c4981847a873315f42608093019a13e4303807d05ce0fd2064c0c910ae03345ed430181260afc617857d09820c048f380cd09f10c06049833506010cee17986570312)) (q (ReplayFast.packedGroup 6 0x99413484c902e61274406937b0da213ac2218e6489d705cc22181731d221ab45638b2b13461e645994487800222140c28269066e05cc24e93bd1cea2534210418584d201f406f817308360cdc08b818488d303d46b58d3d0d5a09a459581731346132407e89031a060dcc24e809888c7083c8df443d97f6106a07ac43d0fe9026e0c980f5013602543c287d5035506b613e81c30cc2086c7d9833281673d7c0d6881101661a1221ec43d1ab6408490e8eeb08c6050c7414463887a4084858943b08c6356c807841b0c5e09f40b74463887a326c6ad90210bbe50ec858800f201e18bc23184050c421ae4056446399320894255443d887a356a1e2c3c5078600449ed443d87be403a20ece8107a239ea1eed027202a0f4480443db810213e21e7d0151ac20f4c80443a38d760b12190c13b168e0cca150c3371d9e0cd2126c7e5066902be59b8a9d133e277c5338b1d015e2b0a11dc99b13b61c4455f41cf830e093404c41cd8bee2cda0e2cceb1071055e231809880ab13ac02a81cd01ba387202ac1cd00aa020c02c823b09d6055c0e2803500fe07c40e78db3010204948e4901a839f037c0e641c582ae13ac02a8fa104d6073402481c51e5e168415085c9039e1f6485a886726da405a150c055039a473c0414055839a0f1c0e6805505420c8411d84eb02ae10747978fff03e6109c2ec920510cd0a8611d84eb02ae071405d80550bbe176c20e82911bf625bc5578699203508ee275900a839b01540ee84ed0455055e02a81cd02ae3dc41ed83cf1eea13b47b7415784760a841ed80550746055c2f080ac82af020c0ab85ed0e723f321d1c03309ea0f72150c23b07460a841eed09b01050a86104805700aa178410884f50c1a23e400a8031006616fc2bf87c1090e299211dc05503ba032c05641cd839a426c7b941cd80aa020c1158f7321a6178410884f50c1a23e4018926f0836007c2f78a6080ab13ac27882a1039a037c1ee8e1d00aa13ec11d8f730bc21ce421e405589d6073406f8db308d2020402a4469839a037c1ee84fb0476008c1958219087901560e680df07ba13ac02a85d91ffd01560e680df07ba107427d84eb030e11a47ff8055084e36cc44e920505ee07c400a813688d3073406f83dd083a09ac275902b08d2038c00a81f11bd911a627581cd01be0f748158dc1083a09ac02484fb00aa08ec0c38135026e123417b846903a610b43ec90390f3e1ac43fc801f189113ee275900b039a037c1ee841d09e20a84275823b1c3a36cc7738fff0102109c27c8f7300ae0824108935309ea3cbc13380230066064c00180e51cfd13e6213804b04d6227406281230f4e20641d244f580ae379a0e6c4f1047608ac0e6943a89e3106421f80df045650ec11d43dd8476106415080e1039a4582150c23b01ba08ac0e68a3c818309ac04080490d0e0304796823d11f6286c80786b1202103061358a8d042e00d411a832b05423b9406087f284af40347b88e1b04d6169a11dc08303ba07a602c84d0839b07340f482590bbe183c27585bd0b8208ec06f825683d3439419a83c707b907362ef84f109ea13e4872825902e613ec27f81cd03d212f227fc28d0a42213c3378325214e0d441a393e9042a312a27dd321215913e62758259013205cc343901d1f9613e479b86e7065e096404c81730e2e13cc08e836489f307c47d0944d1f96108c9b98219041e406c11a8d570fae3dca27ac25909e232cc90e836489e7091466544f1832250ea276c5df015913a684d91cf043d139e44a826b03f61f6c3fb88fc83fb15540fe44e5875203a2094c1290589136e192833b233d135e07e88e6815f03ec05742738dfa1dc448689a304e62b1a26ac7711649134e0c883c4899707740c8812f184e05aa25fc001110a05ac26580e1045a12fa265c173000250bc265816b09a3472435d44cb910a50bc0b585b92159130619b87de825f00040b980e1285e09f409744bf8b7244e224ec8850abd124e34590110fea1a2c249449b88ba13da240cf712022010c6aa447191a219c2233c467200e0f44812446f9f3e3e8c1e88f9c88db0f447744467a08617cc819408f81be0374047818a87ab23bc856408387aa020a20ec41d1f4110660fa84190a32091a1ebc187029508ae1eb822b1aae0f5c1e98ffe88af1dfc3ec81d28477097c11d43d588ae0f6c1ea4457a01a0f3c80042f5a4b20bd222ac17d1dc90f5604183d51ff9039e07381ff03e634b2226c0071d4911260fa815f20cd111e33689e4887f0a3415543dd9f92350c1ee8fca839b198479b81cd203910f67e58fc9079e3f1a20ecf9f079e3e72041d00b1ffe0f4480b40138106004a208c8cf002505fe0bf8012881f304c00943f9a10e004a1fac67500250f86329801287631afc00943af8c3e004a1cdce4b002501960328012836706cc00943999b0e004a1c2cf8900250df695c801286f73824009400d801a004a1b6ce4900250da646c801286cb234c009435f8cd2004a1a2c75500250cfe4ac801286770e1400943319d12004a192c95500250c6e5228012860744240094301980a004a17dd24d00250bd697b801285e734ac00942e78b96004a16bcc5d00250b2e7238012856f258400942b1a8a6004a157d44500250aae8758012855328ec009429ba112004a146c56d002509f6276801284d313cc009426589e2) (q (ReplayFast.packedGroup 6 0xcc441c860f0bb61d8415143db884e020444e43318a420cc42a3900108de3dd47748db507b6387a2a3c3d108de3dbc0fd90ce8a83192494c4521866a102211fc2690a1a140c04d807f00ae09f412a8009047e16f4237827d013609a4286800900fe015c11f878f021a140c2de8243144a10dc513424384020f3211fc25501be03741eb81730d7a428c0868521012a36dc11f8a61086e298a04ac23d048629844c080951eee3bac80184f91c4114866cc8fa504871034121450388aa1c7475886bc88ab1aec4d486b88183187432f409b8012143413e82690a76026c06088390c1e176c19282a3849210dc0ab40c184d20024060827d0a1a14ec04d85bd0b7e034612e80f4818309a413e850d287614ea04dc813225a0cdc30785df01a1002600488130a810026286809b04d209f429d943b030e143404d826904fa05cc29d80090a820a8c0078fc9066a03048c4831121a2016c15480e1219e02e403782d917122b32060c335054609a47cf81b901820ec415485bd0b7e17048df80f509be3cb416c8067047e1d1c06d8331140d0a8e7e48187001209f4131833505464624868813922520aa44378917219d0a8e13485411f3e06e45a380c125fa0ec49a985bd0b7e17042bf80f509be3cb416c8454801306e413e8269001200141d488871f3e150440981110182334497e82a3066a4d4c296923107623cb416c85bd0b7e03d426f8455847e4daa151d2fd021d030613e82690df6433c0e683cf00de343c24b8d62813709a413e850d04aa037c06e83d7002a14840b982a300fe069c8d78023006a04340c9900d0a8e1ae47a880c10f82140c0d9809314c22604179844501f61bec0d587cd0a92026c22a8e27009e377a22ac09508a915266dd8d831b8a125c0e645478a4209a480685470b7a483a2a3c269054601fc13e83d70a421504409900d0a8709a42de88390c1e23bc661929706a60a82151c50d04fa09a402b82a30183037c06e86bd0d72176c30785c1021a3e7c6d88e1b1ee200b40f980c085473e7c290826904fa03742868255007a015c2a08fc9066a0bdc4098687037240342de86b10c1e0ec455685c911de08d41518f7b146a055a151c1d30fb61fdc151425580b20952290c5210a830cdc7e445218be2143435e8627004a09f42a085211026150c08693f504a2433c33d8fc88a8709a42f8850d0d7a150413e85210c4e00941eb8ee50a8601fc7cf80571ee2003c40982c101be45240dc90cf0e7e3f24202833523be0bdc87d913b0fe224ea2a1c8130582008c01a810d1f3e24ec3e68fc90d060cd417b913b1ee2471415490ce8a8314342f8827d04d214ee35986ba8a4309a42bd450d830e09f4134850d0a4215d4134850d0c22403229bc001013114c6515812113711486308890d145e01bc2bd8d6907ae3bca286c531059a14c404c82690a1a1a4c34f450d84d201bc29083370a62061c13e84c91666278c486814f1a8215ec3d58b410a1a414c06a93c915411486134861104d214843ef453184d2184440984cb066e1482286c2690c2209f4166806f0a1a352c290c4090a2f0164269450d866e204c32e82370c22061c07a846907ae243477f45019e3e3e2c7e986e11ec113fe69283d31edd10267e683d11f8d0aee07a83f90aba09762ca84de84ab45848f486ba83c3029c0b98117097a13ac05281e1131a39ec1e98cfc83c3029c07a8409086e13dc0f0828d097a13ac05284c9044a097433093150b7e0004841839d015a0d9c1a686c50e1643b435c84c72092047407082550576260411f84fb9e560f4c68b42bb8506517c560425da1ca20340ab41e1814e12f419980d19a860f4c7e340a5814e03d4a2c841b232e02940558dcb25f613dc0688f87066639ac78f8167847e0972068c0a722ae07d427b9197083602ac97d8dcb209e2ea426381db0bba1ae427d80d102ce165c87887070c1e112c982810882cf17740ed84f7109e02dc837850f22364bf494a816709bd0346053915703ea13dc5d484c70836036c827945921ca0aec385810901a2078403344fb866e0ccc385884e897b029c2ef9141015a1ae492580e102e6089427b84af097a465c82780ab21364bec2788337066637c4872810889e3086c050850f101a19c225ec0a70bbe02b435c924b09ee12bc070822502e6450427890b1285e000433084bc89e3177c05686b9066e0ccc10a820f03be420c3308fb3109e225ca1790ac89d734cc1e98f9c89671a6c3518fb488d31ab47e042d59f6e1aa481f40a7814e099413484c905aa061c0b98469158e268c5958539121a0a0a243c1ff005111a6351826902e6045c35084431cbd00a6014888b0f9e1a3216ac26902e64dec19b8117088639aa0c2c1ff1e3d059e05082f8814f09a424380a70cc23cdc7e240a784d2029c077c173022d029e0c28265030e029c25982d4814f061405381b9044a061c0708487193209940b3813b235a03bc162873f12a614a420d904882cf06140b98269090e19840b38d5a814f09a42438661030a029c16a817309d611a40b3c1670bfe050c3568ef489d7029c0c382d5090e099409d877302e609a427584431ce913ae05382d5090e0c7417d82c485ab121c0c2826902e64dec16a8337129a19c2053c18504ca029c0c384b3875212cc9bd8336814f029c13484870cc2110c0b3ce911d421ab40b34487890e) (ReplayFast.packedGroup 6 0x98435e86010762181c19a85fb058e16940758931064e05fc19543278d7a18042fd82c70b4a03ac49882610762181c19a82f324e63b4c19a86170a6103ae11c82610d7a18041d88607066a1ae42fd82c702e60bcc939873f0d0e0d441a383550ebe0c9c13280a707de03ac07086c5044a14a486b8407016206fc05085311db63adc7608ea90652376a193c2610d7a18041d88607066a1ae40b985fb06020b9c1b2832707e60cae06f8ed3092a1ad2193d09102824c84074423984c21af430083b10c0e0cd40b985fb06020bcc19582fb249e0d441a3835307ee043c4bf919b04720c9c1b291b88473181c053823924cd0cae179832b030e043a195c6bd0bf60b1c38386e90d7218042d28c61020a09840b9860706020bcc19380a727de061c1fb432781ba0fca191c099088618a43a542ff871e13344a242dd9d8a3b2c2998dd885a70b4c08b42d5946a0ed2167c50f190e1572163c6bd0d72180494442a3835242dc2274299881a33b2133c34705f5097636683f882fb1d1c0be425588ce0b1c0724243828639f20ebc1d715ee047c4f9416382c63b8a101c2030d4e1a84234420389660b520ddc5db22d9060e7728d0b07a63b8a0bec299058203fc19140eba63603aa0b1c46d1dc905461ff8401016e0f04010414b84d20ac208dc28d04ca091a061c1f50bca0d72018c0c3030e00c207cc0f9186d00c6018832b006a26ec00380150006052c67484b1095211bc11290e5023600240b1828d02a2433c294930f07f1046e0a5801519d243941959075006a05cc072828d1376001c08d842102a214a498786050d7a09ec1fc886882a31cf48674031830e052c00a8ce920ea0caca3a80e5006a01a408e8003099205cc01890e502a2046c4dc81759a8200620a8c17308de000c16286ad00021e42018c32b006200d4a3a8187002a33a40a5846f0836192c8728151219e058e07c935b081105460c3814b002a33a4872832b0062106c3258035219e046e61b935b06c503e612183cd07a23caa072c41d1cf9030ea3a816a81372e141ef8c968047342c77483df1dc9000e06182690046000c4098337006710247e4400384d2030c011802f0136037413e83d7000600cc14d83ff0a3e106c0728057235e30b42e180f90d76024c08283070722367419386e5066d03e60dc82690186008c01780330006106c14d851f0136039402b91af185a170c0e482c481cb09a40618023005e026c13e83d700d2000c019829b07fe106c0b981870372132407283f50e86170c8f180f302a21eac3d6882f108e1edc04c8f4d133e268c4b9899b0242046a072c27d0136000c019802304d20f5c06e80c3005e06e407280f911d2311c086846f0486433a07cc681111a218a072c02f12a60e8a017c3350a423f22011c09b01ba09a413e83d7000600cc20d80c3030e06e430885bd0d620b0c325860f1072311c2f08761021a0a440118157039a0eb4017402382ae433c0e683ad0045026e00180330536147c20d80c3037209f4134816b0c2216f435882c30c96183c41c85e10ec2055c86781cd075a01bc04d8d45183606f461640c3806609f41348c270a2e0382019c27d04d200cc06f81b9287613044098095251647643e84095a3b21aea019c0950065027e16e8488812b025406f82690c221ac42ed80f50c1e451c896825c813b13ac7cf409b82ae433c0e683ad00de346469381f31a69025600180db037209a406f80b105fe09f401986110d72192c323860f107217843b08157219e07341d6818300de080c16c403381be05aa017ce051f5610a47d34023a79e07cc0908eba80130cdc204400384fa09a4286800901360f5c06e80df04aa05d40028023006a00cc0868193005e02740018d71084e369419b8813012a4d4c1798156812b09a4286809b01be0024017800304fa0f5c12a81750066369419b881301ba35c46cc8023006a04340c9809d0d0e364c2a181f304d623ec6db400384d21434004809b04fa0f5c06e80df04aa05d40118033006a04340c9802f013a000c7618ddd047a109c04f8eb90bb207cc902400384d21434004809b04fa0f5c06e80df04aa05d40118033006a04340c9802f013a26ec00280031796380c11e8e0d066e02542f080c3248210dc530409584d2143404d800901be09f412a8175000a008c0198035021a00bc1eb80dd032602740018e0d066e204c70181730a86097c04a40c38bc24904531400384d2064c34384270102000c72e823d09f2394c04fc5e10c1e49bc53140038102109c02780e502fa000c3bf883504ce1e9440b82cf26a6030c441840d02420e947bb8f790b7a20e204ec3d10d76148420e8ee908de36d470f82f701ca109c1ed80031eea099c049402f84fa026c0ba8035021a00cc01182690a1a095406f80dd07ae0024017841d032611bc8008ee31c3236bc02380e526da0204641402f84fa026c0ba8035021a064c019802304d2143412a80df01ba0f5c0348009099217c40dd82a31dc603e470c8daf1cf6011c410808101ca226c3bd879d0f9a027c04e802f081a102c0b1874b01310a8e11a84c30b7a140a11fc49514c106ee40983371f8d05d6134850d013609f412a80dd07ae00240c3823f1026000419b81bb0812043489681750c1e176c7e3876f11723b4a11fc09b04d201fc02b850d04fa095406f80dd07ae00240dc823f0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc241406186d20e6c03080e900aa181c0428263048e022486781cd029a0fb4032814b05d202820a6c41323e60ac2030c263048e01543038085030e02241d484b901da06645c0912900c2055c8678f65027a109c6fa8cf503f2380209ecf631f1a07e46a240ed86d20e6a074c36902e6061c0748441073503a61b4839b00aa181c19b808502e6022421180ed0ace0ac484c8413039902262ed88850002468c0c488bb04ba203484192d906920d1c1a5834d02ce05ec0ea814d032e06cc49e862100aa0cfc1b491a70c0e04f4044813b047e03a20eac17b02ce00048d188850312420c1a58347101a176c12e86a5073a1b0c0f781c300aa181c8aa93bd06c207541f940e981d203c413341c3814e13da0bdc1670002468c442818925b2176c12e811b04b2064424e817b239612f20bdc28501be05ec73541678002468c442818921060d341a3834925b2176c12e86a5066e0ccc3038219042a083c07a805503660e742af84f703c21c2c796832d228202740b38e7c831300048d185db015a06242ed80ad110a046c0e1421b9226269a0e1c001234605b40e185db043602b461a833d080603840b9942e85af207c4f1426f964a29bc4d38b4111ea2c620e1c5db0385086e10c81c3a18e146c19b416d800205b454682d682db176c056816d04ca0adc1468173110a1cf483981c307e619f41de86210af244649958459096a4da407441c38386176c056816d04ca061c15b8001043609bc8e980e084df09940b9803701d2457c09bd42f227e45e409b41c3910a176c056816d04ca061c15b828d02e600048d1873d0a364b341bc86eb218e188410d911923a60384a1782951e7204dc074416d8002468c1fc85db015a00048d180a7030e05b44b485c106fe49940e1826f09c905b60b980012346176c05680a705ae05b408b814885af00048d181d581be033a0b6c0012346176c05680a7063a05b403e935482db061c15b800101d20ea409d81d502da03820eac8850e7a412406d805b235a41cc0d3845d043614a40ea82d6863b00048d1823f806e033e1a1823e806f00dc06780b885f30ff42b4842f182e20ca133c0df01ba10e20f7c88504ce420a0b6c0b9285e43020b4c3eb07de09a41328687014e4d640b980dd021a045c08c84211cb639b47378e730a12373a08cc36310f621da075c8ef26e61c52042c16901d609841808173010a17ec30386b1066e0c948538545068e04640b6864f0dee05fc050867082db0984180816902e602143008607066e17ec07586b1064a429c1a381190cc2151408b818702da08940f787070b5a4b9428042ad8852383a11cc425085a38420f7c34704c20ec409d833101d2037c2fa416d84c2021430380eb0d6215140b483370c020ec41808173022e061c343811b048e04ec1f783e908ca33442b08d07084a17442854119910a0462042c261060205a40b98117030e03ac17981ef04ca05b4154813b06660ed48a6808482db05b40b480eb04c20ccc19b8317076217148f3416d83de09940b480eb02da01f43f3882b044105b60f782f304c20c040758169030e05cc0b68265047246d465b816a8473045c042c085084214c471e41ef8d7619cc130817302d203ac18082f3056e0da45e681dd21ca11cc03e9359066611c20b6c3cb02da09941f8416d85e607bc0b4831d0a960f2c130830102e6045c0c380eb027e04ec1d887970c8a170c156823882d3061c0b482f305f2181c03e816d076a0d74129908d02d50d7617c807d02da0d721dac07d0c0e0bcc914816a82db09841d8832f02d90d7607582f902b61b34130817302d20994180835d01322b8c4cf89df164e0dc4714435d82d203ac17c815b0d9a0d721d1c9dd01fa25d21aec2650c0e01f4130817306020bcc04c86c70fd2181c35d914902b603ac313802500fa09840b9826509920c0439f937d010e0894294816b0656114479f8647061a2f7c990848521da277426b8972866309841d8937311de1c7438d832485f303ac17c82f302d2099413081730c020d04324832b00d21aec331864509920c0419483312832240a1adc2a905f60cd4a10432982e60ca2198c99b12f226044b984ef13090cae35d816b04420c9ea178f3e85f309840b483b104ca0cd409d8ed305df0be44e6812115c508863f480e082d303ac0b482210ece3c9c33986b11799088613080eb02d219241d883750c7e0adc18082212116246c568813b0c0e1ac46308335214e0bbc1c180f31da60be44e693c50fd50be609187ea8443098407581690c920ec419286b103ba01f419a82210e621c9c7fc42219fda1c947fa416984c2091c11082e7056e03ac18082f3030e0be419382f304c20c0407582e7048e061c15b84c5044214ac313832b283205a43df88a31cc20262195c4e301320e243738e9b07ee38ca193c32713b90be617382f9065327741798327933a29945878a9b190a2c6a17cc2e7098a03f427180990dce4072163c265236908e617c84211d3a39a46e98e930a123a2a075c0eb04c20cfc0c4c3f9014d03ae11c818704c21af430083b10c0e0cd435c85fb058e05cc1799273060203ac03c852d227e038405080ab006e435c074867104ca08941ad922f05d60d3487640eb84c21af430083b10c0e0cd42fd82c70b4a05cc18080eb027646ac132891b08be06241f681499f96350c0a48e6a81d7) (ReplayFast.packedGroup 6 0x2dc2e2841b22ae08fc13285c7169a1d441cc84010a4e0bac11986f7182a0d0433f87d085d717148cb428783ea0a1a150c1f50bbe170405b828787fe413c5be829a82a307c40a883e10a320aaa0a8c05f07d609942e6405f83e20a1c6288053049a426c0fa805500622aac133828d094a112482c84c1066a0a8416882e1030e1c8c822835500be12ac29680e102a202c4326816105890a1e126828700aa0ba6a3a8aab03e2000c84d81f511a230dc19a82a1056205cc1aa8357072a12ac1ff946f03cb07c435d82c510ea07940ad879083cb07c4356879080bf44e402f81e485630e44150428783e209d602a8267800613da126c5df2272487485883c7213607c402a80e1000648448a38aab02de16f42e082d9014209340f0424f8ef2344c46486ab0a6909261fc82c482bb057422581a6847f037c0ee407b80f624e47898205185508ae1158d151e260814792422b8456352c1008d30845707fc9ae420b90e2113a0ccc3f30455023e0cc8249010a023c02a8173030e082c11f824f05da04dc64f905104761ae209bc2ed010a0644872826102e60154358866f109e24c448d845f06a20d4c1aa86cf0cc23d7c12a84c7044a04dc876904901c1095692589c92391093e04290e5066a0a142ef84af0c1e0c9417d85bd0b824724506942f019d08fe1248199010a082c0c890e502e6061c0478055047e1ae4339866f078e090419a80150c1e46c4968898d1cd50906872826105da086410b884f1262246c22f8351068e131c36791ab05d6198211fc627084616f40128c9f04774674253861d044a21f2105c24904c206640c3808f010a01541798061044a000c02085fd05da429c4a983250d720d1c1a9838302761ad438d92cb0cbe1b2436184890476060c06f820a847703cc4448a3d04ea270c9e28aa8811f0664124823b05e61cfc042805502e61aec0c3808f05f62aac1208061047e000c1b68033065e0e0483182490332021402a824100c2000c130823b0d7a061c11f83b10a7601dc2e2810d0d76452404782fb032e2aac0b9811304aa2af2120c2490332021402a808f05f62aac1308173030e452435e873f0322246c324816b044a0ca43f191b101ca03f44cc408f84c208ec0c386bd0c4e009435d9149010a01541a983950ebe08fc04784d1094a003c112840510f9023e02a802f098e05ac28f8111011d08fe1af86b502c508ee130873f010a015435e91490062086c0c39475027605ac67482250fc5086e13083b10552171489741d584821ab43548ef283331a7c58b41978b8604120c4cf9d09223b0a0adc15b0d2a1a9c7e1415b9f6a1a3c7dc412b83b6067c192401b8b2e4b4a00bc017164a006c0ad8c87032e021409584f7058605cc4cd941903a9056e0cb8085025613dc872817325b904ae130801b032e000c09683b102b60ccc0c88187027604ac769415b8322006c0c38261032e000c09683b10276056c042831b168e0624001808504c21cfc06f818b050e05342244189830604ae45789ea803704ac0ab82f31532061c4ed838b02e604ac0ab8197010a266c04c837303aa13dc001815b030e276c0cc8b1d09924f0c50480f30f861edc382889311d6006c048818883ab0644872818716362b7c71489da825705cc09582f31142061c54c870513b61ed41c5905314122c740c890e510a64b720d9c333006504ae5928017802e04ac0ea40178366061c0fa801702e61d640cb828d04ca07546438c6d0c963c3c916931506ce1ae435e8109228e446c42792a7020a053499984c7023a2c6c4ed930d0f861c0c4cd41b38eb2055c450801702e6266c58d87050f7221048be83e50da2147455f412b802e22ec4ed8b1b043a2c7200bc173032e06440c381d5000e1aec33189db163a1bf417f4007838a000c0c880410bfa001c09586b8800f0d340e288130e7a06e4134800304c606cc2fe86b90b361d340a68529261e001c00b8bce83ab1d640ab41c598da192c1a686b903661af20ccc23b1639065e02a8085032e09640ab4197963a01540428b2502e6065c02a80851336276c1c7821d02ae23dc58d8813157d065e02a8085049e0cfc0ab418995721df20bdccf71c360f4c70c414d88be116c27b411188c2126a076c4a90271027e62f8b89219e07fc0fc8f2d12be310a030c4f700a9010604484230bb6098c0308269000606e4176839f008203b410c820f029a0cbc04f943b0222116c23a871b02bf137c38f83ce8223061c0c180670d6a412406d934f0a51027e0888b47065e08642ed82ed073e098c443802102f6057c26f871f079e071438d875f0d96116c04f808c82230cbc10c82630bb60014088888702f6122426f845b0e3e1c6c1e7417b84320cbc2ed86e52166213c1e7866f07190536030800305da06e40768333076208640208269011205340c18177839a059e09081ce829b0184134943a81db0184134943b029a0184044842301da25a406f80cf84be033a0a6c04100c2000c0448423168e0534039821701be3d44067414d80c2000c134817301da2224925888725862722076c269050903a63b58a6e80830224211806104d2000c8a082ed0372061c09d83b100820a1406f8495049101060c3813b065e086407a81cd008205cc89a82490132073c16f86350e22295a020c173030e010404c876b04350186074806101da0b94158406584c6)) (q (ReplayFast.packedGroup 6 0x6c2d2859f0cfa06c40b5402180121b0c384851d058900460f880090b2e088a004c011001200840cc401180120084008816a80d72cac4d1945f01fa2402008c1f10022036400182cf001200840358c291e1e0342035c1f100220364133828d002e0284004802100c6032c1868ba9050a0cd418b90d1098d018e04e82d900c60f4c0fc8f6e80c7004c68c81f31a4d004e2128d5c802302840f8800309920024308826500220cdc19a806302e603243e582d90026024c0c785bd232643340738ecf07260b14000808b121a01aa045c6ad0115039e88781b903ea14a42248181174503260f8861100220cdc19a8009062e032c9c1830f1e9e19348ab80c905520632064c7690589028606481f101e218440738a21020619540508010820707c45be85c101e218441bf80e7144206fc00480e1030e004c08740f18b8207c4001800900420364167883902bd039e31380c983e2106c0588bfa8143094433d82c48127455c010800902d6018c009818f03e2004419b833512a60922031c52712fa0e62009c1f100220cd41c88009004205ac3e583370566416c009841b17f60afc06d85910f1a081c2df8a4d00c6022e0648f1280c71654073401383e2004419b8335072200243e582b320b600840cc826502d6049c0fa85bd21fe03bc8c98013065a1b4c0318107023a13240f882bf0752428c16c892700d72cac4d1866714d5018e004802103e2004419a816b0b7a43fc06d80ee802305bc03180090042101c0088093014205ac1bf818500d6022a049c009004205ac049837f030a3e2a050c39120b20284411828f0b8217745d04011801200440db816f0042101c078813d008a022a078c13d033a03c2008c0630012008409381f102064e0c1bf85bd26a6004400281bd035e07840cc408b9f1a022c7c741bd85664b44a038377022906de004802103e230c487e816a82df00246a1409383e2416492280a080c70024010816f01263e5c6988f8d00c63e3a049c0931a8a04f410281ff1fb60dfc790416f8012008409381f107e6040c87f90fd014e51642df85c1186250849688c2501424c84144917a82070024010816a8127024c078819d02de040c590419d9eca1cec03580511a4505be0f8837f091606bc01e873a81e3353c10281ff03f23fdc794837f1ed5024e0f880931a9e3fa410281f90ede3fdc5fc8f6a812707c421282391a8e3d941028bf91fc9022e0458f9680c70114203808a8013061c00481f101e209d403180d901ba1aec1a088e9012649840a880c682bb321c165864b0385018e0f880f104ea00840ae806307e105961b98b3e80c7018c37c800903e205cc078815d00d2037c14d83fb0a324e7401a895302ca056c14e819d153a2a9417f89be80c700240f8817301e2057403480df05360fec01a82a90d0205940ad829d00c5059600184c91656268c29c815512060ce40ce8b4109c22cca0aec1f102fe1842078c0f1087d03662fd860101b103c607881f107de000c30882c3059e005c004817309920a34034802101be3c3c20d829b20f2034c2de863d0a3e467441c84c7023a053c3d5905302a62774321897282a71ddc23540f1801207c4010843f04ca037c078826500620a3420d829b005e147c87284c7058a1c4c41d40f183e223a435d8c47012603e423740ef85220e443ab40d785a60c2202fc1f5023500d619a813b01ad00260f880350042017c00483f1066a099415f813b0a5e035e0d281d71da500d60f8800900ea0574117809700f20e4415c8035003a5142069c371013100d6004802100be0fc4132803502a2043202bc1b7079900d606f81e3072208bc004802100be106c14d830d1076147c49f803502e20bec8524035812e0ae41f8826503e2000c8e2909f01e203bc61280350512031c4a78118806b0e449af400983e2008402f801500aa00c4133828d006a082402b844b235e106c14d851f098e05948e2893f06c60bc4004403583e2008402f846f01f200d403f85a30dfe00ba02fc69100be0374148895b0bc20e44149405f8b5222dc0c6402183e2017c069815302de008414d841b0a3210041ff81bd05560efc2f685e90bca164c0fa81f107d61ea419a833707b20acc08381f100061324162824f0caa03840c389a31656035c535836f264e334a0dec05f01a610641f58265109506de0fb8f5282df177c7a7841a82a7034c02f815307d210620a9c05f01a6106c18683bb04420a6c28c83eb0555034e06f80d282a30f340fb82011ea5034e02f815101a60d0413b86bc82a3017c01080b101a6037c0f8815104ca46d41278b7504560cd419b82b300f6000c0c380db03fa2a84148878d0722179479f89f51152459c1a7816f27c21964175415181a608fa06cc1f501b1034e02f85df03ea07c406980d9816e413c31e860a81a70fa42de82ae804307c402f82a102a2034c0f88593077e03645b085e5004206f437b86bb0a3a12da010c1f116fa0a6c200851f0c4e288419b8335036e33cc18891f1004103665b0841b07322ea401c8153080207040df802105a22b3407883110669034e0f8805f050e0a840a88053016e171420d8399169a149c11f8265212208cc069827913e9034e2e2841b007200448ab80d901a6171c0f88b4d0ea2103c37b82e105d709942648a8f0682080c4d18b2b28322434a2f423380be07c41508151050e) (q (ReplayFast.packedGroup 6 0x1f403a80df01ba007c071802d07da012c3568e1f1eea0204024826b009e011c20684292042408c0b785e50282021412c9223066e0cd4867825b27ea0f32027c02d00aa007c1f680dd1c3e141c2149023026a05041d7808e8097015400f802d07da4032023c6ad07ce387c7ba88350102012413587a3018900b602a807d00ea01e406f80dd003e01440718065008e061c1f6802d0096013c09a8fa11cba051476184b9048e2214047840d1f4a14442f2814102de0214911833513163e1a025c7bd1b3e012c3948da2805b015406e801f00a2038c032804707da00b4027c6bb05223d4c70190c91f4d00b602a807d01be007c02880e300ca05cc0278f130b6e011c35383ed0282064408b918b0582044c0168f5300ae42d42e7820a8227367c3978da0805b00b402b81a881c742040c0406581be01943988db280cb037403287311c39019602380650e623dca032c08103f6139c39287310e56049480c901f203a020c80d40518e623f2a027d23d05c2052c08b404b89764632023c731201500ae3538532803f01541f8818f00aa05fc06e80df00fa007c023818d005636bc6b8842709b22c72023cfc71c1a3e2c02584270d5a1cec00b8fd102da2c542118494803f01547d08fff1c3a1ab402584270e76005c80d8b150112108c00f402b80aa01f40c6818f02fe03740b9818700f201d41b4802b24420614063806501c60cdc17280470a3a38647018ddd011e013c206873b1c42108c7114047808e0b04172805080cb04540328112808f012c0238ee280a3020401681930ef61e1c40e80511f3a062421383b280a320d43e6802d0d5a08f41f381ab084e16ec803402b831a01540b9818706d20e6c0158051027238fc73d8491084e2c7209cc1451d863b8c3568427002e163a028cdd1028a3772015c13902764344188831901c60bdc17d802b1c32380c6fb8e2500a2123c39d819d1c4500ae04081a11f3a39747a98fa90096109c0158195091e46f41d241a181021ab40d08f6f1cf640240ca804904d6175c01584568343109c1ed80170b1e394a0c7c05501ba037c0c3807500fa402c7fe8e1b1f3e36c47e4804b010206340d08e7d0056051477281390276434418c80e305ee3dc40cb819504d61dfc0c741a180aa3f2406f8db11f3e037470d900b02fe05cc0c38079244206140638ee5047a124458e842d2022022421181cd201e097c042842a833b02240e641978bb217547c2418f8fb2205c0e983b71efe123c7c2418d80aa046c0f383348247048c0e8418597020644874412382460eda0c0d1c506ca46d20b7c5e52122444c2914167847a286a0afc1f10012165c307413d8852005a09ac05f03ba05041f8412789aa2c82082c65b2619034621b8016818322d440140838c36065a006c03302d6020c13380c109ee037c14d8401031605cc0c3846f06420cbc078800d13462b1c07d80e5170224340b1400d8106099c27b818702d6030406f829b0802062c190832f042604340b9846f00da0fd41618daf01a208f4006898101f6295a078c6a90d5a4032060c08302e6061c060846701e2039c38f816307ba463c01940c1810613dc0dc8173030e13240b5806908fe03940828163027603044b980331a820c448c78765134d0416041826701ce00cc07d8103065e0bba081c9cb02422b0a060c08309ee061c078846708fe039407d81b904ce04ec08180c1024e01b435e86bb2292170c10d810515961bf48044127939615940b984c904e62b1c56582030b860722060c08308ea11fc0b5807301be069c0dc826310261c8419786ed036a14a406086050d7a08da081cb111586204c39086ed039a026453383b106d64542078c08309ee098c0b586d101e2058c5c0886f026903c60418267099205ac03480f116221fac29e8033093e0cbc56140f1810613240b58069024232fc4ec853d0066127c19789ca81cf1b744b940d182d6020c27b80df030e478c0e28b81039a059c0b1406d81260eac0b580d101e232341d5809300c2015400182ed0bfa0e7c0dc806d020639f423b80e71ee2049c79692211f91049e0308055013a000c0f88687021e03d435c88fb014209ac06d817a821f027434386b120222e8c3eb80db020f08f46d8410381e201b404983ab00c201540c380d1008a027400181f102860a140c18215041e04ec7968f7105ee45943ec90b5111603d435883b9202103c606880931aa9039e03080550006083c14240d187a6024c068809300c20eac050801701b6109c0bd40d987a60346009801681933af40a18e548127005c06e83ad00c201541d58187012600cc0348173000613244cf89df01ee2b8c1978ac3093e14f429f8b11038a0262049c06100aa037c00182110142024c00b40a18d62106c0204093875a0a440498aad1539024e21284271c45022e38f83dc8043021403086b900821af200dc055010a073c02a808502e625cc0aa88a104b20cfc2ab801713be26f44f3836f0e6e006c4ee8d3b08a644f43df89cb12f6321c4ec401b80aa05cc4b9825913be136445089bd067e146444283690496204c4ec89cb0a7a127c034801b10160cdc0d089b88037181c195401183e2002400d8597002205ac1638222802307c4004801b20b20cdc19a8011233e008416286e30a3900861308bc28023004413281f10012006c82c8335066e008426d81f10012) (ReplayFast.packedGroup 6 0xc600680210b7a007c01686b1064a189c012823a804300b40c38173001a007435c85db0cde0f1c00b9451011e008421b819121ca090400a8335228e183c8d88feb1cd63f9c968817c805f003401680dd078e007400f85bd0d6218f48ce8267012608647ef8fd7027a383a006c02d0d7a007401785c3009200340c88c03003a007c017804908de00cc3c0802d0d761af43138025006a1d340f680f90c9600340c881b9044a037406f8173030e020c2e191490d0e005c3f191b101ca00c40b184c7029a1bd4023811f009e0cbc0258a24809f264c07e8ae0808f277407e8972806300c42548ce903160c44185808c806b007400f802f009200340c881b902e6061c019802d0d7a1aec04185c30da2189c26480690dde4a440a680e5098e04740a787ab0f5a414c44d803511d2005c069804705f60e0c23589dd18420e8a023c17302ea073a01ac01f005e012400e800d037200b435e86bb010606442e186ef029a131c0c38661006600c41978ce9044a45243f1402f805a1aec00e802f23960074233402f803a007c0179209006a061c8c7808a806b007c00e9209006500be016801d003e011c13a800302e60124017803308de439419b851d006a433c0478017086e013c1048f2d04024032027c46f201a07ec7b84049803a07a40164047805a1aec00e8047009214741be81b3001a00cc7d9820d0822178c0ef4049808e00b4343801d009200cc2378173041a084c01a80df01ba023c00b804b886e3cb412b8db0809300740c8800c806b00b447480d30d7a191c0fa91490d76007400f84c900d213dc146855b002e147c26385e312360c3401a81cf1f6603dc4818ae0808f01cc01686bb003a472201ac6e7013100b600e802d03e209d40b9801f0c22000c0348035058a012c87281a4806b007400f875d005a07c43088275051a221406f803500b23144252807f034e0ba42264035805a07c400e80010eba1844017803308de0cdc1fc851d06f227ec9fa85c30dc603e400491a90b1500b600e801f099201a4023803502560b14000802d02e60122016c01d006a04ac162818705ae00040cf802d00ee13d4023819101ba204c0b98291158e268c057877711ed00d60168073006a011c00f84c900d205cc025800100930124595404b8992268c5958165120501264d18c4114d5011e00e802d008e03c40ad91cb08dd00d600e81910069011e03980771e92067c48c8f8f0d2e3fa201ac4d3001900b600e82750c2228bc0d290e500571dc4519401d81be00b400f83eb04d209941f7807900ea01f40d380350d0e021435e80dd00560a6c0ae88e90802433c3c780970012043415e8201003a0462015c01f07de00d435e86bb0d0e00ac132807900fa023c000878f0092043412e85e7009d00d600f8173030e00b413482650992019435386a91f3d00ae0c3807500a205cc016802b0d52011c0d3801f04d209941f7807d099201a403280850d7600d402b8081039a28ac4cf873d0a3a0de4025872501fa0b940f680cc810301a400f84c904ca09a401686a902e60194042805701ba01f44968201018e1e049fa8cf30a3a0e0c0e78099016a0c1202bc9dd164e0404597403580a200d41598047080e007c13283ef00f201f426480850d76015c2f18083251a22b412e93ef0e824dcc0e681cf01e618dc485405780ae00b201ac02d003e09941f7807d066a061c01a80850e32015e3928fd480a300b401586a9080e007c024c26900fa1324034833702d22b1c59580ff02e6028a015c07d1f160cdc160801f07de01248a486bb010a1a1c7c5804700ea069c01683eb04ca01e403e80dd066a0acc00e873d000214741bc834f03da1e3c17285c91e2600ac2db90fb0545007619a90cf039a073c0908051062a0c4400e802a80a30b74763402b9e26379461b81f700563d52024c01f1f16011c2038075034e0fbc03e892503960cdc11280490cba0b1416692410cf6094402b8f128093007c03e8337039609a41f7834f0c36056c1454047805a007c1f7807d04061af405383f9008e3e7c6cc840d1f49011e24a8407008e0124206872b20261e0412f86df1e59012602487810e5640a2024cf3304be080411e8a04808f36dc3958db90f02097c36f8d8a805b007c1f780df00923e8c016841b0d7a2c548068625204100b603a80df034e00b400f83eb04ca0fbc03c807d01ba0cdc19a82f70566014420380470e7a000428e83790f1e170c3718081238a0c5418382970d76072ca274081821a037403e83cd201a27f411e8dbd1ae6365421391dc808f014400f802d00fa0cdc19a82b302e6061c024807501be069c1f5826904ca0fbc03c84c900ca021435d81cd219e011c12d910d079a0074189831102b1011e03e90cf039a101c19a80dd00f21e3c075810d03e6056418a900d0b6236546fe8427008d0146016807d003e0cd40b98187009201d406f81a704d209941f7807909920144047829b0a3e1494200809700ca021435d864711d2433c0df8009021a45540a883910502035a028c02d00fa007c19b8173030e0124134826507de01e426480010f1e04340288065921a01aa028c51d0dc61aec6438307009f0544512404b8bc6097419b4049803e0fbc806801f07de1ab47d1402d803e0fbc7e6401f80aa007c1f6802d1f9a00b402a801f07da3e8c02a80df003e00b41f68db500aa)))) (q (q (ReplayFast.packedGroup 6 0xcc00480dd013a04a435682850002085427d8b21002636bc11e8a6a8013007c0178007001a067c0ed800300660374095809d20220f3c09486970eb60a140008b5f150a08540838008805f002c070401f8162003400380ad0bc2067c0164007800e0036006816a80133cb40098f2a800f00bc003848d00121ac4001800b050a083c343801f046a0b0c047809d000607c415387f30d0643e4240843709fe0e9480280431aa500be00380090d62000c0058285041e000400f400782e60154030800700aa061c00486b100160a140198173099200bc1998953039e073418281210132060c29f918f174a0f3c37e8aca805f01840c380090d62000c0058285041e17f4176839f065e0c8409d81831a0e00bc35a803501b648c4016403581c201b402a80610c4e0094019801724ae10dc23b8e7d0286358a017c06d00121ac4001800b050a083c10a809d0d0e07c41618017005a00d47b88f2d2022059c6dd40098006002c142820f05da015435c80f50012018402081870142098c0e2904f0122036c427802f065e0c8409d8067053d00be02a817300061324199837b039e07348aa830501321d244498ba50f6a08c456540098d72015413e80090016027402a83f9014a0222004c05504fa1ae40058285006605cc00185fd05da0e7c264800905e6061c872866f123624c419980170166213c1c180d3029a131c08e81370892106c01f809102f602641c488930f6a414c235945f13b9002602a827d001603d4001803302e60bb404c874709be1bbc659814d098e047418284c909e5000e02a8267001600bc06d8047050a0cd419b90e500060fe407a841b219e023c03782991aa9000e02a800b008e099c004861100061ac42de88390c1e0f3c2f0801f0002157438f84de808f00bc02a80090c22177c92588a5242100be02a800b044a05cc004861104ce000c01785df095e48448a385bd0b82446c02390cf05e643941ad908d066a13c2023c24d001100be02a800b001218440018285066e00bc35882ba805f0154133800b050a0cd487280e10012184400b86b90b7a2df430785e1005a018c00090ce801301541338033044a002c260816b094a1f7c19a90e5001208b435d86bd01c217943138b7d04ba0094867807b05d24c2a004c0550016130413387df066a43940b584af02e6000c1628001097e0b24004802e806706e402a4031819234a200fc00b050a1ae42de8191005a005405d801700620a6c325863d233a073c019801f219e183c2cf8008803f137c04e81f1042a213c7d98333058200d42408f2d09fa007a01ac0131e5600d427f401387a6004a01ac09d0d0e03646d790051256354a019c5690a3e0fec142809d0d0e01540dc84c90aba19841718cb303e2131c08e81790f8e1f143c587af029e00cc1e984351b5e3dbc4958f2a80673dc40878f2c8063005c0058285013a1ae431380250b7a01540dc8225002a495c018873d0c7614a4256919d029a129c42783cf066a0cdc158851d05c6018c51284372022461c7b8403180160a1404e86b90c4e00942de819100aa06e4112808f08aa1314477865f086e085426f839f0c2a40447b88f2d0b7614a4256826d094e060c02683ce805b036c00a401f8b762f6200ac055001606e40c380e1002a254c1928aab003e00b4030813b00ce0a14190844a805b01541928aab001606e41128ce7094e1c1c2d78553025205aa00fc055064a002c55590510e7e06e4112801f094e14a40b58ba30d7204aa00fc055064a002c0b98aab0372254c03092cb17ca05ac09580071035005600a8017024d005600a817300aa007c0168003005f00ac3c8402d8522007c162800b030e0b5c018875d00aa06e411280e1005e189c04386410ca20094294814d022202dc225802d078213b41e2821f102620aa016c291013a05ec499802c805f002c0708291006202ac1fc880d260e087c276802e8063002c01084ed247600be249817b005b02fc550402180aa04bc25f401f802a015400581b9044a05cc0c380e10d0e1aec35c86270b7a021c012801f0bfa0e7c294814d02220c342cd808f285e0f5421b80ed013a40447b88d070549007e867864b0041005600580e103e2005435d8161002e0934031401580aa07c4001800b02e60b14308806f243e079425f400b803e0074016800d00162214000911b002a000c307859f0bb617840b980dd073a192c00b8021005e29845878753133100be00f801d001600040168015001a221488d860f0bb617840b980dd0b3e000c1ce864b002e00841488437155a294454d8753130900861488a25086e2ab45054015801a002c0008a8d005a086406f80dd002a1ac4017400b801a008406f800b0432085c00ac41b019d002e006802d00421ae42ed800b003a433c0af808f01a20074016800d00421ae42ed801f0016433c0af808f01be183c93785c1000605cc00a91b10f8211144c080fd14c90086016800d0d6200840b981910b7a189c005801d01ba00c4867860f0b3e178400b80090522023c21b8aad130a02640d18a9a80630374016800d0d620864017c3c7002e00bc7eb82391fd100be3b782ad1fbd0086006802d003a007c1339161012603740f8821904223f7c7eb8e0f1ec63e3406f85d3085248146d3400b801a00b400e8261004216f4358802f214e0c941a383531072085c018800b0661) (q (ReplayFast.packedGroup 6 0xce4a2f4011801e192c15b818705ad001e0038003001e192c0c3800b00220064000801300460094496802713ba26f44f3836f0ac61bf42194027801e192c00c802700532cac3b88b2e804f003c3208013000603f489e821d118612645658aeb0eee0d3c19781d8804b00640008013030e277c5338b27020a2cda011c007001e192c0c3890d015200640008013030e04844ee89bd227a0dbc3878102800f003c3208651030e001c1bd813b05de000c0ea83e9000a1a543568ec11d9a0ccc2ed834e8027003c0b9818712e6004c328864100322674006899f043a230c4d3837b1325004e0b980030132004c04282de80430eac2138004803b052c0014007801e192c00c865102e6061c0018261056e132413281c9000d0066007800304d20f8c41d8015803a24ba007c015055e000c05383f904d20994007809906e600645958b33003f1b5c0604019855e000c05383f90f610056001800f055e029c1fc801382e61ec44d1400f8006455c0078c87014e0cfa007c0030836037c0488017232e02140b9800d055e1ae435e834126f6176c21e9211039e0734182800f17221f0c3db88930131003e00280bd084e354c00190031f3a121c795400d80be000a004c3912122424c1b0835919a5001e0eb806a800b001c0018005001a0fbc6aa400580d206640c3800f1f9200147fe8013002a0064772833505ee0cdc034918f06220aa4010802300120b640fc8c5f003d002602280090005008e9418c8d003d008619b80031886007c16c802b219e28bc2fd825c803f2b345fd40198026000c132804503e2085494180710f261a0c87c8ee5231e04ec154819705ee0cbc8b280a70376036c16a4015800a3f2400790d11d8e302403480030196083c7fe8045237e0cdc19a82a9061e005479681ff005200ac8678a2f0d9a3bd200ac479159a0582009c00304ca01a40708225003e0054868820f019646fc00c8c0b18123b1c19b825d0552004c86782db282900560018265003e01a40708015010a181c2fd8601066e097415990cf013e0b641718021231e0ea402d831110d6128485140219d8e07e475e40158006099400f817304d2132400a806a803f04ec7724019841e032c138805d08fa07ac88d8170802b3b940348225000609948c783a905520b14000911b003200ac00a8215250500660f881bf05b1005617b8045000600ac038832f0f26029c34190e322ca3d5c34b8f82801f01a40b540059f9200147cf4009a48e4592002c11d00d200240f881ff03f23cb4029800f000a00ec2968039034e05ac19a833705b600c4009c27f286d003e001800f04d200240ff8f2d03f208140f8811d028605cc19a87e100d21e840188e8f18b22dc4851805d005e0c3c566400f801207fc796811d00d2004a004c11d00d200249418027001e004e1d392210569003e001826902e61f8473e400980063ff402280710f2643e400c8069028e004c004903d074e118c7bf400980063ff402280710f26004c0a190f900321e5485a806904d2003c0708173002a002408b40159caa005474a4019892e17541db401580ba000c13291bf102a0c5c107885b05ea1c62009d0f90d061764091400f82863ff473e800304d201140388795216a372c004c2c105ca0b8479681a90b76404a003c00b0331000e0058173000e000c02a81870012004c00c84ed001e00542578137193d003e00380190bbe0f0c02a827d000e00648a08009039e004c04784ed0d0e000c17689090bbe08940f890b12136055c89c800f000a00f4990843701c202e46688d37006208d410a8a1b1e5a13f434488fb004a22ac07a40198026002402a8225000e006416281cf045a1aec35e80e10bca189c1e48025004604840e6827d1156001c02a83c900461d0404d8b8b0b5a0a54121401980aa1f7c0098007002a12bc64f90e5067642341298254802b01541af80068027002402a8007002600641af8014803350ec0034015800e025416240138012015411280070066004c3ef8015058a08b435d86bd01c217943138415004a141200ac055000e12bc2528225000600cc19282a905f61794199835509d24cac17181308027015400384af094a09f40048225030e000c2f882ed09da177c16191392162005c84d80e1000a005404886630d62413c20b884f07f606b460f86d100260bcc87289310706034c00383ab00aa132404c80190ad2241c1cb40198e6a27744df89bd12e6273411381551126517c3da87b9100e1e2417e87328027005c02a8007096212bc13e80030212073c6f8856909920264379876b070e0064994400980aa089400380030012004c7878c870c9604b46368ba9038a1bd435e86b9216250ec25192a722a9004e004873d00aa08940018033002617f404486b90c4e18ec2cd8025029a14a49cb80550012004c00185fd01c2022435c8627004a1cf401982250b3605346e14013845a0082004c00900aa001c276800328ea426c5558f59043e004c4158333005e077c613913906fa09f498a401385c61472004c055000e13b4000800909ee12fc257841b03de426c061802c8013015400384ed000209f42658889083647640164007800600cc02a8007001a0bb4056819f0b3e16742f080090396004c39e88850002061c103839d101a00541a6939708f5004e003800d02560b12004c01f005e001c006819f0006) (ReplayFast.packedGroup 5 0x3c3438003128a1bf46a087c505fe41f485c83ab0ba20114002831f0a15004e3b5801106e6000c0078085000e1d140bb81cd257a023c29f800b001a05cc0c38b2f0e2213641348acb19960da400b80f3070a1b4437686e500261f0c3db889b0d5e224c3a583750122103431380e11de241ac09f4013801a1594001800f010a43845c8815315d602ec2d480ee802300340b98003001e02144d3838f030e1dac04c83af133e039c4a2821d09b21bf49e287c5133a0bfc50780f30f1209a43318451070a214435d400f82e6000c0078011002a269c3ba8099110a046c00940158ee2004600781731345003e00680070036003c0088b15168225143e187b7170e29ac00085f68023003c00386310036003c26a8007001a0484246817312520ff421d8005075646d440480bb002209bc5528229052204cc331838305f1004621d8005075600341c7866505f1003e00d848d04c200740098099001e00540088b1a801f006c246801d0026026429f800d0aca003c00c88f5004a2994267810a803b098400e801116550076006802300370034001801b003e00745908b330ad2099415b8099004e2cac61190e515cd009e007801a803f006c00380031622099415b808e803b006c001801f11ea009400e8a66804b10ec00283ab07fa0034494856904c2000404c8011001600947a687b50f7620bc414843118ae15aa012c17301fa2a6c06a8442803f006c0018b1d003b099415b87b08037000c00d8b331682046c44285f68037001c001801d0236064429588850132006c04783731a761eec414876d0c5a47bc592401d800e2c4458e8b3711ea1db429b8a6680371db45974019800e023a009c261000e061c001888500020adc13485b9002604ec00c83f9069e186c0e340198016001c0b98117066633444a880891231004e005800104c2001c0b98953011205ac2018327005d00461808002801b003400981870022277400189e3010a006c4f382650ed6277c04c913d0002272c4de851d06de1b44060400d800e061c4ec868700260034223401382e6061c4b94011800609a400882b7030e006c16b4011830e000c134801b0742003e001826904c60c0a006c00109b9001e0c38003001e001c4ee826900360042003c00d030e003c4ef8013000e026400ac373003d003e007800d000e0264652800f0022004c003809900461dd45954011800e000c13482e70589003e0068013000e026429f800f000602140088b37024213640118283165e2b2c134801d0dca005418640118bee001e001805f001e192c00382b7002202a45994011800e0adc007864b0032004c00880290047048426c80fd0932))) (q (ReplayFast.packedGroup 4 0x96404c8191010a05cc122400b800a001c00780030002099412c808f002202641b9811b0a5614542898191001602140b98f4d0f7e228c39685b50e960024313827b0d7a4dec00985fb0c02433c874932124823b448458a4d0fc23f4a009c0010006099400581490006003c042800104ca09649bd90cf0d72198c35e801101323d343da882f000e023c00b83fd001a15a4005818d066a0eac1de9045086a02ec070819b17f6002431a8e651c9e07fc6814009801e000c000826504b2026404280e8800b004400780030002099412c809906e6046c295819102e6045c33084431e6e39e41919345066d000600580110006003c042800d000e05cc0c38013013200040028b371622299c5c387b520a64c3420f811d05de02ec070942f00320c044098015068a005c01b8145028e00240108cfe8033002c001800f0026026400c825d07f2167c2c985fb04ed00660088007002602640028b270002000c0078085166e00345888a67170e1ed48298187261a1ee442083e5020500560058003001e02140098099000a2cdc0068007162200440008a67170e1ed4829841f017603840c3930d05de05cc134830110260d140818037046203ec19b8e70800b0044001800f010a0034003812109b2008c0028b19165e14f440982831595001626c800d0242) (q (ReplayFast.packedGroup 1 0x99412c809900263d343da905321be001c0058ccb023e001408d85150a26023c0c880850ed61bcc5978aa50dae41742da80088027003c001800104ca) (ReplayFast.packedGroup 0 0xd001e000400b80110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36289 : (runProg 6 (evenMask 217) (s36289,get4 s36289 0) p36289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h34 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36289 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7735 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z1002,Z5318,Z1002,Z1002⟩,⟨(R u109 Z1906 109),(R (R Z6254 u34 34) u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,(R (R Z7107 u28 28) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z5501,Z1187,Z1187⟩,⟨(R Z2183 u98 98),(R Z6510 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2837 u103 103),(R (R Z7251 u34 34) u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z477,(R (R Z4427 u32 32) u96 96),Z477,Z477⟩,⟨(R Z1381 u28 28),(R (R Z5710 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6756 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3009 60),(R Z7489 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5091 u32 32) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1552 u96 96),(R Z5986 u28 28),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u80 Z2468 80),(R Z6921 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,(R Z7606 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R (R Z7754 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),Z5353,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z6362 u34 34) u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z7132 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3878,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1224 u8 8),(R (R Z5538 u32 32) u96 96),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2214,(R (R Z6560 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u64 Z2854 64),Z7284,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z6806 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),(R Z7513 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z894,(R (R Z5143 u32 32) u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6979 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R (R (R Z7645 u34 34) u88 88) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R Z7804 u104 104),(R u1 Z90 1)⟩,⟨Z1111,Z5381,Z1111,Z1111⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨Z2768,(R Z7180 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u8 8),(R Z4160 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,(R (R Z5601 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2238,(R Z6608 u104 104),Z2238,Z2238⟩,⟨Z2916,(R (R Z7332 u28 28) u88 88),Z2916,Z2916⟩⟩,⟨⟨Z564,(R (R Z4546 u32 32) u96 96),Z564,Z564⟩,⟨(R u29 Z1476 29),(R (R Z5749 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R Z6826 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z933,Z5225,Z933,Z933⟩,⟨Z1811,Z6118,Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z7009 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z7673 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z5455 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,(R Z7231 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4300,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1347,(R (R Z5656 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u12 Z2257 12),Z6666,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2978,(R Z7351 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z671,(R Z4644 u103 103),Z671,Z671⟩,⟨(R u93 Z1497 93),Z5845,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R (R Z6846 u34 34) u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z7578 u28 28) u34 34) u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z979,(R (R Z5263 u32 32) u96 96),Z979,Z979⟩,⟨Z1838,Z6182,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z7064,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3527,(R Z7703 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7739 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z1018,Z5328,Z1018,Z1018⟩,⟨Z1938,(R Z6262 u104 104),Z1938,Z1938⟩,⟨(R Z2675 u124 124),(R Z7111 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3840,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5510 u32 32) u96 96),Z1193,Z1193⟩,⟨(R Z2187 u98 98),(R (R Z6534 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2841,Z7258,Z2841,Z2841⟩⟩,⟨⟨Z495,Z4462,Z495,Z495⟩,⟨Z1388,(R (R Z5715 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u45 Z2306 45),(R Z6768 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z7494,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5116 u32 32) u96 96),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1566 29),(R Z5998 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),(R Z6948 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z7760 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z5366 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1987,Z6378,Z1987,Z1987⟩,⟨Z2742,Z7138,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z285 72),Z3882,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1254,Z5553,Z1254,Z1254⟩,⟨Z2219,(R Z6572 u104 104),Z2219,Z2219⟩,⟨(R u64 Z2858 64),(R Z7309 u28 28),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z550,(R (R Z4527 u32 32) u96 96),Z550,Z550⟩,⟨Z1410,(R (R Z5733 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R Z6810 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3060 60),(R Z7518 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z907,Z5150,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6984 u28 28) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3390,(R (R (R Z7650 u34 34) u88 88) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,Z7828,(R u1 Z100 1)⟩,⟨Z1119,Z5401,Z1119,Z1119⟩,⟨(R Z2052 u8 8),Z6428,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2773,(R Z7203 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z328 72),Z4176,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1328 u28 28),(R (R Z5606 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2242,(R Z6614 u104 104),Z2242,Z2242⟩,⟨(R u113 Z2933 113),(R Z7336 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4551 u32 32) u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),(R Z5767 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z6832 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3172 64),Z7550,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z953,Z5234,Z953,Z953⟩,⟨Z1815,(R (R Z6130 u34 34) u98 98),Z1815,Z1815⟩,⟨Z2575,Z7037,Z2575,Z2575⟩,⟨Z3465,(R (R (R (R Z7689 u28 28) u34 34) u98 98) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1149,(R (R Z5459 u32 32) u96 96),Z1149,Z1149⟩,⟨Z2140,(R Z6474 u88 88),Z2140,Z2140⟩,⟨Z2797,(R Z7235 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4326 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5661 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6694,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2990,(R (R Z7356 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R Z694 u16 16),Z4660,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5853,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),(R Z6857 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3263,(R Z7582 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z984,Z5279,Z984,Z984⟩,⟨Z1852,(R (R Z6196 u34 34) u98 98),Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3536,(R (R Z7708 u28 28) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R (R Z7744 u34 34) u98 98) u104 104),(R u65 Z25 65)⟩,⟨Z1025,(R Z5332 u103 103),Z1025,Z1025⟩,⟨(R Z1946 u34 34),Z6278,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2679 u124 124),(R (R Z7120 u28 28) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R Z1197 u88 88),Z5527,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R (R Z6542 u34 34) u98 98),Z2198,Z2198⟩,⟨Z2846,(R Z7267 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z505,Z4487,Z505,Z505⟩,⟨Z1392,(R (R Z5719 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z6775,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R (R Z7501 u28 28) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z5125,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6953,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R (R Z7636 u28 28) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7772 u104 104),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z5371 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1999,Z6394,Z1999,Z1999⟩,⟨Z2750,Z7154,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z289 72),Z4134,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1267 29),Z5567,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2224,Z6586,Z2224,Z2224⟩,⟨Z2867,Z7314,Z2867,Z2867⟩⟩,⟨⟨Z556,(R (R Z4532 u32 32) u96 96),Z556,Z556⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5738 u32 32) u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z6818 u28 28) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7525 u34 34) u98 98),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z922,Z5174,Z922,Z922⟩,⟨Z1783,Z6066,Z1783,Z1783⟩,⟨Z2522,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2522,Z2522⟩,⟨Z3436,(R Z7655 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,(R (R Z5420 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2777,(R Z7215 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z334 72),Z4220,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1335,(R Z5626 u103 103),Z1335,Z1335⟩,⟨(R u60 Z2248 60),(R Z6624 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2946,(R Z7341 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4576,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),Z5802,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z6836 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3206 u128 128),(R (R Z7567 u28 28) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z960,(R Z5250 u103 103),Z960,Z960⟩,⟨Z1824,(R Z6138 u104 104),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z7043 u34 34) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3491,(R (R (R Z7693 u28 28) u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,Z5464,Z1160,Z1160⟩,⟨(R Z2160 u34 34),(R Z6486 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2817,(R Z7241 u28 28),Z2817,Z2817⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1357,(R Z5681 u103 103),Z1357,Z1357⟩,⟨Z2273,Z6735,Z2273,Z2273⟩,⟨(R Z2994 u124 124),(R Z7370 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z722,Z4720,Z722,Z722⟩,⟨(R u29 Z1509 29),(R Z5907 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R (R Z6891 u34 34) u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z989,Z5298,Z989,Z989⟩,⟨(R (R Z1865 u98 98) u104 104),Z6210,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2628,Z7093,Z2628,Z2628⟩,⟨Z3543,(R Z7714 u28 28),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7749 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z1035,Z5342,Z1035,Z1035⟩,⟨(R (R Z1972 u98 98) u104 104),Z6352,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2705,(R (R Z7128 u34 34) u98 98),Z2705,Z2705⟩⟩,⟨⟨Z265,Z3873,Z265,Z265⟩,⟨Z1202,(R (R (R Z5534 u32 32) u96 96) u103 103),Z1202,Z1202⟩,⟨Z2210,(R (R Z6550 u34 34) u98 98),Z2210,Z2210⟩,⟨Z2850,Z7274,Z2850,Z2850⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4516 u32 32) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1396,(R (R Z5724 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z6797,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),(R Z7506 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5139 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z6020,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R (R Z7640 u28 28) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R Z7799 u104 104),(R u65 Z67 65)⟩,⟨Z1101,Z5375,Z1101,Z1101⟩,⟨Z2032,(R Z6408 u28 28),Z2032,Z2032⟩,⟨Z2760,Z7175,Z2760,Z2760⟩⟩,⟨⟨Z298,(R (R Z4147 u32 32) u96 96),Z298,Z298⟩,⟨(R u93 Z1292 93),Z5576,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,Z6596,Z2233,Z2233⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7322 u34 34) u98 98),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4536 u32 32) u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5743 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R Z6822 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7532,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z927,(R (R Z5197 u32 32) u96 96),Z927,Z927⟩,⟨Z1791,Z6086,Z1791,Z1791⟩,⟨(R u49 Z2529 49),(R (R Z6998 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R (R Z7663 u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5434,Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z7225,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4271 u32 32) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1343,Z5645,Z1343,Z1343⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6645,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2959 60),(R Z7346 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5824 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z6842 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,(R Z7571 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z969,(R (R Z5259 u32 32) u96 96),Z969,Z969⟩,⟨Z1828,Z6150,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z7056 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R Z7698 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3811,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1170,Z5477,Z1170,Z1170⟩,⟨Z2172,(R (R Z6501 u28 28) u104 104),Z2172,Z2172⟩,⟨Z2828,(R Z7245 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z470 12),Z4386,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1374,Z5698,Z1374,Z1374⟩,⟨(R (R Z2293 u76 76) u124 124),Z6742,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,(R Z7375 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5077 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),Z5978,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2433 u103 103),(R Z6909 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z7595 u34 34) u98 98),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z995,Z5309,Z995,Z995⟩,⟨(R (R Z1870 u98 98) u104 104),Z6238,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2651,(R Z7099 u104 104),Z2651,Z2651⟩,⟨Z3563,(R Z7721 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7736 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z1005,(R Z5319 u103 103),Z1005,Z1005⟩,⟨(R u109 Z1917 109),(R (R Z6256 u34 34) u98 98),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2667,(R (R (R Z7108 u34 34) u88 88) u98 98),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5504,Z1190,Z1190⟩,⟨(R Z2184 u98 98),(R Z6518 u28 28),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2838 u103 103),(R (R Z7252 u34 34) u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z478,(R (R Z4428 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1383 u28 28),(R (R Z5711 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),Z6759,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3015,(R Z7490 u28 28),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z756 80),Z5093,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,(R (R Z5990 u34 34) u98 98),Z1553,Z1553⟩,⟨(R u80 Z2474 80),(R (R Z6922 u34 34) u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3321,(R Z7608 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R (R Z7755 u34 34) u98 98),Z35⟩,⟨(R Z1041 u88 88),(R (R Z5363 u32 32) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1978,Z6366,Z1978,Z1978⟩,⟨(R u113 Z2720 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3879,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z5540 u32 32) u96 96),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2215,(R (R Z6562 u34 34) u98 98),Z2215,Z2215⟩,⟨(R u64 Z2855 64),Z7290,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4523 u32 32) u96 96) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6807 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3055 60),(R Z7515 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z904,(R (R Z5144 u32 32) u96 96),Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6980 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R Z7805 u104 104),(R u1 Z91 1)⟩,⟨Z1114,Z5388,Z1114,Z1114⟩,⟨Z2041,(R Z6418 u104 104),Z2041,Z2041⟩,⟨Z2769,Z7182,Z2769,Z2769⟩⟩,⟨⟨(R Z322 u8 8),Z4162,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1315,(R (R Z5602 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2239,(R Z6610 u104 104),Z2239,Z2239⟩,⟨(R u113 Z2921 113),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4547 u32 32) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z5752 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6829 u28 28) u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7546,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z5226,Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z6122 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),(R Z7011 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z7674 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R (R (R Z5456 u32 32) u96 96) u103 103),Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R Z6466 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R Z7232 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨Z1348,(R (R Z5657 u32 32) u96 96),Z1348,Z1348⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6674,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2979,(R (R Z7353 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z688,(R Z4647 u103 103),Z688,Z688⟩,⟨(R u93 Z1498 93),Z5846,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z6848 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),(R Z7579 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z980,(R (R Z5264 u32 32) u96 96),Z980,Z980⟩,⟨(R Z1839 u34 34),(R Z6186 u88 88),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2612 113),Z7082,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3528,(R (R Z7705 u28 28) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R (R Z7741 u34 34) u98 98) u104 104),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z5329 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1939,(R Z6264 u104 104),Z1939,Z1939⟩,⟨(R Z2676 u124 124),(R Z7112 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,(R (R Z5521 u32 32) u96 96),Z1194,Z1194⟩,⟨(R Z2188 u98 98),(R (R Z6536 u34 34) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2843,Z7262,Z2843,Z2843⟩⟩,⟨⟨Z502,(R (R Z4470 u32 32) u96 96),Z502,Z502⟩,⟨Z1389,(R (R Z5716 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u45 Z2312 45),(R (R Z6769 u34 34) u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,Z7495,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z807 80),Z5117,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1567 29),(R Z6000 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),(R (R Z6949 u34 34) u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,(R (R (R (R Z7633 u28 28) u34 34) u88 88) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7769 u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z5367 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1990,Z6380,Z1990,Z1990⟩,⟨Z2743,(R Z7145 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u72 Z286 72),Z3883,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1255 29),(R Z5559 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,Z6578,Z2220,Z2220⟩,⟨Z2859,(R (R Z7310 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z551,(R (R Z4528 u32 32) u96 96),Z551,Z551⟩,⟨Z1411,(R (R Z5734 u32 32) u96 96),Z1411,Z1411⟩,⟨Z2329,Z6812,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7522 u34 34) u98 98),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z908,Z5158,Z908,Z908⟩,⟨Z1765,(R Z6058 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6985 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,(R (R Z7652 u88 88) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,Z7833,(R u1 Z101 1)⟩,⟨Z1120,Z5413,Z1120,Z1120⟩,⟨(R Z2053 u8 8),Z6430,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2774,(R (R Z7205 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4210 u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1329 u28 28),(R (R Z5607 u32 32) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2244,(R Z6616 u104 104),Z2244,Z2244⟩,⟨(R u113 Z2934 113),(R Z7337 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4552 u32 32) u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),Z5769,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z6833 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z7553,Z3183,Z3183⟩⟩,⟨⟨Z954,(R (R Z5236 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1817 u103 103),(R (R Z6132 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z7039,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R (R (R Z7690 u28 28) u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3773,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1154,(R (R Z5460 u32 32) u96 96),Z1154,Z1154⟩,⟨(R Z2157 u34 34),(R Z6478 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2807,(R (R (R Z7238 u28 28) u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4327 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5662 u32 32) u96 96),Z1354,Z1354⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6704,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2991,(R (R Z7357 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z695 u16 16),Z4666,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z5855,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),(R Z6858 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7584 u28 28),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z985,(R Z5286 u103 103),Z985,Z985⟩,⟨Z1853,Z6198,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7086,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3538,(R (R Z7709 u28 28) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u65 Z26 65)⟩,⟨Z1029,Z5334,Z1029,Z1029⟩,⟨Z1948,Z6282,Z1948,Z1948⟩,⟨(R Z2680 u124 124),(R Z7121 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨(R Z1198 u88 88),Z5531,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(R (R Z6544 u34 34) u98 98),Z2199,Z2199⟩,⟨Z2847,(R Z7269 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4513 u32 32) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1393,(R (R Z5720 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u109 Z2316 109),(R Z6794 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5127 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6008,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R (R Z7637 u28 28) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R Z7773 u104 104),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z5372 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2001,(R Z6402 u88 88),Z2001,Z2001⟩,⟨Z2752,Z7155,Z2752,Z2752⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R u93 Z1281 93),Z5568,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,⟨(R (R Z2887 u104 104) u128 128),Z7318,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z557,(R (R Z4533 u32 32) u96 96),Z557,Z557⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5739 u32 32) u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (R Z7526 u34 34) u98 98),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z923,Z5176,Z923,Z923⟩,⟨Z1787,(R Z6070 u104 104),Z1787,Z1787⟩,⟨(R u49 Z2523 49),(R (R Z6994 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,(R (R Z7660 u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5422,Z1131,Z1131⟩,⟨(R u45 Z2084 45),Z6442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,(R (R Z7217 u34 34) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z340,Z4240,Z340,Z340⟩,⟨Z1336,Z5632,Z1336,Z1336⟩,⟨(R u12 Z2249 12),Z6636,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z2949 60),(R (R (R Z7343 u28 28) u34 34) u98 98),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z618,(R Z4592 u103 103),Z618,Z618⟩,⟨(R u93 Z1490 93),Z5809,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R (R Z6839 u34 34) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7568 u34 34) u88 88) u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z962,Z5253,Z962,Z962⟩,⟨Z1825,(R Z6140 u104 104),Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z7050,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,(R (R (R Z7694 u28 28) u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3799,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1165,(R Z5473 u103 103),Z1165,Z1165⟩,⟨(R Z2162 u34 34),(R (R (R Z6494 u28 28) u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2818,(R Z7242 u28 28),Z2818,Z2818⟩⟩,⟨⟨Z459,(R (R Z4378 u32 32) u96 96),Z459,Z459⟩,⟨Z1358,(R Z5682 u103 103),Z1358,Z1358⟩,⟨Z2279,(R Z6736 u88 88),Z2279,Z2279⟩,⟨(R Z2995 u124 124),(R Z7371 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z724,(R (R Z5062 u32 32) u96 96),Z724,Z724⟩,⟨(R u29 Z1510 29),Z5966,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2420 109),Z6895,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z7590 u34 34) u98 98),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z990,Z5299,Z990,Z990⟩,⟨(R (R Z1866 u98 98) u104 104),Z6212,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u60 Z2645 60),(R Z7095 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3545,(R Z7715 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7750 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z5343,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6354 u88 88),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1205,(R (R Z5535 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2211,(R (R Z6552 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u64 Z2851 64),Z7275,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4518 u32 32) u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1401,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6800,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),(R Z7508 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z6022,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R Z6973 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R (R Z7641 u28 28) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R Z7800 u104 104),(R u65 Z69 65)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z2033,(R (R Z6410 u34 34) u98 98),Z2033,Z2033⟩,⟨Z2762,(R Z7176 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z300,(R (R Z4148 u32 32) u96 96),Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R Z5598 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,(R Z6602 u104 104),Z2235,Z2235⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7323,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4538 u32 32) u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z5745 u32 32) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R Z6823 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7533,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z930,Z5198,Z930,Z930⟩,⟨Z1799,Z6094,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z7001 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R Z7667 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z5436,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6458 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,(R (R Z7227 u28 28) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4272 u32 32) u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1344,(R (R Z5653 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2253,Z6648,Z2253,Z2253⟩,⟨(R u60 Z2962 60),(R Z7348 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4624 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5827 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R (R Z6843 u34 34) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3216 64),(R Z7572 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z970,(R (R (R Z5260 u32 32) u96 96) u103 103),Z970,Z970⟩,⟨Z1835,Z6154,Z1835,Z1835⟩,⟨(R u113 Z2602 113),(R Z7057 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R Z7699 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,⟨Z1172,(R Z5482 u103 103),Z1172,Z1172⟩,⟨Z2174,(R (R Z6502 u28 28) u104 104),Z2174,Z2174⟩,⟨Z2831,(R (R Z7248 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z471 12),(R Z4390 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1375,Z5701,Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6753 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3003 60),Z7380,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z747 u16 16),Z5078,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6910,Z2435,Z2435⟩,⟨Z3317,(R Z7597 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z996,Z5313,Z996,Z996⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨Z2660,Z7100,Z2660,Z2660⟩,⟨Z3564,(R Z7727 u28 28),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7737 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1008,Z5323,Z1008,Z1008⟩,⟨(R Z1920 u103 103),Z6258,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2670,(R Z7109 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5505,Z1191,Z1191⟩,⟨Z2185,(R Z6520 u28 28),Z2185,Z2185⟩,⟨(R Z2839 u103 103),(R (R Z7253 u34 34) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z491,Z4442,Z491,Z491⟩,⟨(R Z1384 u28 28),(R (R Z5712 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2302 45),Z6760,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,(R (R Z7491 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5104 u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),(R (R Z5992 u34 34) u98 98),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6925,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3325,(R Z7610 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z7756 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z5364 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1983,Z6368,Z1983,Z1983⟩,⟨Z2731,(R (R Z7135 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z277 72),Z3880,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z5541 u32 32) u96 96),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2217,(R (R Z6564 u34 34) u98 98),Z2217,Z2217⟩,⟨Z2856,Z7307,Z2856,Z2856⟩⟩,⟨⟨Z524,(R (R (R Z4524 u32 32) u96 96) u103 103),Z524,Z524⟩,⟨Z1408,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R Z6808 u34 34) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7516 u28 28),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z905,(R (R Z5146 u32 32) u96 96),Z905,Z905⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z6982 u28 28) u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z7808 u104 104),(R u1 Z92 1)⟩,⟨Z1117,Z5389,Z1117,Z1117⟩,⟨Z2042,Z6422,Z2042,Z2042⟩,⟨Z2771,Z7184,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),Z4163,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1316,(R (R Z5603 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2240,(R Z6611 u104 104),Z2240,Z2240⟩,⟨(R u113 Z2927 113),(R Z7334 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4548 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),(R Z5753 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z6830 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7547,Z3158,Z3158⟩⟩,⟨⟨Z936,(R Z5227 u103 103),Z936,Z936⟩,⟨(R Z1813 u103 103),(R Z6126 u28 28),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7014 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z7679 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R (R Z5457 u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2133,(R Z6470 u88 88),Z2133,Z2133⟩,⟨Z2795,(R Z7233 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z408 1),Z4312,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5658 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u60 Z2259 60),Z6680,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2982,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z692 u16 16),(R Z4648 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z5848,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6852,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),(R (R Z7580 u28 28) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z981,(R (R Z5266 u32 32) u96 96),Z981,Z981⟩,⟨(R Z1840 u34 34),(R Z6190 u28 28),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2613 113),(R Z7083 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,(R (R Z7706 u28 28) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u65 Z23 65)⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨Z1940,Z6270,Z1940,Z1940⟩,⟨Z2677,(R (R (R Z7118 u28 28) u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1195 u88 88),Z5522,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2189,Z2189⟩,⟨Z2844,(R Z7265 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z503,(R (R Z4471 u32 32) u96 96),Z503,Z503⟩,⟨Z1390,(R (R (R Z5717 u32 32) u96 96) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z6770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z7496,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5118,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1568 29),Z6002,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),Z6950,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R (R Z7634 u28 28) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R Z7770 u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z5368 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,Z6382,Z1996,Z1996⟩,⟨Z2748,(R Z7148 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z287 72),Z3884,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1260 29),(R Z5560 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u64 Z2860 64),Z7311,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z554,(R (R Z4530 u32 32) u96 96),Z554,Z554⟩,⟨Z1412,(R (R Z5736 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6813,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z920,(R Z5168 u103 103),Z920,Z920⟩,⟨Z1770,(R (R Z6062 u34 34) u98 98),Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6987 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,(R Z7653 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,Z5414,Z1121,Z1121⟩,⟨(R Z2054 u8 8),Z6434,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2775,Z7206,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4211 u32 32) u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1330 u28 28),Z5610,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u60 Z2245 60),(R Z6620 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2939 113),(R Z7339 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4556,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),Z5774,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z6834 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3202,Z7555,Z3202,Z3202⟩⟩,⟨⟨Z957,(R (R Z5247 u32 32) u96 96),Z957,Z957⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z7041 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R (R (R Z7691 u28 28) u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3774,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1155,(R (R Z5462 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2158 u34 34),(R Z6482 u88 88),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2810,(R Z7239 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4328 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5674,Z1355,Z1355⟩,⟨Z2269,(R (R Z6721 u34 34) u98 98),Z2269,Z2269⟩,⟨Z2992,(R (R Z7358 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z696,Z4671,Z696,Z696⟩,⟨(R u29 Z1507 29),Z5856,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6865,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3266 64),(R Z7585 u28 28),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z986,(R Z5288 u103 103),Z986,Z986⟩,⟨Z1854,(R Z6202 u104 104),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7088,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,(R Z7712 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R (R Z7746 u34 34) u98 98) u104 104),(R u65 Z27 65)⟩,⟨Z1030,Z5335,Z1030,Z1030⟩,⟨Z1960,Z6286,Z1960,Z1960⟩,⟨Z2681,(R Z7124 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨(R Z1199 u88 88),(R (R Z5532 u32 32) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2204,(R (R Z6546 u34 34) u98 98),Z2204,Z2204⟩,⟨(R u64 Z2848 64),(R Z7270 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4514 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,(R (R Z5721 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R Z6795 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z7503 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5131,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z6014,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6965,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7638 u28 28) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7778,(R u65 Z64 65)⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨Z2003,(R Z6404 u88 88),Z2003,Z2003⟩,⟨Z2754,Z7159,Z2754,Z2754⟩⟩,⟨⟨Z291,Z4143,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5572,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6590,Z2230,Z2230⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7320 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z558,(R (R Z4534 u32 32) u96 96),Z558,Z558⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5741 u32 32) u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2334 45),(R Z6820 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7527 u34 34) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,Z5177,Z924,Z924⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R (R Z6995 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7661 u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R Z5423 u103 103),Z1138,Z1138⟩,⟨(R u45 Z2089 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,(R Z7219 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z343,Z4258,Z343,Z343⟩,⟨Z1341,Z5633,Z1341,Z1341⟩,⟨(R u60 Z2250 60),Z6638,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2957 60),(R Z7344 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4596,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5819 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2381,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2381,Z2381⟩,⟨(R Z3208 u128 128),(R Z7569 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z967,Z5254,Z967,Z967⟩,⟨Z1826,Z6142,Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z7054,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R (R (R Z7695 u28 28) u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3800,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1167,Z5474,Z1167,Z1167⟩,⟨Z2165,(R (R (R Z6496 u28 28) u34 34) u98 98),Z2165,Z2165⟩,⟨Z2820,(R Z7243 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4379 u32 32) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1359,Z5693,Z1359,Z1359⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6737 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),(R Z7372 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z741,Z5071,Z741,Z741⟩,⟨(R u93 Z1531 93),Z5974,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z6905 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7591 u34 34) u98 98),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z992,Z5302,Z992,Z992⟩,⟨(R (R Z1867 u98 98) u104 104),Z6218,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u60 Z2646 60),(R Z7096 u28 28),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3546,(R Z7716 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7751 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),Z5345,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6356 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7130 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1208,(R (R Z5536 u32 32) u96 96),Z1208,Z1208⟩,⟨Z2212,(R (R Z6554 u34 34) u98 98),Z2212,Z2212⟩,⟨Z2852,Z7280,Z2852,Z2852⟩⟩,⟨⟨Z512,(R (R Z4519 u32 32) u96 96),Z512,Z512⟩,⟨Z1402,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2321 109),Z6801,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),(R Z7509 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5141 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u96 96),Z6024,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z7801 u104 104),Z88⟩,⟨Z1107,Z5378,Z1107,Z1107⟩,⟨Z2035,(R (R Z6412 u34 34) u98 98),Z2035,Z2035⟩,⟨Z2763,(R Z7177 u28 28),Z2763,Z2763⟩⟩,⟨⟨Z318,Z4156,Z318,Z318⟩,⟨(R u93 Z1299 93),(R (R Z5599 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,(R Z6604 u104 104),Z2236,Z2236⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7324 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4539 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5746 u32 32) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R Z6824 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z931,(R (R Z5211 u32 32) u96 96),Z931,Z931⟩,⟨Z1800,Z6106,Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z7003,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,(R Z7668 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z5443 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6460 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,(R (R (R Z7228 u34 34) u88 88) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4276,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1345,(R (R Z5654 u32 32) u96 96),Z1345,Z1345⟩,⟨(R u60 Z2254 60),Z6654,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2965,(R Z7349 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5830 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R (R Z6844 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,(R Z7574 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z971,(R (R Z5261 u32 32) u96 96),Z971,Z971⟩,⟨Z1836,Z6156,Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,(R Z7700 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3821,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1174,Z5495,Z1174,Z1174⟩,⟨Z2175,(R (R Z6503 u28 28) u104 104),Z2175,Z2175⟩,⟨(R Z2834 u103 103),(R (R (R Z7249 u34 34) u98 98) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4392 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1376,(R (R Z5708 u32 32) u96 96),Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R (R Z6754 u34 34) u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3005 60),Z7381,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z748 u16 16),Z5079,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5982 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2452 64),Z6918,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨Z999,(R (R Z5316 u32 32) u96 96),Z999,Z999⟩,⟨(R u45 Z1873 45),(R Z6246 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2661,Z7101,Z2661,Z2661⟩,⟨Z3566,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7738 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z1017,Z5325,Z1017,Z1017⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨Z2673,(R (R Z7110 u88 88) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z5508,Z1192,Z1192⟩,⟨(R Z2186 u98 98),(R Z6526 u28 28),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2840,(R (R Z7254 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z492,Z4447,Z492,Z492⟩,⟨(R Z1385 u28 28),(R (R Z5713 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2304 45),Z6766,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,Z7492,Z3037,Z3037⟩⟩,⟨⟨Z776,(R Z5107 u103 103),Z776,Z776⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R Z6947 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R (R Z7757 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5365 u32 32) u96 96) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1984,Z6374,Z1984,Z1984⟩,⟨Z2734,(R Z7137 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z284 72),Z3881,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1227 u8 8) u32 32),Z5545,(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2218,(R Z6570 u104 104),Z2218,Z2218⟩,⟨(R u64 Z2857 64),(R Z7308 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z531,(R (R Z4526 u32 32) u96 96),Z531,Z531⟩,⟨Z1409,(R (R Z5732 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7517 u28 28),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z906,(R (R Z5147 u32 32) u96 96),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6983 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,Z7819,(R u1 Z99 1)⟩,⟨Z1118,(R Z5391 u103 103),Z1118,Z1118⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,⟨Z2772,Z7202,Z2772,Z2772⟩⟩,⟨⟨(R Z325 u8 8),Z4167,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1327,(R (R Z5604 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2241,(R Z6612 u104 104),Z2241,Z2241⟩,⟨(R u113 Z2928 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4550 u32 32) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),(R Z5762 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R (R Z6831 u28 28) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3169 64),Z7548,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z941,Z5231,Z941,Z941⟩,⟨(R Z1814 u103 103),(R Z6128 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z7017,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R (R Z7688 u28 28) u34 34) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1148,(R (R Z5458 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2136,(R Z6472 u88 88),Z2136,Z2136⟩,⟨Z2796,(R Z7234 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5659 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u12 Z2260 12),Z6692,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,(R (R Z7355 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z693 u16 16),Z4651,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5849,Z1500,Z1500⟩,⟨(R u45 Z2396 45),(R Z6856 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3261 u128 128),(R Z7581 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z983,(R (R Z5267 u32 32) u96 96),Z983,Z983⟩,⟨(R Z1842 u34 34),(R (R Z6194 u34 34) u98 98),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2614 113),(R Z7084 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3533,(R (R Z7707 u28 28) u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R (R Z7743 u34 34) u98 98) u104 104),(R u65 Z24 65)⟩,⟨Z1024,Z5331,Z1024,Z1024⟩,⟨(R Z1945 u34 34),Z6272,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2678 u124 124),(R Z7119 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R Z1196 u88 88),(R Z5524 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2197,Z2197⟩,⟨(R u64 Z2845 64),(R Z7266 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z504,(R Z4483 u103 103),Z504,Z504⟩,⟨Z1391,(R (R Z5718 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u109 Z2314 109),(R Z6771 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z7498,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5121,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1569 29),Z6004,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),Z6952,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7771 u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5369 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1998,Z6386,Z1998,Z1998⟩,⟨Z2749,Z7152,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z288 72),Z3885,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1266 29),(R Z5562 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2223,Z6582,Z2223,Z2223⟩,⟨Z2863,Z7313,Z2863,Z2863⟩⟩,⟨⟨Z555,(R (R Z4531 u32 32) u96 96),Z555,Z555⟩,⟨Z1441,(R (R Z5737 u32 32) u96 96),Z1441,Z1441⟩,⟨(R u45 Z2331 45),Z6815,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3066 60),(R (R Z7524 u34 34) u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z921,Z5172,Z921,Z921⟩,⟨Z1772,(R (R Z6064 u34 34) u98 98),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(R Z7654 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,Z5417,Z1127,Z1127⟩,⟨(R Z2055 u8 8),Z6438,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2776,Z7210,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4212 u32 32) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1333 u28 28),Z5618,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2246 12),(R Z6622 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2942,(R Z7340 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4560 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),(R Z5792 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6835 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z7562,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z959,Z5249,Z959,Z959⟩,⟨Z1823,Z6136,Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R Z7042 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R (R (R Z7692 u28 28) u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3793,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1158,(R (R Z5463 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2159,(R Z6484 u88 88),Z2159,Z2159⟩,⟨Z2815,(R (R Z7240 u28 28) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5675,Z1356,Z1356⟩,⟨Z2270,Z6734,Z2270,Z2270⟩,⟨(R Z2993 u124 124),(R (R Z7360 u34 34) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4680,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z5859,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6867,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3267 64),(R (R Z7588 u34 34) u98 98),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z988,(R Z5291 u103 103),Z988,Z988⟩,⟨Z1864,Z6207,Z1864,Z1864⟩,⟨Z2626,Z7089,Z2626,Z2626⟩,⟨Z3542,(R Z7713 u28 28),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7748 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z1031,Z5339,Z1031,Z1031⟩,⟨(R (R Z1971 u98 98) u104 104),Z6350,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u49 Z2682 49),(R Z7125 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1200,(R (R Z5533 u32 32) u96 96),Z1200,Z1200⟩,⟨Z2209,(R (R Z6548 u34 34) u98 98),Z2209,Z2209⟩,⟨(R u64 Z2849 64),Z7273,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4515 u32 32) u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1395,(R (R Z5723 u32 32) u96 96),Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R (R Z6796 u34 34) u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),(R Z7505 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5138 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R (R Z7639 u28 28) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z7798 u104 104),(R u65 Z66 65)⟩,⟨Z1096,(R Z5374 u103 103),Z1096,Z1096⟩,⟨Z2031,(R Z6406 u28 28),Z2031,Z2031⟩,⟨Z2757,Z7174,Z2757,Z2757⟩⟩,⟨⟨Z292,(R (R Z4146 u32 32) u96 96),Z292,Z292⟩,⟨(R u93 Z1287 93),Z5573,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z6594,Z2231,Z2231⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7321 u28 28),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4535 u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5742 u32 32) u96 96),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z6821 u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7529 u34 34) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z5194,Z926,Z926⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R Z6996 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R (R Z7662 u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z5432 u32 32) u96 96),Z1139,Z1139⟩,⟨Z2107,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2107,Z2107⟩,⟨Z2781,Z7224,Z2781,Z2781⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4270 u32 32) u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1342,Z5636,Z1342,Z1342⟩,⟨(R u12 Z2251 12),Z6644,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z2958 60),(R (R Z7345 u28 28) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4600,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5823 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z6841 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3209,(R (R Z7570 u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z968,(R (R Z5258 u32 32) u96 96),Z968,Z968⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z7055,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R (R Z7697 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3803,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1169,Z5475,Z1169,Z1169⟩,⟨Z2166,(R Z6498 u28 28),Z2166,Z2166⟩,⟨Z2822,(R Z7244 u28 28),Z2822,Z2822⟩⟩,⟨⟨Z466,(R (R Z4380 u32 32) u96 96),Z466,Z466⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6738 u34 34) u98 98),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),(R Z7373 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z5075,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),Z5976,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R (R Z6907 u34 34) u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7592 u34 34) u98 98),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z993,Z5306,Z993,Z993⟩,⟨(R Z1869 u104 104),Z6220,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2648 60),(R (R Z7097 u34 34) u98 98),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3547,(R Z7719 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R (R Z7752 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),Z5350,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1975 u98 98),(R Z6358 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2714 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1214,(R (R Z5537 u32 32) u96 96),Z1214,Z1214⟩,⟨Z2213,(R (R Z6556 u34 34) u98 98),Z2213,Z2213⟩,⟨Z2853,Z7281,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4520 u32 32) u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z6803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R (R Z7512 u28 28) u34 34) u98 98),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z883,(R (R Z5142 u32 32) u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6975 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7803 u104 104),(R u1 Z89 1)⟩,⟨Z1108,Z5380,Z1108,Z1108⟩,⟨Z2036,Z6414,Z2036,Z2036⟩,⟨Z2764,(R (R Z7178 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z320,(R Z4159 u103 103),Z320,Z320⟩,⟨Z1304,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1304,Z1304⟩,⟨Z2237,(R Z6606 u104 104),Z2237,Z2237⟩,⟨(R u49 Z2895 49),Z7328,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4540 u32 32) u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5748 u32 32) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6825 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z932,(R (R Z5224 u32 32) u96 96),Z932,Z932⟩,⟨Z1801,Z6114,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z7004,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R Z7669 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R (R Z5454 u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,(R (R Z7230 u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4280,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1346,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1346,Z1346⟩,⟨(R u12 Z2255 12),Z6658,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2971,(R Z7350 u28 28),Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4636 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5834 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R (R Z6845 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,(R Z7575 u88 88),Z3255,Z3255⟩⟩,⟨⟨Z972,(R (R Z5262 u32 32) u96 96),Z972,Z972⟩,⟨Z1837,Z6170,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7060 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,(R Z7701 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3823,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1186,Z5497,Z1186,Z1186⟩,⟨Z2178,(R (R Z6504 u28 28) u104 104),Z2178,Z2178⟩,⟨(R Z2836 u103 103),(R (R Z7250 u34 34) u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4426 u32 32) u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1380,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6755,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3006 60),Z7383,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z750,Z5081,Z750,Z750⟩,⟨(R u93 Z1536 93),(R Z5984 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2457 u16 16),(R Z6920 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7605 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z1001,Z5317,Z1001,Z1001⟩,⟨(R u109 Z1905 109),(R Z6251 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2664,Z7103,Z2664,Z2664⟩,⟨Z3569,(R (R Z7734 u34 34) u98 98),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36289 ok36289)
