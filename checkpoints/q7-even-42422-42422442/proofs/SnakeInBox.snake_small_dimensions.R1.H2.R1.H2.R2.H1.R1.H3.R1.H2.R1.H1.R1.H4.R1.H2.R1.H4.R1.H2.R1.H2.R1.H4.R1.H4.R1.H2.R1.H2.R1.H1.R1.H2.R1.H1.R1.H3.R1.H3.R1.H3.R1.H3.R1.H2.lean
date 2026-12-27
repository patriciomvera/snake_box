import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s40666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 140751447654448) (lf 57349)) (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 140750441906360) (lf 8265006135112823734324) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925227) (lf 738667307118886924) (lf 1925227) (lf 1925227))) (node (node (lf 1188989885655097348) (lf 3219847) (lf 1153055660864077932) (lf 1188989885655097348)) (node (lf 61026184060943) (lf 138551887888456) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 1130533258238197772) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946225) (lf 6125057704176870785044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182836929063844724740) (lf 878296495940796446) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 864774696573861912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 1130531060825522212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815033) (lf 9076843001849941131286) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 900827139937992756) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 864791195288076342) (lf 516123) (lf 516123)) (node (lf 1990887) (lf 140753998102555) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 882795691481890852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3244369) (lf 8560226100085774745656) (lf 1597579)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302198279) (lf 8855337975369133785142) (lf 5302198279) (lf 5302198279)) (node (lf 68726792429613) (lf 738668406630514702) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 756691609017630744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1130538755930636302) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363537) (lf 7674728321559367811092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 94569275613228) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957911) (lf 9298239960631389061144) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 138001057775664) (lf 778315) (lf 778315)) (node (lf 1153060609606975676) (lf 1098968476816801824) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1540244) (lf 963875884313002048) (lf 1540244) (lf 1540244)) (node (lf 8389140541) (lf 1080976072030158924) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 882780298318970888) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 9076680879959936892964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 8781587035567761784900) (lf 10000343173)) (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1080973869248528456) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 9076536752677232869390) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 92369177919512) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 140754333892628) (lf 132506252353741) (lf 132506252353741)) (node (lf 16309182643) (lf 1062931982679539734) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546404981246148614) (lf 783720904101576748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1107986671322202139) (lf 794719) (lf 794719)) (node (lf 1157563658807279808) (lf 936849882931986464) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 53328528793625) (lf 131954482479182) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 7379517379178834346028) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 936823494652854280) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 1153052357497307172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 122887) (lf 3244399) (lf 1153049061915164752) (lf 122887)) (node (lf 90671650296583557193433100) (lf 117659958689846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1130517864806744072) (lf 15772262603) (lf 15772262603)) (node (lf 61030076637231) (lf 8707908115977032499214) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 9297942723055982067736) (lf 134702322573477) (lf 134702322573477)) (node (lf 14161584277) (lf 16844718112) (lf 14161584277) (lf 14161584277)) (node (lf 974951) (lf 936831191234248726) (lf 974951) (lf 974951))) (node (node (lf 7896026205551489900678) (lf 819750800632234030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719529) (lf 9298167906335885885470) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321425) (lf 1130533264412213352) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 140753058463776) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 10201186328) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 8855301942174068244526) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 8707800026287440527368) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1153051258119880742) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260743) (lf 1071986461069115440) (lf 9518673074317735018500)) (node (lf 88859811120685952352403462) (lf 12080971828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 9298077846437966217268) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 3441021) (lf 1153056760912593012) (lf 110512261111941)) (node (lf 91277957943850287122169870) (lf 131955086458956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936861435992506508) (lf 140754333827084) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695761) (lf 8560027921910960783380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243022086067363844) (lf 819744752982736926) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 65424767508503) (lf 7896107267041817853976) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101255881) (lf 1130538757407031332) (lf 15101255881) (lf 15101255881)) (node (lf 206715971502136) (lf 9076870023447705403414) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416393367) (lf 963877534721294388) (lf 12416393367) (lf 12416393367)) (node (lf 1548467) (lf 900825489865244736) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 666607513789169672) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 1098968476816900132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1153035866164822072) (lf 1089541)) (node (lf 101716168335497) (lf 11543363628) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762757857286) (lf 963870381587415094) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 139104396091627) (lf 1071934784021987342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 1376419) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 6715326495137909162008) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1130493676355878932) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419314385) (lf 8707800032884510294036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 17044108140563) (lf 107214464679988) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 138004547862576) (lf 1827019) (lf 1827019)) (node (lf 210014640652350) (lf 936839987327189024) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18144022421519) (lf 109962102161480) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559221) (lf 138549740404814) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 1071931485487104008) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 8781587017975575740452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1135024762163740750) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855504637150434525356) (lf 1153012773601722382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 1597518) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 137998776008726) (lf 131956429430988) (lf 131956429430988)) (node (lf 8389566565) (lf 738672805482364950) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171548823) (lf 878307491996762156) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 1130531062973005892) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 936856480001851424) (lf 3219847) (lf 3219847))) (node (node (lf 1297089471455674392) (lf 1135030262339436640) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4228309023) (lf 900814488709169196) (lf 4228309023) (lf 4228309023)) (node (lf 909415) (lf 7674674271766769500168) (lf 909415) (lf 909415)) (node (lf 3309873) (lf 140748628820006) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 1153051260938453072) (lf 9597689991)) (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1130537656016338952) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 1153052356020912142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95668115988614) (lf 774708756306296856) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859493557) (lf 7527082313574408159256) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443285653) (lf 138004279394336) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 9076626829067826954262) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 819749701456150572) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668560) (lf 140754334580840) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457291) (lf 140753326932000) (lf 3457291) (lf 3457291))) (node (node (lf 10773348927598900822020) (lf 138548666662936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568176) (lf 7896125293534955274286) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132506789404873) (lf 1153035862943596552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 936849882931986480) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1108016358136594480) (lf 1335429)) (node (lf 100616656707719) (lf 13691584588) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512800755716) (lf 9298167918430513791028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015105872015) (lf 16107044942) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449747535) (lf 1130494775464869902) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992464) (lf 936830091722620948) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 900827138461597726) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 8265060162915189489688) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843353) (lf 1130511269750145062) (lf 1843353) (lf 1843353)) (node (lf 2072701) (lf 747687700647411744) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 900827140072210486) (lf 12416393353) (lf 12416393353)) (node (lf 1564843) (lf 109962437705800) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 1153002877594271752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 7674674287159932289060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1153051259327840312) (lf 4630585349)) (node (lf 128105521160357) (lf 138550008840236) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 738668407435853838) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1206988890263601156) (lf 11678277678) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369155863667154990) (lf 711652309242986520) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 101553901350691461298487368) (lf 1130504671472320532) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011597586640) (lf 9076843000750429503508) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 47832447000599) (lf 112161460944931) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 138005219033136) (lf 2056395) (lf 2056395)) (node (lf 141304224686305) (lf 140748628738080) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 7379481350381815316524) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 7674584199774221926408) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 1153051260133146692) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130484879457419272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1107963581577953294) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794823) (lf 15033172003) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864357) (lf 6715398552731947221016) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 1130531059885998102) (lf 1990867) (lf 1990867)) (node (lf 139104664576181) (lf 8560027923010472411158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 864777995108745246) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 140750642249760) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 11275534360) (lf 319523) (lf 319523)) (node (lf 516127) (lf 7084360467899201519662) (lf 516127) (lf 516127)) (node (lf 843815) (lf 9076626821371245559816) (lf 843815) (lf 843815)) (node (lf 3424565) (lf 8707745999584586399782) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1153056758496673872) (lf 11208351879)) (node (lf 1062952877763674276) (lf 123158187999296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 137998104789004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 8707538824106122330132) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 7084369463003828371480) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667543) (lf 135247849324571) (lf 7986667543) (lf 7986667543)) (node (lf 135805928259798) (lf 8707745990788493377558) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 1008900885806055468) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843811) (lf 1130538762238869612) (lf 843811) (lf 843811)) (node (lf 3260685) (lf 140753863868448) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 98966650126366) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208974138999439392) (lf 1080959575597367342) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 128108474212521) (lf 8781713103371979554824) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 936856480001851440) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 7674728341350577111096) (lf 1335431)) (node (lf 6715398561535624495238) (lf 16107503728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 8265006136212335362102) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478765) (lf 6051207674188580175886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 138552827412566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 1130517865209397262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363565) (lf 140747420860436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147957909) (lf 963877533244899358) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 1134990677303214104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1130534359494672422) (lf 778333) (lf 778333)) (node (lf 1711436585126035516) (lf 936838887815544864) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 221195) (lf 1135007172595253302) (lf 221195) (lf 221195)) (node (lf 2056363) (lf 1135017068535447624) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 8707538817509052563464) (lf 7047258181) (lf 7047258181)) (node (lf 3277089) (lf 7674728330355460833316) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 1153055657374416952) (lf 2483200005)) (node (lf 1044936279962468516) (lf 109962840309806) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047094345) (lf 7896125303430559924288) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091597) (lf 8560027918612425900046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 12215148598) (lf 13758472331) (lf 13758472331)) (node (lf 3557187603) (lf 810740302104395800) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078771784) (lf 1130533258775068692) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443662547) (lf 1153056754470141972) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 123156577935456) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 6641611579735509680158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 130849266073632) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 122058542669974) (lf 1080976073842098252) (lf 122058542669974) (lf 122058542669974)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 7674593206973476683784) (lf 16443547813) (lf 16443547813)) (node (lf 3506477) (lf 1153049058962374692) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 1153056757691367492) (lf 2617319431)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 1130494775062216712) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 8560226076996030562318) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863866925062) (lf 16107462768) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 783709903281045528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1130538756467507222) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1153011674626949142) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 1080971124496269356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 9298077834343338311710) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348640) (lf 1130534362313244752) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3547567) (lf 1107999865461932064) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 8707745983091911983112) (lf 16577847527) (lf 16577847527)) (node (lf 3178809) (lf 8781587019075087368230) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 1153056760107286632) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 13422411848) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 1130504670935449612) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 936830091722489876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 1134996726496591896) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7896026202248525037592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 137999715532836) (lf 16577716439) (lf 16577716439)) (node (lf 135805122822326) (lf 8781587010278994346006) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338296188937) (lf 819754099167117364) (lf 31338296188937) (lf 31338296188937)) (node (lf 499763) (lf 95668786544686) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 1130538762373087342) (lf 1990885) (lf 1990885)) (node (lf 3260687) (lf 7231871364596804927524) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113757855906) (lf 112160789856286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 7379517383576880857140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8855486620552901755048) (lf 1153052355618258952) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178821) (lf 1062963868517138480) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 1062977062656868400) (lf 90117)) (node (lf 10846928735012479320070) (lf 138549069316126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 900818886755680308) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 76969035431948) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325703) (lf 3375485) (lf 1153056760375722092) (lf 92919001325703)) (node (lf 61026049810471) (lf 13690847308) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1130534357749841932) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 738671705970737172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 783715955963707422) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 8855301930079440338968) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 1130533259848810532) (lf 1843415) (lf 1843415)) (node (lf 7852597305) (lf 1153049058022850582) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893333) (lf 918833290969448500) (lf 10268893333) (lf 10268893333)) (node (lf 417835) (lf 900819992307105846) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 140754334695542) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 936838887815643172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3342673) (lf 8707800052675719594040) (lf 1335443)) (node (lf 101716168335525) (lf 105564659515436) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912925769) (lf 9298059833138968330294) (lf 6912925769) (lf 6912925769)) (node (lf 68726792233005) (lf 747675606019473422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 10603487262) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622125) (lf 6346391613663047041048) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 140754333843470) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347177) (lf 8560172037099036901396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 107213927809068) (lf 1220741) (lf 1220741)) (node (lf 135802102669491) (lf 783718704742776862) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 138001863180336) (lf 778267) (lf 778267)) (node (lf 1153060609606910140) (lf 1107975676205760544) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1540236) (lf 963877535526600768) (lf 1540236) (lf 1540236)) (node (lf 4094074925) (lf 1135019267558703180) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 936823494652723208) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 1153029267752779812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 9002947964452679057476) (lf 11074084997)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 9298122893429356281928) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 1153011674090078222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758734477) (lf 13691543628) (lf 13758734477) (lf 13758734477)) (node (lf 12282388627) (lf 1080956279747117080) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 137998775877654) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056519836713138) (lf 1107967979624333334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 810742501865848876) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 9297942726354516951070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 1062950674377408544) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 138549404860494) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 860263) (lf 1044909887320358920) (lf 860263) (lf 860263)) (node (lf 3178801) (lf 1153056755543883812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 8781713142954398154832) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 123157516910646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1130531058946473992) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 1153049057485979662) (lf 7449927759) (lf 7449927759))) (node (node (lf 86871016292486) (lf 92369177567256) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 6715425574329711493144) (lf 134702322573461) (lf 134702322573461)) (node (lf 2007237) (lf 138001057775648) (lf 2007237) (lf 2007237)) (node (lf 974935) (lf 1107967979624464406) (lf 974935) (lf 974935))) (node (node (lf 7896026205551422750854) (lf 878301994572759086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 9298239963929923944478) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821471) (lf 1130534363923857512) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 1071986461069115424) (lf 3293449) (lf 3293449))) (node (node (lf 10773132750418740527108) (lf 117657945423896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221944865) (lf 9298023799943902789678) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584161895) (lf 8781587002582412951560) (lf 7584161895) (lf 7584161895)) (node (lf 3391803) (lf 9076870032243798425638) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1099008059235991600) (lf 1106053)) (node (lf 100617059377319) (lf 12215189558) (lf 100617059377319) (lf 100617059377319)) (node (lf 55530505150469) (lf 1008905279020580916) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040943819) (lf 9002749775282748817420) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697804) (lf 1130485979371716622) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722695729) (lf 1153012774004375572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 878301993499017246) (lf 10268876947) (lf 10268876947)) (node (lf 30239992635415) (lf 8855337958876459368472) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255833) (lf 140754334023716) (lf 15101255833) (lf 15101255833)) (node (lf 2072827) (lf 1153052356557783062) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 1008905283517022260) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 918839888374759488) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 666607514862911496) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1107975676205858852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3424599) (lf 9076843020541638803512) (lf 872488965)) (node (lf 128105521160359) (lf 117659287601196) (lf 128105521160359) (lf 128105521160359)) (node (lf 1468229558850879494) (lf 1080963973643878454) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 132507057873101) (lf 1107963581577822222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 909820592747806859) (lf 11544059948) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369129474381430828) (lf 7084261376612771282968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 62127843418185) (lf 1130494775867523092) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837160) (lf 9076734914359372414996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 17044108140551) (lf 100066833752118) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669479) (lf 6641602572536254922782) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 138004682096688) (lf 2056415) (lf 2056415)) (node (lf 210014640521278) (lf 1062940778772611104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86441664369572614550798358) (lf 109964249645128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 1008923975550238806) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1107960283042938888) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 9002947946860493013028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 9076843027138708570180) (lf 13221601413)) (node (lf 15772000427) (lf 109963242962996) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1080987063388209230) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368015970476) (lf 828740400520232974) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789794827) (lf 14362001443) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 774702704026288152) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 1130504671606538262) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389566517) (lf 6789140491931134230550) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 900814494413422636) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 819741998834958366) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 1130533261996294212) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 1044942872669356064) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516225560) (lf 1135039058432458864) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 516151) (lf 8855337969871575646252) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719)) (node (lf 3326257) (lf 9076626837863919976486) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 9076870055333542608976) (lf 10134560903)) (node (lf 103915460010125) (lf 112163071557696) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1130538755527983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 675621310113693716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 783709901133471768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 810731501045317656) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154513055892) (lf 138004547862560) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896951) (lf 1153022669743390742) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759301653) (lf 900827139535339566) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 900814494748966956) (lf 101716973658265) (lf 101716973658265)) (node (lf 843877) (lf 1130534364192292972) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 1108016358136594464) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 11275583518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568160) (lf 9298077843139431333934) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789404841) (lf 8707908112678497615880) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 1098979471933243440) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 140753461166128) (lf 1597573)) (node (lf 127005875314855) (lf 1376334) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459221259681832964) (lf 7379562420672666271798) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68727060930667) (lf 6051198666989325418510) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 16912449614) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465167) (lf 137998239137806) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510795824) (lf 1044916484390125588) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220755) (lf 918823944785068062) (lf 1220755) (lf 1220755)) (node (lf 65424633159703) (lf 8855355973274968883224) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 1130517866820010022) (lf 1646745) (lf 1646745)) (node (lf 1711436585663037532) (lf 90163174998048) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 963877534855512118) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 963880282695057480) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 675614713043927048) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 9076870042139403075640) (lf 1409392645)) (node (lf 128104447385737) (lf 98967723868206) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436416069) (lf 9298167919530025418806) (lf 5436416069) (lf 5436416069)) (node (lf 139104396091621) (lf 6789140487533087719438) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 13087653934) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667154988) (lf 8855148807692109463576) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396644407632502292552) (lf 1130511268542185492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 1153049057888632852) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371475) (lf 112163273637964) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 774706002561171486) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453853360330) (lf 17181925424) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304224686273) (lf 101158828245024) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 122606218043535) (lf 1135017070347386952) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548469) (lf 783720898397323308) (lf 1548469) (lf 1548469)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 8781695104366632828964) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3309929) (lf 9003083072441500418116) (lf 1105927)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1130485978969063432) (lf 15638077641) (lf 15638077641)) (node (lf 7584211051) (lf 140747018207246) (lf 7584211051) (lf 7584211051))) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 7084333434206809341976) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 1130533258909286422) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 8781388851895389683734) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532423) (lf 107213927071788) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 900806792127774750) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 1044949469739221024) (lf 3416479) (lf 3416479))) (node (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 1153022668803866632) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 8781532975879558823974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 1062944631225090188) (lf 131954281152576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796782) (lf 1153003977911222292) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 7379517368183718068248) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672278) (lf 138005219033120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805928259766) (lf 1153029266813255702) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 1080959579020197934) (lf 18143619751945) (lf 18143619751945)) (node (lf 864792845495894168) (lf 819750800967778350) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 13060808272824844976162) (lf 140754334613612) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293453) (lf 140753998102560) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 1135002771931119662) (lf 141300197744825) (lf 141300197744825)) (node (lf 132506789159081) (lf 9076861008551869251592) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 1044942872669356080) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 8560172056890246201400) (lf 1597575)) (node (lf 8486322024707362447522) (lf 16912810108) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758931077) (lf 9298023804341949300790) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930637) (lf 8781325797102559870990) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 131956428636256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1130531059349127182) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 7231952420594004721684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253525) (lf 1008895937332641822) (lf 1253525) (lf 1253525)) (node (lf 93696104703966975552176150) (lf 8855401009271242670104) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 1130537658029604902) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 1044925280483049504) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684796045) (lf 1135014320695902262) (lf 12684796045) (lf 12684796045)) (node (lf 1126004373065187498) (lf 112161460961356) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258149) (lf 8781325793804024987656) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1153056756886061112) (lf 4630683653)) (node (lf 1044928033423917192) (lf 112161863598126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416009) (lf 1080969471202017344) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091565) (lf 8707601871202370748430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 7717953587) (lf 819747501359153176) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078755400) (lf 1130534358286712852) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662515) (lf 738672804677025814) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 131954482937968) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130533261190987832) (lf 1826911) (lf 1826911)) (node (lf 141304157569216) (lf 134148203610144) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 122058542669966) (lf 1135019267223158860) (lf 122058542669966) (lf 122058542669966)) (node (lf 2072765) (lf 7527082324569524437036) (lf 2072765) (lf 2072765)) (node (lf 15369543845) (lf 1153012773199069192) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 9076861023945032040484) (lf 3359023) (lf 3359023)))) (node (node (node (lf 73735) (lf 3309933) (lf 8707908152260916215888) (lf 73735)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249731208) (lf 137997836484616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856700463) (lf 8781587005880947834894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873598982) (lf 16107724912) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 7895990173451506008088) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728709) (lf 140754333909014) (lf 1728709) (lf 1728709)) (node (lf 2023543) (lf 9076545764274534137878) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1135001675037114412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710617616408) (lf 963857187447881758) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12986944728738600452128) (lf 1130537660848177232) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 140751447654432) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (node (lf 3227961) (lf 1153035864956862502) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1188989884648439812) (lf 3506553) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1062930883167911956) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 1135014318682636312) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 9297978751853001097240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 1130504672546062372) (lf 14967038103) (lf 14967038103)) (node (lf 1112522164304265398) (lf 9076734915458884042774) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345598996) (lf 864790095440904244) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499755) (lf 819754099502661684) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 140754334629998) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 7674593222366639472676) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 10603839518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 1153055654153191432) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 1071971067906097200) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 1071984262045827120) (lf 155653)) (node (lf 10847144907794593103878) (lf 11544100908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 9298059832039456702516) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1062926485121400844) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370119) (lf 3391869) (lf 9076897093423981297774) (lf 110511187370119)) (node (lf 61026049777679) (lf 117661435084876) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 7231862348601457147924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243022086067363858) (lf 878297595452440606) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 31339772698647) (lf 9298023787849274884120) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761481) (lf 1130534359360454692) (lf 1761481) (lf 1761481)) (node (lf 206716105818168) (lf 9076861016248450646038) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094462601) (lf 98966985883700) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 100066833055798) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 9076437670186895654920) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 1044925280483147812) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3277139) (lf 8781587028970692018232) (lf 1597587)) (node (lf 92919941079177) (lf 109962706092076) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839118343) (lf 918834384776822838) (lf 5839118343) (lf 5839118343)) (node (lf 110016824881924623630630988) (lf 78068547059726) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 6420178589958019465240) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 1130485979774369812) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 8707745989688981749780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1482901) (lf 95668787241006) (lf 1482901) (lf 1482901)) (node (lf 105015777091751) (lf 900812295054622750) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 138002668585008) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1139548161054703804) (lf 140748494503968) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12617678988) (lf 1135012670153392192) (lf 12617678988) (lf 12617678988)) (node (lf 8389107765) (lf 117659019165774) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 1044909887320227848) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8560226089090658467876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 9076734940747651481668) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 138550143057966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 9298167929425630068808) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167116) (lf 7674593210272011567118) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 6420241640352802766872) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 1130493676490096662) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 140747554947094) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 819749701120606252) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 7527082316872943042590) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 140754334187576) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 1107986671322202144) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 138551552344142) (lf 53330676293657) (lf 53330676293657)) (node (lf 532543) (lf 7896026213243641315372) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 140746615554056) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 936839987327270950) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3309935) (lf 9003074071839315427408) (lf 188423)) (node (lf 90673421238059478307651596) (lf 131953610063926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 1130533257969762312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61029808201775) (lf 9076861011850404134926) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 95667109314694) (lf 92369916723224) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 1613973) (lf 138001863180320) (lf 1613973) (lf 1613973)) (node (lf 974903) (lf 140747555078166) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 864786790262095907) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 783720904437121068) (lf 101717107875993) (lf 101717107875993)) (node (lf 141302345490641) (lf 1130537662458789992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 1099008059235991584) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 123155503644696) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35737953509409) (lf 900815588220796974) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584161865) (lf 9002947931467330224136) (lf 7584161865) (lf 7584161865)) (node (lf 3473723) (lf 1153052357631524902) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1108015258624950320) (lf 1138821)) (node (lf 96218610196615) (lf 12886278208) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459221259950293061) (lf 1135006070466002996) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15772246187) (lf 1098955282677366796) (lf 15772246187) (lf 15772246187))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384971431) (lf 14362001486) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 137998239006734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722499121) (lf 828743699055116308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 918817892102406168) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430052505) (lf 137999849750566) (lf 14430052505) (lf 14430052505)) (node (lf 2056435) (lf 1153055655092715542) (lf 2056435) (lf 2056435))) (node (node (lf 10268876937) (lf 1080962877555081268) (lf 10268876937) (lf 10268876937)) (node (lf 2056381) (lf 1135012670488936512) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 140748494602276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1153049060304551992) (lf 1409359877)) (node (lf 128104447402121) (lf 123156845821996) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468229559387750406) (lf 1135007169977630774) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 132507057873069) (lf 140747018076174) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 7379409281792660979736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 81367081902100) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 1153035863748902932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650343447) (lf 109962438402120) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 6715389548831227346974) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 138005084799024) (lf 1728715) (lf 1728715)) (node (lf 210014103650366) (lf 1071947978161569824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572614550798350) (lf 963880284506996808) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1581245) (lf 6641611587432091074604) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 140746615422984) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 9076734923155465437220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 1153049061109858372) (lf 11074183301)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1130480481410842632) (lf 15638012101) (lf 15638012101)) (node (lf 9298226494919463764140) (lf 936826793187737614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863536651) (lf 14362632278) (lf 43433863536651) (lf 43433863536651)) (node (lf 64324987412517) (lf 8855211858086892765208) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522279351986053138) (lf 1130511268676403222) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7852564533) (lf 7231862349700968775702) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 900827139401121836) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 9297978755151535980574) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 1130534361507938372) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 1071964470836232224) (lf 3293443) (lf 3293443))) (node (node (lf 1297089473536073752) (lf 1135039060579942512) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4228243487) (lf 9298059827641410191404) (lf 4228243487) (lf 4228243487)) (node (lf 974951) (lf 8707691939896383438856) (lf 974951) (lf 974951)) (node (lf 3375413) (lf 1153022670817132582) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 1153052360450097232) (lf 11208302727)) (node (lf 130303739076749) (lf 12885540928) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 140754333794312) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 6051207677487115059220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 783715955561054232) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 8264952076524132401176) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 138004682096672) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 7674728322658879438870) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 18143619768329) (lf 918829992434565166) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288604825) (lf 918828893258481708) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 1130537662727225452) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 140753461166112) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 94568603549726) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779502624) (lf 963865983540903982) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 128108608430249) (lf 9076842994153359736840) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408193) (lf 1107986671322202160) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1108019656671526960) (lf 1138823)) (node (lf 100617059360903) (lf 14362673238) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459221259950268420) (lf 7527136373262611120182) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 62129722712109) (lf 666610813397794830) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 1130504671069667342) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 1098959680723877908) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 918841536971112478) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 963853888912998424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101141145) (lf 1130531060959739942) (lf 15101141145) (lf 15101141145)) (node (lf 1711436585663037500) (lf 828752495148040224) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 253979) (lf 1008906383028650038) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 1008916278968844360) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 6124994647185017716744) (lf 7315726437) (lf 7315726437)) (node (lf 3178785) (lf 9076626836764408348708) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 1153052358839484472) (lf 2483134469)) (node (lf 128105521160329) (lf 100067235512366) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028805) (lf 9298059838636526469184) (lf 7047028805) (lf 7047028805)) (node (lf 132507057823949) (lf 7231862345302922264590) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1207006484530044932) (lf 12080930868) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1466419) (lf 9297870665461944008728) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 1130517865612050452) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986913395) (lf 9076861015148939018260) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832446984211) (lf 11275624526) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 8855211861385427648542) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 114354578391072) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 104464276177038) (lf 112163272900684) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 9003056033251550101540) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1153052359644790852) (lf 1006706695)) (node (lf 26941055131685) (lf 131953475846196) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 137997836353544) (lf 14027399305) (lf 14027399305)) (node (lf 62129856897071) (lf 8781478919489890746382) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961448981879698046982) (lf 15033983072) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130534358420930582) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9002749780780306956310) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 1008900885470511148) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 7896125284738862252062) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1062963868517138464) (lf 3449251) (lf 3449251))) (node (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 8560226090190170095654) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3408249) (lf 9076861061328427384936) (lf 1122313)) (node (lf 1062952877763674252) (lf 138551351017536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 1130494775330652172) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436268718) (lf 738671705165398036) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7527091320773662916632) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650899) (lf 17181925408) (lf 16577650899) (lf 16577650899)) (node (lf 135805928128694) (lf 8560226081394077073430) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338296188949) (lf 1080971124630487086) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845361676440) (lf 864786797241565230) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 747687701318516772) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 8855446057362144362542) (lf 141300197728441) (lf 141300197728441)) (node (lf 1080992019110461640) (lf 1153051256106614792) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 140750642249776) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 9076680890955053170744) (lf 1204363)) (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 900819986267308086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 9076473702282449567758) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 138553498501216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1130533258372415502) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419363561) (lf 8707691946493453205524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 1134996726899245086) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 8855446045267516456984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130538757541249062) (lf 761931) (lf 761931)) (node (lf 141304224653501) (lf 1062939679260966944) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12617678988) (lf 918841539252813888) (lf 12617678988) (lf 12617678988)) (node (lf 4362575925) (lf 963882481718313036) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 1153003977105915912) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 8781532974780047196196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 1044936279962468488) (lf 11677581358) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047028745) (lf 918844280381472840) (lf 7047028745) (lf 7047028745)) (node (lf 132507057627309) (lf 8781388847497343172622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 12282405043) (lf 864783497632940056) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1130537656821645332) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 828744798566613014) (lf 16577880275) (lf 16577880275))) (node (node (lf 84022336846697872777953286) (lf 138549740724348) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 7527055295275178770462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 141304157438144) (lf 135247849455648) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552427150) (lf 1135019269370642508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 810742496161595436) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 828737101985349640) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 1153051257985663012) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 8781695128555888640080) (lf 1543626759)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1130504670667014152) (lf 5302231115) (lf 5302231115)) (node (lf 7449960527) (lf 9076734911060837531662) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911371) (lf 16912769148) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 8264925054926368129048) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007251) (lf 137999715434528) (lf 2007251) (lf 2007251)) (node (lf 974963) (lf 1153012774138593302) (lf 974963) (lf 974963))) (node (node (lf 7896026205551489900690) (lf 1135014320024813612) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 1080950779504345118) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457250336) (lf 1130538760359821392) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211529) (lf 1062977062656868384) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 1153029265873731592) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 1153049059096592422) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 1153052362329145452) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 123158724870216) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 1130517865075179532) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1107966880112705556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 92369916772382) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 7379562404179991855128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 1130511269615927332) (lf 16577650839) (lf 16577650839)) (node (lf 7986913385) (lf 1153035863883120662) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330428900450345582600) (lf 878307492533633076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516147) (lf 864790095776448564) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 1130538762775740532) (lf 1876131) (lf 1876131)) (node (lf 3326223) (lf 8560036937906308562980) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922748) (lf 7379562419573154644020) (lf 140750441922748) (lf 140750441922748)) (node (lf 1080992019110232232) (lf 1153056753664835592) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227973) (lf 1098992666072973360) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 140753058463792) (lf 90119)) (node (lf 10847144912192639614982) (lf 11678318638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1107962482066194444) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111943) (lf 3416479) (lf 1153056760509939822) (lf 110512261111943)) (node (lf 91277957943850287122169894) (lf 123158993305676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697860) (lf 1130538755796418572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856716849) (lf 7674584206371291693076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836929063844724740) (lf 810737553727979550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 900803493592891416) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761433) (lf 1130537657895387172) (lf 1761433) (lf 1761433)) (node (lf 206716105719864) (lf 1153051257046138902) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10268893321) (lf 963869287243235380) (lf 10268893321) (lf 10268893321)) (node (lf 1564861) (lf 963870387090407478) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1071946878650023972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 9076734934150581715000) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 112161729380396) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468229559387799624) (lf 7896125297933001785398) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 110016382146554406048989228) (lf 936826793187606542) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 6641539518842936737816) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 137998641659924) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 8560226080294565445652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 98967322124340) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 92369580572702) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 138004279394352) (lf 1827027) (lf 1827027)) (node (lf 210014640652382) (lf 91262686642208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 131952670539854) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 1062924286098145288) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8707800041680603316260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 1153035866970128452) (lf 10000375941)) (node (lf 11745468587) (lf 100067638165556) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 9298122895628379537484) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167084) (lf 9076545759876487626766) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 639011) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7084324427007554584600) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 1130494776001740822) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852679221) (lf 6125057705276382412822) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985504407) (lf 878301994438541356) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 7379517371482252951582) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 140749836845088) (lf 3195139) (lf 3195139))) (node (node (lf 1297071879269629976) (lf 1135024764781297750) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 7231952413996934955016) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 1107976775717486630) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3342703) (lf 9076861048134287851600) (lf 319495)) (node (lf 95119232770189) (lf 138550679928886) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 9076870019049658892302) (lf 7449731119) (lf 7449731119))) (node (node (lf 95668115988618) (lf 107213659242520) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447573) (lf 7379508360984463310872) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007189) (lf 138002668584992) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 8781478923887937257494) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 864786796906020910) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 17248821457) (lf 1130538761970434152) (lf 17248821457) (lf 17248821457)) (node (lf 3391755) (lf 1108015258624950304) (lf 3391755) (lf 3391755))) (node (node (lf 10773348923200854310916) (lf 131951596797976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 96716463925156082222497824) (lf 8855337970971087274030) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282160193960349040712) (lf 9076734907762302648328) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522875) (lf 9076897053841562697766) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 140753326932016) (lf 1204357)) (node (lf 127005338443943) (lf 13423149128) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459208065542299652) (lf 8265105214304626065460) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9224444023324234301610) (lf 8560226075896518934540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 15033172046) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062963875027648652) (lf 1130493675953225742) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454063665) (lf 882786895388868628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 878307491057238046) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258007) (lf 7896125281440327368728) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843401) (lf 1130504672680280102) (lf 1843401) (lf 1843401)) (node (lf 2056427) (lf 1153056754604359702) (lf 2056427) (lf 2056427))) (node (node (lf 12416393365) (lf 1135006073083625524) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 918844286421270600) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 7231952429390097743908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 9076861034940148318264) (lf 2483101701)) (node (lf 101716168319113) (lf 131952938975276) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387799558) (lf 8265105215404137693238) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 139104127639757) (lf 6125057700878335901710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217674757) (lf 11677319203) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369155862660497452) (lf 7526983234382605828120) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192777) (lf 137998641790996) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731804368) (lf 8707908119275567382548) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 47830836387863) (lf 109964250382408) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 7379472335485979164702) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 135247849455643) (lf 2056403) (lf 2056403)) (node (lf 1720439936224313406) (lf 1107976775717404704) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 86441664369572064459407374) (lf 1080973872671359048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 7084333445201925619756) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 738665108900970504) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 1153035864822644772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 9076861041537218084932) (lf 13221666949)) (node (lf 15772016811) (lf 12080234548) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 1130481580922486792) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007367613317292) (lf 1071934784022118414) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 25840603750407) (lf 14362894422) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 1130517865746268182) (lf 1761491) (lf 1761491)) (node (lf 16980549875) (lf 7674584207470803320854) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 7527136360068471586846) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 1107993268392067104) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 516143) (lf 7896125292435443646508) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 8781478916191355863048) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 7674728331454972461094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 1153055658985029712) (lf 10134610055)) (node (lf 846771849111306380) (lf 117660629778496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1130484879725854732) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 6789077440436839301140) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1543675923) (lf 810737553325326360) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 8855247886883911794712) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667603) (lf 138005084799008) (lf 7986667603) (lf 7986667603)) (node (lf 7986667575) (lf 8560172038198548529174) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188951) (lf 107214061289518) (lf 31338296188951) (lf 31338296188951)) (node (lf 864792845495992472) (lf 94569274916908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 827427) (lf 1108015258624950299) (lf 827427) (lf 827427)) (node (lf 3244301) (lf 1108019656671526944) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238511067168) (lf 1008901980485697582) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132506789388457) (lf 1153049057083326472) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 140749836845104) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 140753863868464) (lf 1204359)) (node (lf 127005875364007) (lf 15033761888) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 7896071254737473241142) (lf 13758963909) (lf 13758963909)) (node (lf 68726792478797) (lf 1153002877996924942) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780147877691534) (lf 131955757547606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449731087) (lf 1130511268139532302) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107241) (lf 1107966880112836628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876933) (lf 89620801503262) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 1080947480969461784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159665246360) (lf 1130533259983028262) (lf 123159665246360) (lf 123159665246360)) (node (lf 1711436585662906428) (lf 882795691481792544) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 221203) (lf 1080963977066709046) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 1080973873006903368) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 6789077433839769534472) (lf 7852597349) (lf 7852597349)) (node (lf 3244321) (lf 1153022670682914852) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 9076897063737167347768) (lf 4630618117)) (node (lf 828755251310133384) (lf 105564793733166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 918839882334961728) (lf 4899512329) (lf 4899512329)) (node (lf 132507057823917) (lf 7674584203072756809742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 13087703092) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 783718704340123672) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771788) (lf 1130531059751780372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577896691) (lf 1153051256911921172) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 13087604814) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 9297933719155262193694) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1130517868027969592) (lf 8389402717) (lf 8389402717)) (node (lf 141303419248833) (lf 129749620228128) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 122056462221454) (lf 1080976071694614604) (lf 122056462221454) (lf 122056462221454)) (node (lf 1548461) (lf 9297942734051098345516) (lf 1548461) (lf 1548461)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9076843009546522525732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1153055658179723332) (lf 1543577607)) (node (lf 33538393350181) (lf 138550545711156) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 1130493675550572552) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211023) (lf 1153022669206519822) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593097067773902854) (lf 16107044899) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93091568025198314593337380) (lf 7527055291976643887128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130537656955863062) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 9076536757075279380502) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 8855355976573503766558) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457348688) (lf 1130533262801600592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 1071971067906097184) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 8707800042780114944038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496369373188) (lf 3424633) (lf 1153055660595642472) (lf 1188963496369373188)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 137998104920076) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436235950) (lf 828743699054985236) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 819738700300075032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 1130494776941264932) (lf 14430134423) (lf 14430134423)) (node (lf 1112522164304265398) (lf 8707800033984021921814) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 1135002774548742190) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 900815594260594734) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 1108016358136594459) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 6789149506826970382372) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 109961766567966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 7084369478396991160372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1080992019110461608) (lf 9076870015751124008968) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 1044949469739221040) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1153029269094957112) (lf 1335435)) (node (lf 8486322021408760414342) (lf 98967589650476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839118409) (lf 7896107283534492270646) (lf 5839118409) (lf 5839118409)) (node (lf 62129722466349) (lf 1153003977508569102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 80396297311661228071944203) (lf 10939990040) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 138554572243056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1130534357884059662) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 1153022669609173012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147957909) (lf 1135014319085289502) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 9298167903037351002136) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 140754334040102) (lf 761883) (lf 761883)) (node (lf 1153060609606975724) (lf 1071946878649925664) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1212556) (lf 105564055650368) (lf 1212556) (lf 1212556)) (node (lf 4362575917) (lf 1008918477992099916) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 828737101985218568) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 9002893903664964468772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 8707800059272789360708) (lf 9463472261)) (node (lf 1044936279962452104) (lf 117659421818926) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 963880277192065096) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590605) (lf 9002749776382260445198) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472325) (lf 13087801408) (lf 13758472325) (lf 13758472325)) (node (lf 12148170899) (lf 900812294651969560) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1130538756333289492) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880243) (lf 936831191234117654) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517438318590189256710) (lf 138551552704636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 783713201815928862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 141303352131776) (lf 17180262432) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 35736342749209) (lf 117660831105102) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 882780298319101960) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 9076870031144286797860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 9076843033735778336848) (lf 2617368583)) (node (lf 59926403915789) (lf 12214452278) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 1130511267736879112) (lf 5302214667) (lf 5302214667)) (node (lf 7449960495) (lf 1153035863346249742) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 8855220865286147522584) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728661) (lf 137999849668640) (lf 1728661) (lf 1728661)) (node (lf 7986896951) (lf 828744798566744086) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026202252887867526) (lf 810743601377476654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 1134993975838097438) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401323032608) (lf 140754334384208) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227913) (lf 1108013059601661984) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338053) (lf 112160387203096) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 864786791201767470) (lf 1581121) (lf 1581121)) (node (lf 1108016365787996326) (lf 8560226073697495678984) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309881) (lf 9076861025044543668262) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188989885655097350) (lf 3187075) (lf 9076897092324469669996) (lf 1188989885655097350)) (node (lf 61026184060967) (lf 131954818023496) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1130531059214909452) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 140747420729364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29138736029701) (lf 774708756708950046) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857884217955877012) (lf 7527136356769936703512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130517866685792292) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913337) (lf 8707908120375079010326) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 900818892459933748) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 900818892795478068) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 140754334679156) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 828752495148138532) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 864790089736650804) (lf 140750441922744) (lf 140750441922744)) (node (lf 1080992018976014504) (lf 1153003977374351372) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293509) (lf 1107999865461932080) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p40666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2417e4161889216b42fa415d82c2005c0ae464f83aa01240fb464b8c9e15dc32547b790de1eda90cc2430511485e2dd81fea42b0cdc1968238a42703ec013521189c214ca907c6050ce148362db86d8a4170e1c904c5510375481e1ed83dd044148161ec8338a40703c40ad52018aea15dc33851f58fd221523dad1f50f69079e0e7803504be079a8ffc12505f547f605080e4a3f7028407051f9814203128fbc0f10142009a37cc70b0e791bd637a85810df13fe67fc8ffb0cfa3fda8fac8871129438687085328227044c0d051f383ae47c62ee8220a2770f5489d47f7872209c23f3c89d070a1fdc3f351ef8632225c3ebc8790fad47b627481a0a3d715d433851e987aa19c28f3c0a101c509260ec8249004d46f602d91bca3cb174c33751e3860e081a8f0c3d507ed477e13d8672a3bb00642c851db8ba210aa8ecc0670859475e15e839aa3ab075c2ed8590a3a7081c8e8d0c30eb5473e21d91b6a39b08a42ed806d043946a62ed91a8a39709ec07451c980f61e763ce91c791021d723e3c8710f8d47162f382052387430c42551c190fe1f0a8dbd18d236e01ea8dfd19d103946f621591bb80f646e640191b790fe1d6a8dac6fd19dd46ce00b801d01c546c66ad86fd1ab946be1238296a35b124c53c51ab9a7e0b3c65e51a98d3219ba8c6c1d10f4e200c10386e9085913762d886990e36191426e8485231a191a8d3c44d0be946962e985f6a3470d441ac8c12a343143c3a0488587820fa23a9c8850ea620d42ac487791121c143aac75510ed467e3cd919d90fe200a8cdc1cf03cd39be0b9816d02f239ba8cac1a913d5464e4f189d90276273a35cc5d30be9137634c85b10e36191c322871b0d321ce42b1873b075616c426e84890a6203a488690b321fe091c8c944dd875616c423e82690d721b6426e853307260fdc16f909f21f60bbc1cd850f012a17f48cd9195233a351c6308443141d46768cb8d23087e283a8cdcce719c23394674868f233310fc53f51978d1e28628cacd5518c6352465b8173088227728c9c6d905be0e6a8c8c599087e10428c7c76f0f3d463639d83ab01d2443485990ff048e1b64176826ea3171e9c43f87d8a3131b5c390447188ba14d423850c987b643228bcd1790ab1461e20b8488a30b06541e4812d0355460e0ca83cd01a606b28c0c6d30d9e16428bfc6e30e4d45f61d386230e3145ee2ad917987da100641d883d0fe50ffe0ea80430b720bb411781fc812f10041c383fe812b025c00580948e9300243a48746a2ef182c2325175814a11dc06244ff89fe14ca8b9c55b22e31cb48b7d0a510651e1e43c8786a2db16bc11385f8a2d7075c194822b043d45a62cd81e6a2cf0cdc8a75165858a0e6a8b1c2bd067545863fd8412a2bf03c40af47dd90c61f728aec40303aa0144013515b899e14ca179c2e105e60e6a8acc24704dd455e440877e90bb21fc42e51558b76014420e515390621ffa8a8c8810f39453e35b86f6a29b0d1c55c47a581e60e6a3a8c7510f494506299838d03491e2e8a0878aa17f194414e47918eae1e4240bd0bf102d452e302866ea293177410f514783ae08828a2c0f102b1450e1db83f0a283224c419513f8246044c013411d821e0474013513d8b0e1b6289dc247053944e6896855aa26f0eb41fe476f90e21dba89ac3af07f9205644988148f03218c3c0485990e22162391c70b0e4544ce44087faa263216443887fc9053224c41447578eae205a897c8870f6944b68578834905b20f4416482b8eaa20aa895c3ad034544a63ff88310f45449e1d590f0a24b091c87351238ff622044265121854e28e288fc3bb0345447636583a50e2d446e1d485fea2330eb41fb51178c0a191a88ac8910d251ae638686b90a65444e1238298a22317542fa510f8aea1bca2ffc125034117f62fe85750bfd44362c085870cdd442e2ba85770cdd44262a490b4a20f176437951058d2a2246448889310d121b63ab886ca207429444151018a92195c39350ff87560fda87ec36d07ed43ee1b4909ca1f30d0c87bc395054143d605f81a2a1e707640ed839aa1df43bc1f550f1848e09d2877d0950e59426632b9098a1af435c53f50ed88c614ca875c70b0772190c39250cb877e432a874d0d307d1439e0f683b104dd43961d0839f1799438e06f81baa1c303e40dc47cf910e1f3a86fc405080e14ca86ec34b056e0b6286dc2bd21b3091c1d8839aa1af0aa451250d586aa1b2c1f4871521a742bc3f650d186b20d5457350cf876604640d050cd94f2034c4fb50cb856e0c62864c1470371431e2d585f4a18b1e6c861c87f0f4d19de3958675a12a0fba074c6750afe19da073c0e7002a03a23fac89d07d21d663ac87f48f831d643e050c18cb21b9439448418cae152437287268e8b1d144208572a17f21bc44c50bd8e5a42ee14488990f7f21bc3df50b98cb242de2a6872ca16b195c39650b387aa1cea3ddc8930f7542c60788026a15f221c44250ad8fd642ae449878aa153152c0ca865707a21cb40d690a791361e4e41e8792a14b224c44850a387ee0e2419d50a18a3a126284fc367213b0ea41fb509b876209c284cc3c50a921cb484bc3ed212b224444987eaa127030c848c3b70345423e253853f0ab542361dd83f1823606821f7c3f106ee0fba2afc461090d15762af85190ab9422e1a683bf07dd) (ReplayFast.packedGroup 6 0x3a1c0b38f1884433e941108db12582116497452ef8aa64bb61eb81baa5d71bd47d652e9846a024496ec041007e067a081c8810efe040a960d2c108b23e440b2808f06a20d641ab804125ba296a973c3db24114b9621592e381b248ac40352e18dfe3eaa96fca69075a067296eca4b14d20af41d482f6a5b73c647c88f8307ca2e0c9618b88a5b348141ec8395052d4b5e8ce842ca5ab10b4969d16110094b3601f8090a58f1bfc7d652c1a5824b1c9668ecea5a3081415891c1a3821e9a966c45925994b3e8838fa8a59b061c4ee52cb87160a5a964c5fb0af21bc2963cf1908b23dec7c88305024e3e0c962c3e514d2296c961c3d306720e241fb52c1845a116450752bf8bae08b4959c45125654af643f8782a5770c14103524d8806012c92652a9892e19a28b5c4e509ce45ac7cc529da53a48fa173c2e705ba0e6a8f1c1d123c54a7e3018626a53b069c8f3528986420e6a942c27b01c9497e189923b24de493e92f880aa49b121420e46ed88f614ca110cfa504421bb28dbd29f1f4d45ae2d18faa8fbf46e403f456f8d760e6a198c331066a0e6a110c56b00b646dc942805b257649f403d82211ef615bc7c14221a576164c95e8f831f5a016c93e807b0eca1fa4406923b1d9e45ac7c881d70ec620c43e4875d11021fec95d85a31f561f7c110827b253e4a1c92791a1a2963ea23efcfad00b649f403d87650fd2203491d8ecf0ec620c43ef875d11021fec95d929f22d63e4493e85930bea49e418185a31f56164c7d7871b2342161c9268644a3431c6c36c91a105960f7c1ad456f8ade15ac3b188310f5e081413d827f1f52483e34b920ea50b016c95d85930ade15ac93e91bd00f61d743b287630eb622043f4883110fe1d1c40687af0f0610b427692851ef6081493686b71f56168c7cc929d234d4a160eb92a90b264a2493e8593250a3eac2d192bd9f324a7c8d352858ade1adc37b830304160cdc7678171250a03bc2738e86a36f175c2ea8f7b1f5a49f48db52bb9f4e167c7cc859d2573138c7d552b79102210c2b951a18e36468295ac1d7043d4ace2d685faa2c322048b052b1901619a44188864a55f3a1c956c1731e314aae0e8805923c7173c8f140818c0a192203fc07f00020202954cf9104564a9e195821ea53b1a5c94e52a58302457a951c6970ba619ca935c69722951bb67d2926b0dd94a863d3887f0eb649f403d5289a53e17da935c05b24fa01ec3ae87650ec61d6c44087e9106221fc421880d0f5e4a247bd81d10ba2476c9378205231a0c0c7d685d524da1acc2b986611f521a5c935528980b649f403d875d11021fec2eb927d0b524a7c8d39288a53f1a8c7d7529d9f5209fc7c1529b8062104a94cc24f0735471e8e387faa51b00c4925528383a2173c18982068ddb3e9c7d2805b24fa01ec3b287630fd220c440687af0dda0c0c9378f7b25063e4419583291f5a48ec76752839f4a016c93e807b0ec620c43d786ed060649bc7bd85d7250617247d48faf0d3a03a4105910b0bed4a0e02d8fa524fa01ec3b287e9101a4a0c767923b02e21d8c41887af0dda0c0c9378f7b0fbe1d7444087fb085a13b4946529787ca0d6a946cfad1f4a175c1818f83251a4a567d592938d6e1bc2946d28d251f4a1c1ad528d85a64a2c743528380b649f403d876310621ebc376830324de3dec3b287e9101a4a047d685cd0dc610b2937c1d10ba2081a376c05b24fa01ec3b287e9101a1bb4767923b1f5a49bc7bd85d125051bb63b188310f921d7444087fb0eb621fc9468f9103124a3c3768f7b2523175c8b5528f8ec620c43d7928109fa3dec0af81d10ba200741028f8304f609f40728e368ecf1d9c04f528da4fe3eb42e6918d0dfe3dec7d585ab1f064a1c2eb81d71f06088413d82b1055619ec30f85f5089a10447cc528b89ca4a262098f98a50f0f9478c5285827a00240d38099019603ac71b526f8bae3ebc93792830b923ea434e910ca507498c2165281866e49fe27e86f4a4fb00c4016927c8ddb3eb42e881d10eba1d943b188810fd220c4421880d0f5e10b410382050dda09ec2b986010c063ea42e98678a4fb3a1c93dc4e51f31474e0e88171060a474c03f527982f23c6293bc8310f5e081413f92759f5249ce34e8faea4e309f4102526f8dee441c2768fa90b9210b2936c1d10ba2081c216830309da1bda935c5d103a2441c37a858709da19c4216827b24d3202c92f8204a4cf064404a522383a23b3c3d388032446490c216830324cb3eb4931c4ed0de949868998804a43b07440b78305027a4874103525f90621eba92ec529090d496e0e88207248608141818fad04f649662ec91070b0e19c292bc5d90df649562c3867889f713ec27b8532a4a74674425525184fe0812927c2b105561a041298fa71f5e1c6c325924d88ce103a925c5a3082549261698106a47b019421a84f1247648f40a0524782de3c62922c16d1e31490e189922ea48300bc0158e08a47f10b409f923da436202291dc5cd09e210b291cc85300fa48de41887628683061c0358092867f0cfc1c78340a46b00fc8fc523380ba06a409f52318b5617ea917c1d1244548b63d5922b90e21dda914c00f00160562913c00b02b548960e8820523a201f2911c5c500c6081a910c1d101de05ac1828207243f050490ec7ad2437218c3c24301846a116404a42fd8602)) (q (ReplayFast.packedGroup 6 0x1a7435192da884319ec2c88601255249d206ac1cb00a602147d284371f3249f42728e8701aa16f42eb85d31ef63ea40e892871f05035604284371f32072c7d285ad08621394743927d00a617ec06a822b1f063dec2e884211f5a2ef4767806f1c6e4a0493844218396014c04284371f323e9421885ad0bf617d406a8f8304563dec2e8801b0016136c20e84e31f563ebc0e8867b08ce33fc34e86a31f523e9c13f86030b3a08143d4888110ae210c313857304ba1acc70486f108f613e429940d58396014c210807301aa3b3a16ec209249e10ba0e5c2dd03951dd643f877495d321c443042dd810a10c47d28f8315d208d40c885fd155a024c33d8e87008a00fc7cc8e0905ba16f42eb85d30baa3dec7d48fad03a209fc03386e504121ea44408857236e1ffe12e859f08de4a7a16ec08508623e942fe867b0bf6164c2d48fa704ba11bc16e87ff1062216c313860324e92ba67c180851f4a36c402d843724fa3e642728e8715d216f42eb85d31ef63ea40e8928784fe0814940c7a710fe1d6c78c817300ed2ef602d816901de2ef2574cf831b623e940428431086e3e642d685fb04563dec2e881d10bea1394743927d00b63c640b98ae8a4ef4704157524984f60aba90fc01d01d52ef618984f1243e49ba574c07724ee1d8a56ac1d125a12ab60c687958082024a3bfc6690f621fa44334777a2163ea216ec5ad1f32164c110c03b0829072e11084211b62021421892f51f4a0b742d58fab0b5a15d42bc877f044210846d88f7b1f223e0c0428431258e3a1c0c3806709fa145c37b8555060613ac93784d30f4e056c43f81a70f2a3c641f2817503950b7611084211b621dfc0c38f7b1f223e0c2e8806703a202142188fa5155a38dc13e82050f621e9c3d587e910fe21c440687c30eee0b742fa85d30baa3ea424b842f01b613b40d3815d02b603dc19d8f1907a60f641f28ad3240605d47434aad844210846d8808508624bd411084211b621dfc0c38f7b1f223e0c033808508623e9474387d9155a3eb48f187a710fe1e54047800d01c6069c78c83e502ea071a556c5d509fa1bc435b86bd09d51f66022808e8eff08847bd80671f223b3c2108db10ba20214218877f1f5a13c491092f51d0d0b7633d82dc8eff021421882211ef6019c7c88f831d9e4bdc3d3887f0fb20c142108db125ea3a1c0b5877f1f32138c7d582d3251d1dfe11084211b62021421892f51f4a17541108f7b00ce3e4476792f70f5222043bf85d11d0e488401d84ed1d9e03bc7c8816b020e0b4c94a44219ef63e447c18067010a10c47d28075086e08dc7cc85fd0b5a19ec2fd85d30baa3ea47d6827f23c61e9c43f87c305bb4a1c15842219f2202142188fa503ae175c110805b00ca01842108db11d9e38dc11683410bf608749188041007e3e0c2d4828b1f563a1c17e8e091f4e09cc169825d177908867c88fa504423e942eb8f91010a10c416e8ecf1f4a175c7c88085086203546d8822d257e17ec9188f990b523eac7d38aad0126010401f8e8705fa3824169846f02d6123c5744aad8af2141c37840d59f2203540424221a5023eb411087e18b564b82110cfa50bae021421885fb045a36c421b82211f311e0e44987e1070908861108f9085bb3eb416e8db1045a48c497042dd810a10dc7cc822189c64b8209fc4d301f5035621b927d02e23e6403b875d11021dfc27284e31d0e3eac0779248810b08847d28085027e01b47bd806900d6014c7c18e371e323b3c0d4827d0ba206440e8823508b20b740b38e8701aa082418183131f5a17542fd85790de503563d487ab110221c43fd877701aa000c3c142dd955a4be456a413f9f4a08846d8813f1ef6174416e8f8300de38dc02992a124e14b6e7d486031f4d49c60e8927085bb36c4767924505b949b60d380e685bb49b416e89d0a4db36c493e805300fa1d943b187e9106220343d780531d9e48ec7d685d5027e3dec2e882dd03a208149368f8304f6161c13f8fa90ce617cc4ee42dd810a062409f8f7b1b620214029816524fa01f493e8ecf0ba21d743b2876311021fa441887fb101a1ebc91d842d1f5a13b42ea82dd24de0c0c8a786f71f5615e42fd844d24963e6216ececf0eca1fa4406923b1f5a174421684ed06ca1bd209fcdb1010a014c039807125b601cc7679245010a49f40388e3700e63b3c11585d700a6006467f80790eca1fa4406923b0e8e3eb47d4832b06e20dcc10d83a907aa0a341cd82dd05823a1c37b84ed027d4b6e71b8ecf25b636c297cc3dd036904fe01680ef027e01e296dc16524fa063c74380ef00f204fc27684f125b33eb4923c32b0de9021697c808500da01a40358ecf1f2211649238f7b1f223b3c1828e3715e63e0c13e92d915a90216036806b010a020c7bd8f911d9e0c1496d52f99b623e4402992f900e601bc7bd8e3724fa49e42e89300a5f349f47c880531d9e4be49818f7aa5f305c497c53039f223b3c0b8927d00a601c471b8f19035201e43af88710f2e071c1f28f82a51716a430286970c911e0e8b5928a8e8f172424b842a827f1d6c43f87830eca1fa4406875d11021d1c216813f085215c40658008a603489413e8f82a5ff0f5c0da52fd83524bee1f281c6a5f301f48e892f7860a49ba97ac18d25e7010404752f182fe024a974c1a91c6d2b9e7438f911f560bf41698ae6a583) (q (ReplayFast.packedGroup 6 0x38dc24b86e515ed0cd6081815f001e0232109c54122e5081e7c88083040e10d49118f98840f3e4474380830b86040c1098ecf030e0cd47cc85990ff63dec0e887011f5a47d4103830324fd47d601d9149a2c21ea2573c03b254d1fee08182131d9e020c0358f910ff6210c9104851801a0392421c1d7066e45223fdc0832442020c2f084fd242a17748fa43358206138c2278ae684273e4474381030ff63dec03682131d0e03bc7c8810301063e0c3fd8f7b03ae210c55f844f1f3221447d685dd043e0cd478c83e522322af2421ce871f221fec7bd8f910a0e210a109ce8701de049c7c880830b864a743fd8f7b1e32084c71b81a9247e13c47d685dd139e075c90381b48427040c7438f910ff63dec7c181d701de020c2e189dd089e084a95cd2530bcd1fee04192810e061ea47d5888109c61fec7cc92af8b3247c601d841284273e642cc803b042621447d691f1052a3ea434292ad8bce4a9e8b0884c90a30c2491e421381061664181821304162144431878524da04f2428c0830b8621448d0d1a10bcd4a760818f1901163a1c0778f910106170c2f08f8304720f9496f92ad254e13b494e52ad9e32049c71b81a914d24bfc4fb52a78206022c95386f51f5a4aa618484f1183d4a9e10591fca46748cc78c524183ae4902950c2cb020d4a562cc8412a51f07441428204a50f0744103528183a2171495d526983a21d1c1429268a4fb491c9175251866e47d2922c07303ae0cdc8f8410382063e0a8fac0830e061bdc35b8faaa36f07449284db19f5a139c37e8faa90bf171493847c9814a14ca3b1c5990b7e1a142f341039b62016c041843d0b86040c8fa87c91ef646dc7c8876309da10b4405880310be20c443f87af0eb649bc1818371248a3b3c27e8fad0dfa3eac1778e8724cb00b403d47638f923dec6d89265255e1f247bd87631b6149e67d592750dfa3eb293ac32d24fd1d8e02d8083087a13943b18f9924e700c403d5265810610f403f876380b6020c21e85c30ec61d6c418887f0f5e46349378fad248f0c0c37a51b79b6247d408180830bc246dc22d808324471c0c95c51b7810610f493c8abe8f9347d46d8805b010610f42e1810303ae488c7c891b709da10b440588310f92491c76780730652087c1b982190bb60f7c13d8fa90d0a0ac2923c0830b8636c421e805b236e13b4216924510bd49062ee92a6a36f488c7c88db1248246dc76752419b6249149118f911b62016c041843d10be48ec96c52239b62016c041843d0b86210c276842d24f2217a8facdb100b6020c21e85c302ca217c21684ed23ea1d943b1875b0fd220c443f88550f5e49047bd926f0606491c7c881892445491e8f192eaa483020c2e1842d09da49047c881891d9e13c47d685dd065646848a785e70b2e3eaa920c0830b8610b42768842a4431c047d651f582ca020c21e807ea343020c33d868b0d0a46847d3484381061c0c3808fab1f5a1e5635b84fb8bba1bc2081c0830bc208fc3ca8ecf047601cc0eb8db119fe170c21e805b1086116c2018103236e13b4216880310fe1d6c9568e8701e2013c013807b2482029427d51b782060ca40c48073236d040e02d8083087a170c194818900e6217c21684ed02be03b40788e87005a040a421c05b010610f42e1832900e6210c8fa84ed085a200c43f875b255a3a1c03d803124f547d60c491b782be03c4957484380b6020c21e85c3065206240398cff10be2bcc479842d09da1ba4421851702be05747d6800f01f215442ee86f7229e14cc2758579033e11ec20e47959b6249143ca4fa590a620c43b1807a9c1316c4302871b0c891e563ca84311b62015c04185e1047e08ec2e1885f247610b47d684ed248d21863b291f50bcd1e566d880830bc208fc11d879506062182433d1f50ec9218602b80830b8610f442f923b24ca10b242fc083087a1f7a42bc68b0bcd210e041843d09ca45ac7cc87e18062104c8e3807c8f2b1e5474380ef005a015c041843d020701f4081875c8f2b063c02b8083087a2bcc1958fad0fbe48ea3bec18b0f291ace8e8807685bb137c29941cb8c0619a406ac57310be2204421408580c64882041c1cb00a63e9406a8db100d601b40348ecf1ef638dc0e885d10106174c2ea8fa91f5a0a1424b84f106260b72041cf8301aa36c40418fa5010a08d421885fb0b523e9c2fe81cb00d238dc0368f7b00d63b3c02992750c0309f42e881d1092e1804430886710e21fa440387ab0efa10bc104813b01b5020e0e580d51b6201b47bd85d100d238dc0358ecf00a63e947c892f70f621fa440680830ba617547d48fad092e1086278842e8107072c02980d51b6201ac767806d1ef63e447c192f70f621fa443380691c6e09f42e884210d663e6404184e309ca3eac74382fd0eef0b4c0b589d68843072c06a8db100da3dec0358ecf1f2217440348e3700a63e9413e92f70f621fa440688670d6610847d684f1085e125c7d487e1010a10c47d292730be91ace04284311f4a17f42fd85a91f4e180493a44218396014c06a8db100d63b3c0368f7b25ee1ec43f4886700d238dc13e85d11f4a10842d485ef1f4e1ddc300c4970c061a043344421839603546d8805300d63b3c0368f7b25ee1ec43f488670f52220442180691c6e09f42e881d10032006c04284311f4a17d421086b30d6e3eac2d185731f5e) (ReplayFast.packedGroup 6 0x487634786871f65485e0359215830e023a8edcf83239f493c7d351cd892609f404d85d121954636116918ca38b11ac8c851a7887210cc7cd518d9c423c4478980612313174413e8faf9f5e3e0a8c1c5b3083945fe347868d1f6145de1ec833aa2e710e478d516d8d3a17f28b5cfab0ba209f47d746b9a2161ae28b4d10d2341455639b8096a293174c8a550ff8766068a871c493092238f2865c0d9245a08127d7c80d10060812449c5db0439221e2aa8516910344cc9578f8090ff10e474448798b9e473a300c05f0c0121c62e2921c90df016491248638b8a471242bc59510ad21262e4926889bb181426e478588061e12191c07306451ffe34087fe908f0164938484580ce497a41ec06725ed20ee0e7916890631c2c8c4482f8a8a45fa238c49f08e1209e2d691a6835b06540d641e5839e07920f5c1cf03d5078e0e781e283d3073c0f44825868e432a0d7c195035d06ae0ca81aa84130744104420383a2080a102c1d1040920861ee90e2903320f441d4813907a20623f4c83d10251e2641e87888e9f1fa43a747cb8fd21f2a3b2c7e90ec91d36418874c901720c4405477b90621dea3b9c8310ee5027e437809e902321bc40847d190f21f42292c8870a491d2e443874a8ecf221c3b3480f910e203a3e9c8930fa51da643187688f33218c3cc47e590e220823cbc8710f2d1db6440876c8e8721fc3a14573909215ca3f1c8470ae51ece42285728a4b20bc29244cd904e13323b4c82509990e163f283848e971f8c1c242458f66091204fc769013d00263a580088e871d0c004474d8e9a00223a7c74f00113eb62c386469f5717440338fa9892610aa3a3c0610e8d0c060c883009f4f019c9374f9983aa485a7c8c1d72399079e2d081e69f07019c8ed4f7b880a45da767c54b23053a1e1ea90fe9c6f175c8b646c38e1a1b0a128c1d904a108760eb821c8437075c10d4465880a11920ffc1d503fd07f60ea81fc83f307540fc41fb83aa07ea10cc1d70431183e387860e8e431c2c390471f8e161c7a164c1db059107de0ea81f68e4b1c2c392441d88061072421c07310853826039929090ab100c8aa47b180c2019c7174785890210720a0c39507220cea081c37107520dca041c08300ce3dec081814100d61e144218fad0f62018471b808d001a038c42a81550dca282a3c2c08300ce3dec081814104521e126d8c29501d121563d8808300ce3dec081814100d60234007815f06521e123d8c08300ce3dec0a08103030a1e163c28f908f4f050c01343358cf619ba13cc1a701b509ce139838b04f1050604180651d9d020e04187b1028210d47cc84e31f561c0c37e92151f2105067c187b102823e448a48e870f4e020c2e188551f5a1bf47d78fab09c63e6401d83351ef647148c68fa910fe1fe4425841110ae179c2338fa70cf6382267fc6050c890cd63d881411f22452474380830dfa3eac2718f9900761e9c969833490ab05047c892750f6105063d8814101061c0c1a88fab0f4e138c7cc87851ef633fc93791f51d0d1e163c280828f63050476792c11f06020c8b58ecf010636c47bd87b10b2e16647d584e91f311ec6041925f1f5a05042e191c51f52176442a87e90f6249bc098842d101620c442991729b63040c0418cff1f223c646d852238b66493286dc3d921b5087e114806d03ae47342ed828d0526087a058c25301610c8e0788322866b040c78c8fad045201b40a081650106170c216923b09da3b3c19483348f4f020c2cb85991f56138c7cc41418282020c3d3916b886a49ea78cc06d045249023d3c14122d63c647bd8cff1f224524767925f1f5a1e9c43f884b22e63e0a910c1a9154145ce04185c3238a179c7d4867b0bb2496c42a88038fd21ec23d3c08319fe3e448a48ecf24be3eb42e187a7100610b4276927d01054526081808300d6139c7d586fd1f5a0cb427e92a49e33040c0a0808300da3c647c88229248236c278cc14119ff020c38184e71f551e163808fad0bba13f49284323866e057a16fc4630915087e10f8207863e0e6a0a0c2df1ef6081c0419149086210d47cc8f830106040c2718fab1f5e1bf47d68045080606447438cff24ea3b3c077917306060c8c91787ad10c61e140a0813d09da145c26d85630a6603ec78c81a91c6e01a405480270b1e161437851738106170c8b987ad10c61e1474380ef020601140c8808f00d238dc37a84ed246545ce0e8820504f609fc7d485d924aa441a8a4c20705be3dec743917322923b3a8d0c5d90de1452604185c324be3e0c7d691491f56165c8e28fa90bb221543f487b1245e496c181867b0dea179c27692d71095215604185c310aa46828a4d25f1f5a020c2e184e30d6e3e642cc803b22920c0c96791c583a247128a4c0830b32452491751739d0e020c8b99278a42b49d47d651c584fe1a148e25207a386179a8b9c0830b86138c7cc859900764b54276917324de0c0c37492eaa2e7138c7cc80830b3247d23fdc045089e0d0216fc103040e08a4036808303220b7c2188435012601147cc42df8206081c0c8822900da49047d681d71d0e020c2e18cff0dfa3eac2718f990ff63b3c07784f1247e48f4181821906e20dcc1d482df07aa0e6c78c828b25d11fee0418103045201b49208fad0dfa3eac0c881d719fe0ca410c821f06e20dcc2ed83a905be0f547d4839b0516)))) (q (q (ReplayFast.packedGroup 6 0x1ba492b8e4081af0f5c1fe40878106021c0e4832701ae11647be40d780c2124c21885c30856201440391332456113c7bc85990826000c01d80d71d02069c763927a864f072422c81c90862020c44081c90862020c7d588072456201489980610926021c7898f85089e3e044048ed500d60c9a404c44f1f02166421881a901ae000c20943278b323eac403922b100a44cc030849323e23a0c209920300060c9a043c1c908b2020c0e48087030e20228b9c5d30b521a5c2fb4e6d8352036a585c7010e062c2c720487188d24642404c493101249ec0c692de901305940308493086217447d5880510124674899921b1096113c0c681910a2a21c47368ed125223a247c980ef060a04f2736ce6d25ee4b7a736ce6d0076464450b84ad248121c64388ecca2d73e0c8df84b2a2ab443437d4ec780d6480a190c32102bd384e031928095cf0f541fd4087839211640e484310106021c71c8f7d1f0a220602f916a810f07242188083010e22047178e310b8a1a3c4228e41089e38d4920884b218649f2440c0830392021c218805d11023dd4347849322a922060e480830862124c42291db248e3b1a043c2390392021c2188083110238647178e310b8a1a3c2278e350b32490442590c31f4e0c0c9528ae71c25220604181c9047210c476a88811eea1a3c249806122ab170c215919d109649042278f789103020c24988809eef212c9204881810610c404585c5010e3ddc18192a502ba069c9128e831f56113c44088049eef10c48ed4ec780be45ac7c54e3b90be1a3c8e14b258d061a3c7c38f8b09723e22099c1330e912c2e25c8e3e960f119c2064327834e035a0e4c08324d249fc0e4832722e6386404a822d045238e4718868f160d2c262f392410b2e38d42718e3e960f38c47198e2102de0f945858afd22aa145a08ac11501f5221e01b91c489731adc8d04327839249fc9348083064e2c1c25c90e3164a38bc2e88e1900c6020c7108ec7161210b40b388071c261f9427288871c6a17f433d8697097611a471d4ec78ba613c49648e40964b08d47178e191c660c147188e2102de0f9457992c315f912e658383271c5e49a470c81c924fe3e0c40387e5164a12e40414b25846a4b847194b07839249fc934808309262c945838ec6964b020c93f926903920c9c7bb9188960f2c94583518d82de3c4a8c4cfab100e1f9424984b98bfa145c33d84b89eef08d42499301231208d47bb918d02de2c1a8c4c06123124b847bf4b47826204bc5a34b25987e04c40978c1d25f22d4a193c1c924fe49a48b98e19164a45cc717832704713aee891840c864f49a40e4927f064d12de098842c864f38644228e4113ba29ec25b812f064e06d44fb4b259d764be459244b98aaa12e28b9c1c923593c4625a85e708ce4c0a76ac49326012c9655f8b93025e2c9275dcabf172604c45c144b794f604c452d41c9a4fe020c0e484b71c5e01b4937923f008a1f661168092896f49a40e48e1924fe020c031923f24de17442d68e8508ce1f6496085170bfa4acc72085550cf6174c27890e3085e46fc25b47d9a4d2072470c808324fe48fc93784e51c26138c71f85d1046a38cc17e816b05a6021420f8aea839349fc0e487d9045a02523ecc1c900da49fc04187d9234d072693f81c901293a1602287778b5a10720e4c1c924fe49a40418e85046a1ddc7bb8f1109264b123bbc4931d0a08d476a84e309ca0bf42e88ebb258a39d43bb8f209dab4ba496292d69d9713940cf4ebb9efe49e49124e85846a3b2c7428ebb09c613947368ed505fa05d44eb487f8a5215a20e4c083261649a4953923d22e6017413e85d1040a1eac3cb91a70352489425184e50392059c43f530b88723df2962c16f13c1432e13e90caa58317542fd527f83224c2c719926924fe4b0401f92c5257638e43808e410bba1bc438186b71c7d4b160c88e331c4238647178305258a38c2985d27f23594c260da83db07ba08628d6d1ad01054c1e1d681a0a60b00ec92553038b261072980cec700be462476452f7a4f249ec18292f6a5f30f6c0da52f7a52249ec2e2805f250e1ebc4058faaa5c30c148ed527fa4d2020c93f92e0a5d7175496452e988663e3a970ce8524de4b5c0d4818d09264b7e4fd81b525b70e1c0d052d98d3a17d296bc4331e2d49fe041927f247e06340c884e31c2638cc71f82fd05a64b5c8718a4ea5af38cc71085ad0ba617d4718869d07ca025c5244bed97da04ec5eb52bb845a01b404852938baa4a4a93fc18d258249a4041819109c60bf428892bb1cea3c54790849324fd4aee96c922303520bf495d81b5070e0f5c392873d25ae3e5a96cc2fd1daa124c52752d789264b56527835514d94b4e1c383f090e321c47bc4e8588663b32438c05f1d0a3e6c78b8f8f01de06a443852d1a4c210b2967c7e50ff93b567368ecb05a63b5284cc2a921314b1e2a881b6a58306340cf52bb93f6128c4ff52af88c602aa953c4391da143e61ec90f8a53b0e541a152919da206a478d527f85a6293a93dcec703523c4293ccecb03523c5293ac4110ad610aa937c4331c6949a696e9216a4bf448c92051c3a386490292dc0a508f63dea92ad2410b322b9a928c5c30855217e02f885ea49b171410252418b32179a91fc4391c7148f621c8f84a467170c347842b245b46fc25c522580be09f4102922d01b5) (q (ReplayFast.packedGroup 6 0x1444782816b060a2aea5b7ce11235a419c3d88459209e123c2358433171d0c9e8d6906716de39942498a130f6246b4833845916de3994249900d234e08b47ef805f04fa49c43d587af2456202c193851709da10ba5b7c7b108b2469c806806916de00fc04892bb011e4bd47b382331fbe05940c38eb507ca3eec78282cf060a3ec48c5835a96df384403491ad20ce1ec48068b6f04663eec12c8035033e13947108e43209d2dbe70891ad20ce1ec422c900d155a48cc7dd827304b22dac5b784a316e148ce3d880430b5e07f40fd83b1033946b63d891ad16161ec490ec4590995486e02f90c524e10c9e0c38f67064e3c123d8d0750e0641fc271904f086a1ec28e2d2b908551ec68e28fdf00da41d484187b120ce159c381907f09c6413c8d384551f424bd426284cb1d6a119c33d803b242b10448f8d1230bcd471683a90830f62419c2b384550e0641fc271904f1f42403421a806710c641ec35084ca8f631c0c83f84e3209e40348d3868f087e490409e884b1c223e6c7ef87b11cca3e7603480a10f293e6e21f900d0d1e04f4708803f2482212c8ce806d1f3a10ac03280611e0a39940c38f9aa38701a490a51b789ce3ad28d3d1a70b8641d28d3d1b7234e419a8dbc4590ba23f7c11685fd235b1aa484151a7a34e17447ef51a788b216f41a28d7100da4afc1168f79209e2ab49188fbb1d6a0bf4167843316fd46461938f66a31300d412c919aa2cf39b48414fbf80763ede16781e89f6b1164021823306813ece033806b030e4034047800d0052010c01f8fbb1c2209648cd87798ef21e6a7d8c063060a4a1a7d0c5991f3f165c82784e320fd3e6e4218f9b01193e76806868f0b8601b4248849320f6399442181c91f3708947dd4f938b7207f27c7c2bd07b20cf27bec3b121e13de6119804300da39027bbc5af03f53c561ea909e9e23454442685e69daf124c9194ed5807a169c20982cf1da720043a881e89da300f42d391609d9b019c763c5d1236d09ae13581f69d03127c4f04e75a0ce413c2d687849cdb174c96c47a18f421e040834e438b4e466c89484129c83175c2d78e3fa56a08740fe90db03f538f62dd81fc9c7729ec4ee812f13ed38e615189d29c6b16ec0fd4e3380d606140464e2f8e0640ba710c4331c3313948274b5ba2a207a2592c04508a2024258ac345067e0c145c34b0b8ace420a584c70320fd224e1d981a0908700f42cd85e7109a44cc8a884112336119c1299234903b00f420947b18b8a38ea3a1c5d100ce0744861919d0f2a3e9c2168099026a1d0a3ccc5d100ce09fc2488fae8f2b17440338779a1864a1410244278b8610e42158807233a1f944258f1085d30a542ed914683930a54449413da4be221a081c0ef02d604f206dc5dd22cd021e04181c9010e036c3bc81030f2a3864647806d0862116471c85c30f3238cc78c8e4109e2388498486fd1c7e390c174821f21c6109c58a81c116b51e6606d81c90106021c3bc81030f2a3864710816f0f32438c560479988b22c2c71c47959c320194218822d045238e47198e310b861a3c584884b233a10ac58590e28207036c0e480870f2a116471c88431c8201b43808e3306524a9408144279c7a438c341922d084d1e5606d8e21010e07242188083045a08a471c8e331c62170c34783e51612213c3e382b104f649143808e408ef3072404580db08b2064471c8e331616020c8718a128c130d8c1fb426984d218243d8456d806e11ac2b646e78ab2149441a456d896a207c40e9133233a49d2191c0610e8e0a049714279849e164206dc0870392020c19180db08b2124c03084311e323c8c2e6842b100a44cc78d86fd1e42113c78b859909ce104c01d8e7481b7072422c8083010e0c8c78c822900c2124c03681c90862113c0c880db0bb63e4495a827b065209e421584290b861b9c7db427980c2124c4028807226648ac19380d91da23b34001929481b7020c030849301b63e2c7df87470502201c9158279064e3b5a06dc061092617342158807245609e4984856d1d923b4c14080db1da248cc0e086e3162909e6194821902ba09ec13c456d835213c45ad4323810e072419184591e2a3c6c38087031e461e54790432383921164191808300c2124c043806d0ada3e4c7c283e5164a3edc2ee8843043a3b44948827b02de036c3bc8799038d2c960e4844f1f36020c03084930862173437f842b1f6a3ee440387e5164a13748bf8fb108d212d2592c083092601840e484310b9a10ac403922b1f6639b414080db0dc64a440e08e2e8adb0724043806d0646113c04184311c6a15b45924e35892601842e1842b100e48ac2ee8843043a09ec193856d1d9138be0c38b14964b3dfc3808f8a8647020c0308493010e0724218822d0116113c592856d1f2638d41918fb70dfe3ed42738e2e8adb018424985c30d1e10ac403919d15d2212c92085e71f1e15b42cb87011d023e7c7d084b91f392c967c28f811efe170c380870308562c948ce8f769d1349843a34e81850219a2736c4931f66487491687469c6b4b147684323864638be744817513c120261408a3c87eb15fc32242e985d20fd41ba410384520644194810303411ec60518250864f01747364087810e38bc04181c90f6210c471884591c721a3c2278e350ba24904425919d2186081413d9287060610b42cc88631c7a) (ReplayFast.packedGroup 6 0x99a980c5c3064e37cc21e802b013641ec8de875d246e124c3b6885320ce02cc92085e708ce413c2c9844708394bde0fb81fb05ca15dc128839aa5c33ea483351b9864e37cc2188437237217e296cc03100f94b162cd85bf0d0a3c448c4507b8056386602a807a8eeb41ec3ba907525b2386491b885325ed38661938df300b64b841938df31c324b1297cc02b00f54bde970907b0eea41d42df8f9f8bce49047cf52e9961601f2430c86100f54b8e193843d1be54b861938df30eea10f483a4e198eea41d41938df3087a38623d0c7a103d14b5e193807b1be54b26193918b1be54716274907e84cf099c1cd4e19a0f61dd483a85bf1c32012c023904f1d6a49543ba907525b241ea70cc3271be641ec3ba90750b7e38647328497237a41ec73284970eea41d496b90670d061ab45484e19864e37cc8e2906725920c9c6f9805b0eea41d47b391c520ce386475a817300fa1d748999295209e12048fc92df876e068270cc4e70eea41d483f859725be213489984131c314b7e3ba907520fe165c83d85bf0bce4b66342900ca5af0c9c6f992c9805e00c47dd904f257716ec940c44724fd47161938df300b641ec3ba9075234e47142cc8597005a413c92fd28120fd47161938df320f61dd483a85bf24bd469e2df8683092247128c8c5a70822466c233825323f138862d6844924fd1dd63ba900d20f60c9c6f98d7100b6469c2188e21086e3844827802b09ca3ad495d875d0eb645448618ec71fbe175c03892c31f7609648c481e30b4a0b3c83f9191205d4aee2728eb5064e37cc708802b231601da8d3d07b0b920c9c6f9805b201a469c82785ad25763f7c13f8799040a419c3d78449246e49fc962c07b0056384295dd1a7209e41ec2e483271be6016c3ba8d7100e24b0c7dd92bb005e497c83352c380a2390295dc5ad089249fc708900d064e37cc7dd802f00f61d748a8827304b246240f18b6b0b4a08ac83f902f059e4a062748eb4a4ff012c3c251a7a0f617241938df300b6403401891bd00f612443ae875b20ce44cc8618ec71fbe469c93f8fbaa34f175c2d78227234d49fe2d38412a32308ac91850cb8b4a4622720c2271c811dd6806907b064e37cc732828124fe40bc86590c30eea4a047ef8e091e0a125c8c850cba4fe40bc95c83271be6403402a907b0eb61dac03d80771c42384404d92bb1d6a05a478285c9092e38248658fdea57738847088431064e37cc93d92b90b5a013c953841d1f76119c12c80b2a5730c9c6f98029005e00b47dd8eb5254f08c42d7929185d607f293fc3271be649fc942c031005a413c2728eb4a4ff49fc70883271be641ec02a927d0eb646747108746a503172c423527585a249d293fc3271be6403483d828100aa00ac04d927d0eb61dd424b80d8a4fb0c9c6f9807b00ee05dc75a84e524f710dc82752798b4e104293ac5a503d149be2e4802b24bf12448de460f88c2183a923c2bd0679491621885fc9c430c9c6f98e21086e012c827523f8f021eb291ec1791ecd48ce2d6844d0bf548ae1828b82a39b0c9c6f98029005e07ec7dd51b98b5a413a8d6d1d10409469e22985faa31705cc7b34fb388a617f27d0c5d70bf53e6e0398e409ceb0c9c6f9817102d240bc1758eb48e87172402d802b09221d0c2154e21864e37cc218843b086e39d23d8c0550f612db61938df3161705b47b347b18e8e1d0e8dc807884d70b9413543278e8600fc193902f03221ec42e185d120ea3f7c22c823500da024a3d8c327205e1ec418090748f631d0c01f8327205e06448068fa10f62005403680691fbe399442f87a9218645444258b6f20ce115404a822f1f762c2c21a904f0902031427282531d6a00e441d4b0ba01a3e843d8806d1fbe01a4732885f2186212c5b7906708aa1ebc4058053064e40bc0c8842d09da2c2c28b47b18e8600fc193902f0322023c7d08743201a10c422a844f20ce413c5b78f9b10963f7c861806711020814732827b23f91d0e193902f201a38443d88f0516da08bc11a82291f7641d47ef8259006a1714031883b0f36430c9388e6500d2388421887429c432db4193902f04523f7c80687b11e0a018c11a90750b8a08bc7dd8e11006a096441d879b218649c47328069040a09ec0c88851011d2db6193902f03222db48338b7188aa02525b6ce11064e40bc0c8900d16e22db40498431089e1164710904e96db384480680450086413c7dd827304b22db25b8d00d00a601b40348fdf239a39923d8ce11201a1ec43fd904f16e210c422a845920ce388683a85c30d1e04f25b8ce110f620c9c933902e96db126c235848f16d91ec6193902f201a08bc11a82291f7641d47ef859b0b8a46243cd91512186213442f8e650f62419c5b7c68f0872179a3d8c4551f650c9e80687b108b246b483383271c222dbc1198e211f7609cc7828259242e28940228433209d2dbe1938b7116dd3886093900d064e38443d88345046608b47dd82731fbe0cfc12c830514410c9e19387b108b20d1401f92bb1fbe388411992171e0a0cfc182918b209e138c272907f1d6a0bf428882d302d62b8a8c5c7b1007e38841198fbb007a169c22c92bb1fbe469c1a28127060a3ec419f87a922a23efc0f48eb506ae06344ec4e21864e1ec422c8091068201a47828f671cca4b1c8ca4b71864e1ec41a284e5257e1fec75a8fdf067e))) (q (ReplayFast.packedGroup 6 0x1bc1938df31f5241d421e925f0eea07247ef8f0524f60bac75a80ef064e37cc21e805905d63ad4016807d0eba455c950527b864e37cc0148fa920ea10f4005877503923f7c02c81fd0b2649862dd87e1209d497e3ba802903923f7c2e88f05064e37cc02c91d3205d3ea62d787751ccb0b948d241c980e20722133c7cd05b100a692f83271be6399402a8fa9209e00c403d875b218600a41338fdea4bf0c9c6f9927b1f5313947d45245809207ea910c33f060a296a8cbc2cf03c53ea675a8fa920ea465c80651cda4c23e0a8cbc0291fbe0c9c6f9802d1cca420e02a885f0f5e48dc21e807a9f530c9c6f9802d00523f7c73280550eea174c2e8900d24e21ebc91b807b0f0b10ec21b9067209e058634f816084cf099c806428d8d3e419a133c5d124e100a61938df31cca01543ba8267005241d43c2902f2572382411592811e0a41fc1468eb502d22adc8e68fba956f169416a80770f3a07a2146c02920ea1e148178293051a3eea149c04d254d0a3601490750f0a40bc11592b904ce0c9c6f98e6500aa0a343d19237248a01ea146c77504ce00a483a8785205e4a0483f85a51c123c1495c83271be6466c585802920ea1e14817822b051a099c806877515860a9455b8293005241d43c2902f1c123c14115828d1cca3d9c0da92208f0b0c9c6f9923d005241d41938df3201a1e147dd802f1cca015493e875d22a249d483f85ab2266099c3ba85db1f520b3c75a85f5086213a471bd04f1543169c40e4785805241d413387850ee90a36014907504ce399480687750bb60594550904f210640bc1468fbb089a38da146c28d1f51420e2d6925f0ee92a860b2802920ea099c1938df31cca01543ba8031154241fc2d19083205e4a547dd80770eba45440f482d5232d4a5611591cd8b5e4692841c3271be600c43ba927d0eba454493a91cc95430c9c6f980311cca015480681650eea176c133802920ea420c03c8aa1250240bc3af87971e0a4bf47b352818b56497e11591a4a10716ac21885f48d771aec1644fa9864e37cc017805500ee1d748a8927520fe16ac3ad919d03d2078c2b585a704b2413c7088e2120ce17d41938df300aa10c47d44aa1805241d40b282671cca1dd42ed8aa1210647367dd87858b5e1e12841c3271be6015401780770eba1d6c8a8919d03d215ac2c985a7209e17d4224843125c12a8601490751c1240bc133877503063ad416982cf20fe3eec2d58785844e4692146c2d1059e497a014c3271be6403498092e3051a059403f875d22661e140149083238a00a43ba85db25c60c9c6f9816500fe1d748a88d7115423eec2cd81e92612384494085b720fe1c0c16a902f232f063c75a508384ce4c04806919720cd2a862dd80511c7d00a63ba85db064e37cc6b88029005e00c47dd904f0b76473455081fc8f0b4b8c1938df31cca0a340b2807f0eb6467402a800b0b8610ac2499067210600bc018802b1f76413c70885bb088e1e12841d2e3064e37cc146816500fe1d748999083238b4a548274aa1843a436c95a48e38b264c32146d301064e37cc3ba85db051a3ad44718e2f205e05dc4e848e3a5c60c9c6f98e6500aa0a3475a802d00f61d7498087751e0a05a407788e30e922b0406580cd15422adc14981b49c5f01cc19492b4851b4b8c98083271be639943ba85db00aa35c47178073043a4ad4149828d06520cbc1cd902f05e23eec017859b00f61d748999151103a49d48e2904e85e3013417883b703ed38be9719301064e37cc73280551e0a139c717930f005200bc0188fbb1c7a413a987c3271be6399402a900d04ce4c049718f0500f61d743af91510f2e4c3c7dd883b1ece05b40d48ac30552071a987d2e3064e37cc732805500f61d7489993011e0a139c717907f0b2e01340fe930d8b7639d6209904e9c5f41fc2cb82cb1cea1d748a8930d03d238ba986d07f064e37cc0178e2f9f760bac7174e75864e37cc03d807f005e39d47dd530b809a16e417a81fca6072c5c24f8b1ca6030c9c6f99301209e420c017930aa1070c9c6f9843d0b8639948de849320ce111c13390830ace132a980c3271be610f47328055260115c6899929484cf0c9c6f98e6500aa19ec133857126064bdc985cfbb044640bc2718b08a613166c8c45303864e37cc8278443260300c42cc916180f645843ae45718ae21dd2133ce65201a1dd41338571a0ea0b9634e908284cf19ec1938df300aa099c2b882e525ee3eea172c775064e37cc172804900a20134708904f1d6a110c0bb807f0eba420c89986a1110e419a172c7750bb6087413d867b064e37cc91e82e48ae30c9c6f980550eea01cc782843d0b8605c403f875b233a10ac24990670d42420a172c3271be610f42e1807f0ebe48dc3e38853055e179c129859303f5099e1938df30cf61dd42ed80551ae240bc133821b256a0a4c146801700164bdc7dd82e507360b6c164857903f9099e81783271be619ec3ba80551ae20ca4192831f1e0a099c146839b260200a49818fbb009201440268e11209e3ad404d84430b3203bc03d875d246e1d2442985710bcd4c0e19392f71be54c0681782e5864e37cc02a92f71f7609ac1728e1103ee094c98052f78b8610f497b4267863e0c943ba85db064e37cc02a821d002a002c21e85c304ce3eec97bc02f0b362182133cd7125ee094c9808e1104d6) (q (ReplayFast.packedGroup 6 0x12623b0c76107560fc2833c071004d413e32c8e1a8ec31d844ee502f8c761c8a806c88d1032155a70dd1150e591d860e08a7d212205941db80ad212629dc0df8a691c360f442a6876114fe29dc53c84c708ba195c25085690e6a1cb454088950a72186c40784728ec315341e887370ad20ff453c849b07aa0f4c22e8a3914b64334333812d0ec13f7e3c884989c37153c71d8a7b14f23f7c52d815d0dde403439b83fd07aa039c51c90cd0cce386c92b8e1ca01b29ec52d86ef14f229dc53f84c70cae128477d8ef90bb245527efc3d30ac60ff27ddc9f7037e27727d4c55121912c2e37782b716153e7e1d788ea9ecf0f443958f05a14e06b275ac54908ba205a73ac6670e591d863b084989ccb15fc2fa4e37912a3846857911c902f1cb440b84989be70e541384db18dca421a6cad1030e2d35c63828d6f8eaa225a5b6c7e911352c2e3f3872e91d70f541fe482d81fa4c1a40dc6ef0e551f062a4878587961b94395477584020a623b0c791035d1d263e0881a88bf1d544444385905a226a193c3d3226d013e0279182862316c436c85870c890c2e1e9835d21390b9602681f684af049c36d833c8367082c14b416380b6019c0328d94826b169c8c4410393c2275406989ce81db015403b409982ee3efc3ce807e805303b404c80290ba23f7c11582e48053058c3c28b6d161600a4081809901da031c1938df31ade06cc782900d038e0b941158fdf25d2027e0e7875d0eb64544861919d23363e9c215842d04ae0954188830b026a0e143a4845f013d0b96014832716da077404c80ed0eea08dc1728db0836740343ba80290ec21d6c86188eb0eba44cc73a8eb500de058c3c28b6d1616040c1938df31ae2071c70880a101d606cc71b925b24211d863c28b0b0ec1058e73281630eea02642e985930be939d63ba809905ca1dd40b180990f0a174c2fa88270b2615dc827867323ea23aa732c09905ca1dd23c2c7750132174c19387851be52db67dd877502c602642d7916696170c9c9428df2961301bc8584163813211340b148eb820600a43ba827b052a3f7c3dec5d10409058e0b1900c8ec3040c96b41c7a39246220b1c1631f76413c1938df30062169c218810322c1058e82783271be600c404c80ed0862040c014822704624b5c7ef902f0eb61d7c2e890c3233a1e5c7d88205250e10b4782827b060613b40b181a71ece05e497d413388d6103a081c32700b637ca04cc3271be6016c04c40b181e60b2204cc3271be64a141938df320ea10f42e187bd1f7603b4014877525ae1d743ad875f2186467495e87c7085a2c240588127038e49347ef8071052a088c174900d205e0c0c381907f0b7202640c98f67009a0bd41f281ff04a60aaa04cc0290132069c08191b6813323ac0758aa5013204ca174c07105d1071e13d87bd1f760c9c6f99075087a4b5c3ad919d0b86430c2168b090ebe1e5c07680291ece1d847ef8223201a40bc1f2926d038d1d8683a85c3064e37cc21e92d70eb6467421680b121862c2491b88530ebe1e5c7d3813b0ec102c67b3802920ea170c1938df3087a4b5c3ad919d085a13b478290c301623f7c7d38303249a09ec0b181a70ebe1e5c91b885316121d863b0900c82c701bc90f81628ec30c9c6f99075087a170c0e382a71f3d02c6014806f0f7a3eec1938df320ea10f496b875b2186170c8ce842d16121d843ee875f0f2e1d743b680ed0eea0ba414a8223201a40bc3de8fbb20ea1c0c83f85b9060600a40378f6707ca0d6c16580b123fa3842058c3e5038e069c075800d013202c40ff4b0989da1ef47dd80ed064e37cc5848b0b1e0a39941118b6c9ccb0c9c0768fdf047a3e9c18192a51f512c2e07683271be605c4098902f1f4e088c7ef4b09805201c40378fdf1e0a04c47d347bd81da00a419381dd0f7a01c411d47bda0ea1ef470883271be6016c21e900d11c700bc8e493088f7b0c9c0ee80ed00521dd4050823b05e70a5407242f18aa606e2146c047018903b617982f10eea00a40e48fdf0ba20a341938df301da3eec0178059018e19446b7807b0eba1d6c89991512186466c0f48fa7040a0e8c15b83c704861d2c3de8289054a4bdc83a844d1ce90bce0768fbb0b3641d43ba85931cc90bc6507828d864e37cc21e90750eea174c1938df308760a348dc40ed8eea0c9c6f980ed086210f421d907520ce174c2d781018d3e17e2076c77501da41d42d78e6481db0c9c6f98775005207247ef805905e203b40808eb5009a4c2c175907f03fa165c930410181da0bc43ba802903923f7c2e883271be60164016807d0eba1d6c91b90c310a6081413d810105da41fc2cb923c82030c9c6f9802d2266238c0fe8051238903b61788775005207247ef85d116160c9c6f980591ae240bc92f8b091d6a00b403e875d0eb644cc8ab90c3233a238c7d3842d060613b4381907f24f61664827805103fa0b2c076801d05e606c40b140ed864e37cc016915d01da040293dc775005207247ef85d1205e0c9c6f982f100b22c2475a802d00fa48dc429886f04f648f62f3918b8cf603a2179c00d014e0bcc0fe4b09a6162c22178c3271be60bc45b6d23d205d0bc61938df305e20bac8c58eb485e32db478282f11f534b2475a42f196160754014804d01e20bc40fe81f70af6009c12480a104e92c2e1938df3005201bc7828b0b0052) (ReplayFast.packedGroup 6 0xd641f7430da14a1cb43948523061a1e0aa01c391070e09c2a00c547025e06aa9ffc2a7110944d63999134a7fb154439b8568a7f715649fcd16f0e5506ce1ec81b2a7ef146c28c83c50dc60e1439553f5828e0f6c19c53f383761d82833c299053a02848334df3876237cc17c53f18c7a09d29f7c6430e454fb6024826d03fd11e623c8532863b16c49c6431b863a0df418d46bb81e61aea926c05924994fae03580f102fe057a9f4c71b27cf159c39c53e585aa07a29f1c067234d481e9038204a7c311fc3224b2383522c8a894c5a722513b4e2d3803d1da5492e0478091032208e2866d0cd14713ebe0338faea25300f4894484980ce2122769d24b05aa3b4a8efc5d100ce430c8ef53df807a169c8cd53dd844e4f2a8eec01b23b944a6208912923354e2e224938aa7ab17249ea539989224e627d7c5d11f5d483e13d920e8133169c04c4fbf8b4e3efa9edc49323794f662e88846a7af181434c8670a7ab125c8de53d38d3619ca89cd1390e314f468968718a79f11fc42a53958bb64e529e5c04927954eb62d493aca79b05fc04653cb8b6a09b40fd52b38baa4aca5f6c285092e2fb459f47a18b4a0b543d053c9a18a466a8e4d1c923354f1e2e58683027b10fc09e53c58a9a06b29e1d2cf08214f062ca85e6a77f3b3c9ded0ad07d50f9e3f683e68fe31edc3f84ed788723b5a9ddc54d238a429c8c253b9a6124ede3e282aea4df10ec937527784fe49dc76353b586720c145b953b38d3e03a29d8c6a50bed4ebe01e85a7275e04d29c2c5b3008a112c9c253afa2521042788d3090b363c42003c49108d6001a9d6c6a30bed4a8e30292a2a757096450e519780ee465a9d4c2d116cd4e9e2e891bc800f10cc01b84b50ada207c003876d016549ae2e9926aa74b175c2fb53a38d0e124425a53a1a38e103a9cfc26f0c951ace02c86b31d8d4e761188fb2a7374e6c9ce8a23054a29ca9cec2a3054e28ba9cdca1d2736290a89ed13d0c8d48f6847923d10654e6e1548a36a73317248de4e658b523994324518fa31e02ca9cbd0c51d8d0aae13d87c705554e5634d914aa727089c2fb40818b66020297bc05b25ed4e4603388628647026c24b8322a5cb0184972408188fe02028efd1df04094e3e02d842ca71b18148ea538b8b664e129c4c32b0de54e1e2d98447270b11fc20e53838d4a3eca3a8c7510ae54e062d486a526ff114c2fa537d8b5a11347d040778f3a01da9bdc05702d201da9bcc09b0165218602d868b0b2a10f42e1886082c3174c0b0537788224dd68e3807aa6e7216c8a984108f8b45443e253398a864ce29b8d1d100f54dbe1e183eaa6db3c4441d4831876a20c2315c62b0c6a16429b5c7d70fdd4da60ec81d7052d4d9e05480a10a664d961c681a2a6c7447c023933c82a705340a98026a6c3093414e46d58806101424346338a6a4af2314c6330c521642368c6d10daa16429afc54124c245bc2ac535d87b6154c0aa81b8a6b70f6c0a381b4a6b3154c0a481b6a6af154c0a481b8a6ab0f3c33390bca6a70f6c0a881b4a67306b47ddc78b0ab1377e81e84371bbd020634d80808ec34ce43b08fbaa6a3082c14d534f85ba4d363038464a6970eec39045ff876617fa98ac3d126291d863b089f70a2229a40e18a7c853f0e7c151934a85370a7c1c8829aa2fb14d4806917ca697090c13253498c72121a92dc54724b54d1e105833ea68b009c2c5846497f30d541a78bf8a6870f649a0c20b0283050414c4e1b8942386a99fc119267b0eec0d0533b8776447c2418722a6731d8453453378cce42ec39753358a6e4472999c4d701f54cc615a839aa1fb0f5487e532f894e29e2996c3af0e6a0ff298dc54d07a21bbc98d4761a6261d82993c3ad0c11398677f81a91cc142de1e890b6a6270eb41f850b9879a42e23a4c2890e92126271dc3d521f51d864fb87611c7627740e08a7d26264c9a995c7350e454c4e1d68a250c3a4c4c39a8a80a64f1d844fb8e3b13ba070453e83ad034228949958a81074e4c9c38a86cb0bfe292a995c7352653139c39053279106429485a8a78a64b14e438c53238dca0adc3f3872aa643083410a8370a09f0a94827531f8dc64c763828d6f0e554c6e09d93198e5e4c5685381ae9c7727dc98a83ad14fe1cdc4758a791472152c06983cd0cce1cb444d8793035e140c71d53178dca3c3a98aca7d0382277285fc0c7217d4c4e308861d0e462a020fcc5b503f14c4632892fca61f0f4c88c530d88e614842ab530187060b5a97ec20b05314bee3998096a5d316e42da8724a5c7090c1528264a5c30eec39152d78a7245f2964c37d05b14af622e8472a573046c0cf52a78a9e15a270dc3c50cae152470d52a1824e13ca316c6370c5a164294ac3c522af15148ab52858dc64a061e2872a8c130f4c30450b18d9642c23b0c76113ed0e161c284f2a4fb0d841fb527b8aae206443d526da14a49862a08784a4bf151c852925b87a2455a817c3b9205d48f685290b58a960f4485a521f83da0bda908c6590e5947d63748824a1d343a438b51c58a9a1e128dcd0d30e3146de22e8657093142c615b90b0a2cf080418b50b1874a42c23b0c76114d2450c7dd487d8eb221f2817c731205d455e371872aa2ab220c88e51158a96034c0d750c984de16d40fe50b185b21f444448716a13b0eac475507f8dc61b9460f507588ba))))) (q (q (q (ReplayFast.packedGroup 6 0x545c3f5551f878a547aa96c313281d54ae3f59529a14a455a721c6e51c85459e85590a5278a42dc0639166aa4f0e2ca7f51678ca20a82721c3cb06960adc0ca854d281e390c9918897018e09043eb9167052d1b361ea927c8d8f0f4c1b083f88ae71b1c3668572995b32b43a54bfb869e2feaa5bc0c707b652daa92c3d72269548e10590f882830f6410583612a461e4c44d940f216e1b6c3288140aa470d841e8854d278a06aca90c0c7024e06cc1ca940caa3f0d541f54b0b878e19642a28b0aa147082c1eb90a2aa3b0f2c37791ef103544f62d8913caa370cbc14b55198b5e07f2a8bd0ab2789095e85590a504ae0e5485f545b897e516aa8ac3bf07d542fe1e890bea84f0f24a134e3d80a238f2a89c5ab0db1544613a82712a1f01247c9550da9921cfa1fdc3b505de0fea617c6e5185d542e1ea9134aa130f148845507873e098aa82c6e51ae1540e1cf82648cef0efc37285490ced4fd61b593f4aa03479c034845aa9ff0a7414c807123cd53f600a800b018953ee37a903aa9f315341e881aaa9ef0ed436b8724a78b0f449e254f5886249e2a79d145034153c61f590ad28dd53be1d491e0a9db146c27952af849a02e495754eb8ca2031c14d54e98b62191a37bc5dd0ded539e0ec81d705313c1685b83d10a9a3c129b4c0e326d15396323848ca9c716d432354e1841e0a6aa6fc6ef0e5d4a663879298a9bb0a2c90254db8afe191a187d0a5061e194485b430f8792065485590a5278a0c3c063878304820a72a6cc1510296009a9fac2bd27e90c3e1e5854d281e0c3c0d554458e1a5112a6bc29d052e176c95a54d580160392177c2ef26950a7e14f94d3873e0fb2a68c6d723fd533e3c7878702f54916a67924505ed095e2a683d12156429412b54cf85ee16e417d54cd81fa4cf299bc549266d532e44d872e84a309441cd54c98c721c92a63c89b0f265002a5cd4b90e310c361e787bb061953161e283eca98701bc0ac4383878e42943e983830f055306034808ca97f434c1f654bd88d249e2a5dc3cf0513196414454b98a321cb2a5bc55302aa06f2177c2ef267952d639f8830a9674cf41778724a96317a435648178a92205a92ccf3d24b23ce2860c3c7218107ce1d881f328ed52be2c185890cdd518636d812728c152b6399863b25c152ae29480b7015552a63718e42a94f08e43518096a8170f442a6940b216d30be3718c2ea8f30f44a3c54a5857a0ce2a51c1b900de06eaa50c08d293601040ce549f9106429440d4f279e4e38941428f38a93b47f40da549b807e0232a4cc5eb0b21525e3338f6aa92b00fc04754938bba01c410e5491912a206aa47c5d50de5523600680e0a91701a48fe54898bca1a52a43c12f1c3d52163c9889b281d520e2a383d1103604eca055481879e455a625c667189551fe035815ea8fb1f5c18d5479848e0a5c88980c70ca251e49e2547b842e0a628f9c23f047201b48f95479a14e42da86cc3dd21b1507e31b941ea8ef02f41375475825a0c62a39c127037151c636d8127068551be2a69184a8db0efc1a683eaa8d70e8438b54698a461caaa33c0e91e710e0e1c187288fe31b6c328872e853f1fc414f53f584164fd2a32c6390e4539d62a48e74a8c71cf479f4109831206e2082d43111390016084800502095186a07940ba14e06aa12bd40f04ae06aa85fd0b7217e4f12125c70f04960e6a186c30d050d1e9ea059430828b05143d3545f80d2024209fc143027d37ce0f686110d8a37ca1c1c38305060c5aa29d0af0e3144c606f94528c4f06ec050943e824344c4313411182220484013545d87860d649de9400a86717cca19545b882e123a8ffc3b323fd2d061e083c3168151660a981b8a8af118ca1f5455872a0e2c13c545381ba009a086c10d004d51460dc90e102bd1e263c487f2a89f0ec409281a504da0bf2a26c2bf004d512e9e582fe88c30a64a25829c84a311842318250851b068414681a284f343cc13c839aa89701c495a54498346068402391f8a88f07b411d544585820e6aa21c5790aea1bda16dc3b105b551069de9184a87f06e40dd806f01c950f6046845aa87700740af54399eb6120c0d1543789061322a1ac417090d0b6e13882db073550ce105808b047950c63ac83eaa85f151c0d6542d876e030c13a542b876e030c878542986b20faaa13c13b284b151c0d5542387620494a10c0c303494c9630d932485e30f74178541f876207d49f2c24704e14f8e335866d0b21413e1e7904e956f00e455b456d886615b29e0c43927c54dee2e293c0a68b10149a251a78872469a5b7c5c316dd3e6e1138f9aa3a701648e95211879e4842938c5a527c918ce24f86329ecf00b49bd4e438a9a3d9a3a1c43b0e851d9e01e8e42864303dc190424580be49c20ccc1990ecd074e0e98244a81f1534a07481b8796206a93cc03d24f14f5e2ec93d68f7b019c3de40db89fa036a135c04904d548ee032923aa83b0f5c90450d5874243529f6c4970d02172414086030cd11aee2da93ec85c70b8c35d4e3580a238d2995c3af26553a162288e849f3301447cc541b87ae4d5aa0cc535095a156a980d30104c1505e42a922304dd50560d193630189504e0d081a3014244faa08c1230349503e1e8872aa81b082c902481b8a8a206aa05c54d215642940d583090e5550262a08558a80f083c3369112a80b) (ReplayFast.packedGroup 6 0x43149ef561f875e587ab23c06d045202423bcc77927bd59160339206ac87096c8cd564180be09f4903563f80da010c1128090ac7b466c3e2c7c5056558eeb1d8a9f0c462a22b1dc61f0c3a2a2a210c0650841481e2e29206a99715341e78ecf0cce1e4ca65551b872a546ab0dc3c50a6e586ab1cc659042545ee1e1854322f544e61d3861d227158de0dc8760aa2b0d3ca8a56358aa20f5c0dc54cf825a46141a494ceac6700c42cf841283d700e42d281eaa52f05bc94b479d84b61e72a87c2ed2a1d48e601885c324724902583cb0709894bc6035804125e11dbe12293790ede1eaab18c3031f4d4706033827f1d8e4704156562f8606430c7d3562d80d2023ab15c02f00f558a602c807aa3b317448ec537388de00dc9b987feac4f09ec3de562585a2410aad9d5b32501588e8a98414a7f315049fc5621810641bc1689028a8b30f5ca2c561f8e6a1c82a9ac2b72a6954bea9783eeac3b0aa4a69561b874250249fd8835107e42bc3ac946b0dfe0faab0cc87728d5585e1d58608a11f0e84154861d2372534a349c4a70cae423c349886d1071585615483e8ac270fac200855ca8cb0ebc3999464ac231574200951e8da745bc2ae462f86aa1fd2307c62f0c1d18fe31f86d30e494fbe39f93ee8fcf090c3f39210ac1f14f42ac41af87a206bab06c3cf27f5370e21e8dc2abfb1d641f750a386c2428aa19c36528654fa635393e89daf018476b5599837e57f209fc3c92b31043e087813e9ceb0f3c73a5271807249c2b05c02f0105027e033809ea32300f48c85067a9ce419a980c3a326014c8e1e59322962b049c58a487980ce21e289cc537227158261758892ac0f0f2c5ea4b75878a0f3c5ba51718a8245c42ac560585f213a417b5603874e1c5ab00c3870679514e1d09452abff138c17d55fd87865002afdd2d7144557e6a7e81a29b8710dc7f94dbf9b8610d46df55c9ab9213aaafbc3b50e4956cead9889aa7f34fe42ad55f5871e0e1c17c55f38aba10041f755f1803a003c06255e383aa578aaf7c8a12bdb071445f55eb878a084a053c0a70735134e9af89f2822b134c08a55dfabbe4d7c52d55e98c7653daaf3c1110341575e13f95d6abcb101c2c685830de61402af1c1d904e153161d094c4ab4f569c4f655e1a23e0284a0a55df895257769af8a5cabb716ac2d782f8abb315048be55d78b962b52aeac3670e79574e8968716aba314d49af55cf876a1b4439253fb8a824feaae6c9d1038227aaae5cda31ea64bdc04155c183aa5702ae4c85505f9571e45882a31155045615f8114ab8b15f42c5864cab8714dc29a8a8a821b011c08655c183ae08daadfc34507d556f62378bc6a427062c0c292129f77150c7dd81aaab77010ca2f55b9ab5a27d2adbca3b0546289aadac5370a6a2d62a13d42714b1566eacd8a0ca89b0ecc879944d07353cb6140827d1e5956ce40c855aab6310ec3cc54bf874252fca3555afa15e4b5aad6c9ed054627baad5c54307861e2e2ad878b035956a60158860922b4ef40d64901922a240496b891eab4f4b5c50155a5ab4a07040e289f4ab4b273c0e189daab470d34505559bab36281aad0c34f13b1567e1cf83a1146156761a88a58a8770054a1d559b85462812accc547027606ba3fac3c50fea455a3dad2e30f6a4842a78c1bf29e1565ea76911cab2b46043905593825e533ca005591a422440c992558f856e556aac6c64f05ca0672ac5c39b063e0a5aac4c5e50ec1453e2dc86d88d6f1adc36c8575229d1e7603e879d233555fe1b08367059155f632a957d0b215236034948d011d530e037815aa8ef55fca6141ef83de51da08bc0bd022e0672ac3c02302bd535600694d4ab0b06140dc5583801a002c071558183fa005c2bc82c8aaff007400b80e0aafb477401080e0aaf708e411b808b0be955e616882cf1d29533699e810b299a4d6aabbd0a5105d557e063935aa2ab557c8aa55758f2a1e6aab5c1172ad535be6b787069617090c58554598aa65162a10c3b7284150461db80bd2821095e1ec8256aaaf1874aab5573850a3f22ab8c39d05b155be30e90d4aadb0134137556b817e067aa66d363226151a6a6682d887074294a348382aad30e8438c55678b4a466aab2c3bb07ba558e88f9363282a47e49b05561809647e2aafc3a52a634294a9885230f09135626a8532aabb53f4a4a54578a52515aaadc24307461d2aaacc5392239555e3658714a98f18f4a165475856e0d24a3a546188aa4bd2a06c3d1298e455a166c3d904160f442a6940d28c20cea131d12f0e960b341315555a22e18148f54311a0d20c448375553875a035a9f7c3b927dd5546111826ea6d70adc1df951526d60c5a9b4c01f00324da2aa7c3b9073555360f88272a93317bca4c554b84de1814aa4c5b50c89195600f801901c1178e32a85e30d29551e00e801701c9551623d84ea9833178403a823a8d831b0426b82c897f730645fd8c0098330d541a58c18a9e30f44a78554384160f64a3c5541841654fe1ec9112a1df0f1487754df8796537c377813123dd54f6830870320dd0b1e38682c7073542fe85590a5217d54ee39c909caa730e74a8f527d87a649f2a6fc54529bd54c615b9530aa6f0e949924c4b83aa075c11c40c183de03041394bf598962fd432b8bee98971964625553582625472a99c3ab07f954c63728382aa5f)) (q (ReplayFast.packedGroup 6 0x17acb2ac9ad1a894b6638593e692d7022c11e808b18ba10dc6878399072607542d78d2112d617ac2f685d3053234f413f8faf2553195c5f3496b9a42343c38783990e1a0e4c2c892a9053234f413f8faf12d6195c2f98974a55352bc34e8d4492c70e641c9865104fe0a643728962a52f022c2f0823c9c2711bc2084c318dfe138c6b24c218cde319a212c44325b102161cb83930672022c295852f047a0cd421285bd0bd617b42e98501010a26b46c1408582c60e641c98299072e0ce47098085197a30849548cc698430c1c4228c210842196466a408587320e4c14c8085198e346418484f1084219646184085a3c60c1c3d7880b010a3354210827f199110863718bd8810b0c1c27884211862021432b84e51975384e1cc839305320e5c19c8d211a1e332c69e831309e24a5a65ec9ad0f5b354c21b8c6c884b07541cb83930672022c11e85af066a1c3c38696650b2208f4295852f0a020e5c1c983390f5a109465e8e1318d610dc6a84e1393260c1c1898cca997b316421b8d108f5b0e5c1c98339086217cc3d689ad1a3e14ac29785011b060c1c4c9c6e3132526b61c683930e160fdc39d47ad9a1e332c4228d42884b14ac2978501072e0e4c19c8991135a1bbc6a18d1d060a336219ac70d291d022e112822f01160cd43d68e1300860e341cb965d0b76138c27282fb03fe597427284e30b860e5c1c9833908620e641c684390dea13b465e96551a6e18442124cbd8e06346c65e808519ad59762e1839707260ce421a8ccd1a2234d438186f51a9e13b4042965189ce32ca709c335011608bcb2e84351c2534fe69f8d430e0635f269fc7011a7d4a5e13f8bd8a4af13940d04e139aa21c0469a4c179a8a1c046c147ad8f5a022a5eac439086a351a3d6c4310086485a212d27f04e90cd6117822504660e641c98d391a2a349c212833506060c1c6b387ad0bb20a646b1827f2cde349a3d6c70d09fa1bea19acd271a721c341c683930e161eb41fb8ce907ca35a439e8335220e359c3718503182d0cd66938d1507320e4c14c8d6304fe0cd23d6cd150ba2019c1c9839706762b542ec8d631a4e34e41c6839307ee33a41f287ac95ab1c343eec4fd0de11eb6385827f15aa19ec39d8d68884b08cc1128d15045e34e41c983970672334441e83050f5a1f746938d390e1a0e341c9870b07ee33a41f2929718360b2c365914f1ac90cd66938d39071a0e4c1fb8ce907ca2f52045c08b046659a4861822f1a72089468a8d27066a33442128fa6866b1c3c0318fb1060a3b1c2de82032cc6358a045d669233a430c117822507260e5c709808b06720cd4b288ccb24ae33641838fa6a4af019c3de91d91d8e09ec276925719a959462e2870f00c63ec492182051d8e34f46a1827b2ccd0cd61128397072608bc04583392cd2384c8ce83990e1a14ac66385c300ca48ec2168d1d09da1bec2ec82992ca232440dc80e68117170cb3490c301160cd49438425860610928c5c6ef23b11096b34919d071a476427693eb03410cd60458225045e59a4709919d085a13b4212966d066910961cc838d0a560e4c14c96511922039c31381a2866b089411796608117019c112822f2cea597c11996691c26462c42787c700861c3c1cc8393011609ec14c85d92cee0f9419a82b08117022cb3a838d07260fdcb3b80611922039c1f2935d14de1094536408bacea0e341c983f72cee0f94b3c89db011629a2b2fc225045e59d4033965eacf301ac0b2817519564fac282808eacef019c66f567580ce343a709d0c31c263432b39cd210e0234c2709cd211c2633243808d3109fa58c437a5669845e08cc3fc96691a4e34843818d2d09c6348c2cc841309ce00ec65756719a561a0c6925669909608bc112823307260e5c8c58d391a2a019cb3486db108a0c1c8f1833b19a21ebc0c3880b23b213b49f58cb71a720e341c983f719d20f940ba8af0acd308cc112822f1096462c68a85d100ce359cb3482050f5e202c8ec84ed2ce259b62ec966cace30e641c982992cdf34e41c6839307ee33a41f28a36acdb1c34378566b8aea1bc2b34c2331ace089468a870f04f609fc6b196678bb219e2b32c70f0e1a075420185bb0b21598e13d8678aca71c046a853d79ad61d8c6a5518b80861c3c0ea96532cc6170c8c5827b27ae5994688965f2482176419a56658e1a1ef43d7880b23b213b4b32870123423542b32c70310ae16649208b6f0e0219ec8b480291aba360c9f48d7ca7af170c3858d350b3249045b7867b1a6e4f9c6a2518b8b864f5c69a918b24814f5e38788572cca1764338867b2482352c9eb8d52accb1c0c42b87011aa200a46be859916de35749f48d82acc71c3c38681d5080616ec2c885d92cb95986687965f8e023472b2ed6572cb7350c2718d3f8dfa34fab2bc70309c61c046be565387320e4c14c85c32ca634f442b87031ad635d4b2b965989c63532b2bc59916de35649f48d7aaca7170c34287630bce164c2ca85972ca6592c6888d4b0f32354c9f48d46aca71a14387870d07260e5c20185910bbe594c033879904fe3b1c3d7880b23b213b437a8339089e138c0c3841d17ce356c2608516acab34ec9c28d36aca7138c68d4faf84fe3ebab28d19d2186217c3a38d18ac9f337c670885f191959366a4843718c5592e2cc85971a9d4f0e234859f278612eab24c5d1048a) (q (ReplayFast.packedGroup 6 0x1aee387870b0cf61a3c3458c6127c231922e7c08b010a020462d82030b8a173c63486fd18d631b421a870d0e1649043b1867b18ce1cec1b091068b9f457c0424081810a457c10185cf2186212c21e8085010241ec42387af246e016497c85c50e1e1c2cb2585e70cf61aec37e8c85248635b235dc2030b9e430c425843d0b8a179c33d8059010a020483d8863108e1ebc91b92f91016476427691a324ca1bd42ec835f27ae1aec64152658e1e1c2c0148c87248709b4a7151a38e1e19bc1838d78a0f710f402c85c522be34b437e907b060e34c2040c203087a173c861884b00b21714042966522be020483d8d2c8103021410185cf0f5e48dc861884b087a457c40591d909da016497c88470406490cb328203010a08c41af81ed23461bd42cb86fd0bbe2dbc01480811ab9490e57e924316de165c64286bb1ad9490e6ab86bb18f9307e2cc84432535173e101843d0b9d2bf67cc896380a20e641c689628b9f0214386870b15fa021410185cf24ca4a5c4299237183e016404282030b9e4994429923710964674763885f0b8a4a1c181924d04f6325c9559243199a01bc8ec84ed254a01ec0168cb2a557353438796671aa14a5eb2580591d8e17149438303249a09ec2f3867b252e1bf49558031262b58a48fb875ca5571c346a891071a994a5e0748d74a4cb171402c928706061c34691915f1a5a499437e8d3120f61bca932c59924c721348fbd1332535457e386870b15f9173e10180850b9e25ae4b596650b8a0164386870b20f62bf4696507b8e16165c37e85e71a6219ec2ec8d331a561ce48d385671a4925aeb3285c500b24a1c181884b10a6467491b896b1a5617646989251248633248fb8c93092641ec8af8d24a3ef46748ec84ed00de4a946708caf02e601fa4b5d1f712d634928fbc853246e016403d802b22bf4aec63b496b90a648dc02c896b00f600ac63b86bb1a52304e2ca91a692d70bac9328cae8b9f016410185c5010a3b1c2e78c131ab21a3c4b582ed05d635d465d8597005a219e2f388672c5125ae02c8ec710be327c2e29287060625ac6bc91cf25f201fc64186bb1ad64dec425919d23b204c466a806f22bd473e3ad919d24c647624b5c0591d8e1c3438586fd12d5457e02c86bb014235ac8ae937b01e2214c65d923724c9304e2e7820310be5994926827b0b8a016494380850e1a1c2c2ec8bf925f2304c8af88470dfa468c8e786bb229e32128e7c70d0e16453c6b651a38b761c3c38582ed03da35b464284850c99457e10180850b8a0164943885f0b9e59942ec924d04f62fe4609884b233a462a609c05925f20c0c6508d5d190e1a3c03d807f005a059465f82eb0d7600a49bd884b233a4764276813119b22ff6037915e97f31714386870b0eb648dc8ce885323b203a433d85e70dd2165c6be8afd85da453a2e7d6650406171402c8ec70b9e212c429923725f22bf42ec919d250e476495d86e9190d2bf695d8c828b9f0164763966500a2080c0428231108e173c2ec93871ad525ae8a78d74908f1a2c9bd45cfacca493413d85df01d219ec350869b26f635ca101c0850462022c0ea8d2718c634544b58afd1826173c20180512cca16f42ec8d67108a33445fe87af108e326c5fc820297fb01645fe45cf810a08c40458c631a9200c4609896b1a2a080c3d792372c51080e02c82031ace173c943918b197b20343b2962884071c3c38685d9220e19e4181827b0405304e57e896b010a08c40458c631a2a01646938d631d8e1ebc91b8c131a92307e01896289827345402c8d271ac63b1c3d78bfda46e4be495d8c7e95fb25ac04282310116318c68a80591a4e355457e8d631d8e1a1c3d79277246e094c03d8031005a352465b82eb1f312bf604282311aaa25ac68a8af30462022c5fe9665060e2bf46b34bfd8462022c6318d5503aa160c2ec8d67108a334457e805110f22fe6037802b005a31fc8fb8cb695fb318c6aa8d49006221e2579cd151a4e220464d496b810a08c4045964d08620214118808b18c60e342dd843b1aaa139493f81a492c74aec9c382748bdb1a0493b43f980fa05e467443078e1a1bc437984ed06063082042c085011608f2042c96312d6022c1c68393072e02142f585d50bda0cec1838afd135a0fe42838af295fb26b457e8c1f17b71b8c6c14afd8dca360a579d1a315e60d3c57e4ad597f2304c1a58bfc860f32f421d89ad00a20e641c683971abe1394271938b1c420bec13a8f98810b07542d7896312d60214387870d2cca0c1c2c8486f8a9a4c52183c393072e2f6c018843715aa0cec437839707260cec18391cf0be61b944c851cf935a347a183c30712eb1b8c610486f87320e4c6988d1d0ba221bc2f994af053235e413f8faf0cae25d2437c5f513220d444378d8304fe1a746bc4c21a39e47625edc70d17b61f746a84bdb9a22174495587af1016016c3718d53085a26b421d86a91a8d258e94b896b010a022c0ea8c630b5e2f6cb32896318bd2f6e62c85d100ce316c1cc8393072e17ac2ea85d3067631ac14c8c6723c60c1c13f87af17b6108440584ed0cae10ba4b1c70f0e1a16444b187dd18d5258e62d8c590e1e0e4c1cb86db060e0cecb34899112c617cc6105669886210cc63085f50d5231b2b31c17708495986015802d18dd597e2ec8c66acbb1c04635496b92d634d4b3292971a72) (ReplayFast.packedGroup 6 0x4a5c63151f7aca2332cb2b85cd27e2001404093e12522164c8fb92632cb947de04092910b260014b2d8cd1247647dc402565ba2be359404092910aea0bac0c78e2f2cb634543fc962f06e146d6665965127e246d4b2a565d8cf600142f351b5acba4fc433d91b50102594c8af852f2cce4a4427556678b32001404085750b6a38bc37e8c691ada346c94d912326f559769f891b50102594c8af85cd0a5e359463185a30d6a596c3fc84eb252215d42da8e2f1ac234540e887450c06358c35095a8acb7168c002929aa36b001429583932c6e33a42958393000a58dc8af91b49997332c9f88cd71ad1332eb2b96510cf6173400280812482212c429919d246e48ec3808ccb2ca63174939c05b24e5595e9f89655a7ae3522b28d2d92ca1594e0218455068159469f88d690db656a48af8c16abff35fc6a985cf19814a460269290abab11540c68092ab5335a4ac6c6fd1afd4fc62298c40a1f7237c30d88c4988302040028a0e83eb199c32c8c40816b09fc5bb4005886207d400280b510aa313c3b887ac989f313c21d84371a8d313e630843318bd02d600281f5086202041cc852b072643ecb3285d70ba617f405a8e210532189c27280e707320e4c14c92bb18c2319c62d8c59189e09fc66452bb887632d46898d591a4a339c01681730d651dc62b38770a1f70204002878121f613047d950fb83ea00143c087710f5904062e981008ee31c2c3b84781810214c424493cb090d1dc63548738816b020429880b51c6a1224352848c816b0e641c693f0800b43ec0fa8431010259346318e351c7a215421d82530596119c6aa92bb09ca31fc65b966119d205cc05a80050f021dc287dc1f529c610c487d8854a9c710f421a8c5ea1f7424c87d53e78d4e0ff287dc081071a0684092958c999b56944f28a71037e27fa591c439087a31820fac08103ea38f402195190726538c034852b00d606f40368431012a43ec5918ccca1f70e4c1cc8297086a349c64d8d1504fa064487d53b597aa4f9a664c49314793256343827f09222fc2591c39307320a5c6888c971a46339413e8b2297db02044b18e3483eb07d40408431012907d6a71839300d601b4040839703ea10d45f6834506724ed464a838d072e332466653b5871a0e5c6888cc9831a57fa64ac30514152fb61c6839703220634aff8d3483eb538c1c980690a5601ac0de806d01020e641cb852f052e07d49da85d50ba60d0c28095a9162a34ac6498d0d17da332258ac393072e0d0c29581bd162a331c66a8c8b04fa125c5bc4b15abaa324464a8b1519415756aea8d0f1a3a3464278830905022f62aeacbed1a7a35e458ac4f1162956a61498892a76b0e4c29581bd193633448ca8ce8a1f7334468a8393072e4ed469c41f587260e64a71806900da0a5c00d80810e1e1c340ea85910b5e07d469390fb2b35538e0218431010202422fcc6a50bf14f9e6a484331aa94f861c681a083ef02041cc838d03ee07f42da8274a7af1c0437e8d3522be353a955cd790dfa35d2952c4e3252f1bf463452439006082257ec1a919d10bd6b1b8ce8811734e469a8cb10d124952042cd351a921c0c6a74081810a022c9218c5f15fa02041138c630b86088c62e870d0e161c0c6348c6d229e0bd44d68c510cf64952932c5db0e1e124c33c8295189d490e040822701160214631822318ba59942ee965c95fb0204113808b010a318c111838d072e10d421c8c5f15fa318206dc4e52bfd02160408223044e022c1c68397010a036c21d964d1aaa2bf627184e505f62bf266bc38d072630c62b387df87ee1be227dc70f0bb619e433782951936124c6aa86a11ad1036e0408227010a1c3c38680db0b7a17342e48d671ac61bcc105867881b702041138223010a34e402d80db0b7216ec6b28d490dfe00c43ef40db8102089c11180851a72016c06d8d49006213ec6b286ff0fbf359c83d84ed271e20343b2807d09fa05c466844fb8062020411382231a721c3c386870b229e07b417a8cb702ee01f43ae91332c66103c6b084670c99036e0408227044634e4b3285dd1862359a042c081010a59942ee965701b5080e34786831a55036e04080852cca1774111965a810b10f42e1805b0102088c06d8d3504060214920420380623e9206dc2030102088c27d80db0fbe05c466b87011afa48e627e907a8fbf10f402d92390cf626b46bf40db80b602043ef82f501b610948d1c75d194b44cc60f40db82ee05c465280db0e0232fa3efc70d0e16453a27dc2031a9e13ec0bb965089f710f42e187df271e13b4040843d09f63334b29870d0bba0cdc37d44fb89da1c3491d84fb1aa1080e040822304061c0c69a42038102088c21e805b00623e94101507b8e1a13ea101c5c324821c0c042c67b2ca9020604582030102343462c80851a22110c2e191a3109a44cc83d51a38b321c2c5b792411a2619ec9f38d1ea0f70204101808b18b2021460f8d1098a71bf468d40858116020462c80851a1a080c423c5bb108e344c223927f279e31d4ad48d16908f457c68d8597087a016c5b78853246e01ec01684e51955173e21a93048103173c42590c3011602140408c5b0406457c63486fd18d6211c181832d245e314a423c70d220e3b3463345cf811602140408c5b0406171438585cf18be16ec35d915f18d2165c2f38c6d087231842b395d515f9)))) (q (q (ReplayFast.packedGroup 6 0x103c19e82ad000a3494345925488530cf4002867b085219ec207859f0c220cf401d82ad0f020014040870f07321c341c68d5508d22e3c499841108b61fe43fe804310b207ec129929f1ac6475413a8af31f3a3452207c33d055a1e04002870f0e16103c6ab85b50c8a19ec42b8d550853170c92a440f867a03f41568781000a020429784eb0b72457c20784290a0a140c5c78b95093e2e42214c005010210a425c86e31726143c5d5849f174912e63718b9c885316e400280810e1e1c2c21493cb0c8a193433d82530972359c6439173000e35e225cc70d252641ec3788d271a2a17643cc8d62885335849498028881f1c3c38585c324aa19ec34186451ae634ec6b587390e02140c25c8028867b0ab43c080050102239c19e803708d62e3c499840f0a0a143c3fc9133173a2e7c861884d0dc6173c3ef84290b8604f42538b9a8fbf1c3c386870b03aa16bc2c885d50bd2191401445cf800a2e0c5c684299ace41ec37a96311a290cf6473808108524c2c1568781000a1c34385833d0fbe173c3088469171e1034282850f22662e7442686e3170635a46b3873923421ab25c1c5c30d1249022e7c08126160cf43ef80050e1e173c94882eb0aea16d41728d6104a634a43478b6f109a213c89987c7082600048d38d6b249219e22e7c08126162d1c19e8b832796173a5c1cd3b0e0635825a3c0811ada4f2c64247df8b32168c6b2433d81024c2c0269519023e2e3419e87df18de4f2c2d18d6c867b0a4c2d78005010214ac1c983970a5e11647da8aad157e4b042808069067a2e4c0de8b83168e1bbc66c4c6f800a02043ef93cb18ca016c0189160971b16bc00280810e1e1c3438581d508d22e3c49985050a1e16445ce85d50bd21b8c39c8d8291cf0204214930b009a0ab41cb88e71aaa0a4c8ff951891cf10a415687811a4a239c6ab85c301024c2c6ad85a3009a001434585e7109a212c89990c3253631840c68c6e97170f945c68b8b0c460aca637c52b07260234034806d00d632640dd964f232a333a5fec0371c25239e040930b1ab61c3c38585b50c8a4a4469b88570e06355242bc6a31abd21263cc8d6a8fbf16bc002870f0e16313464080310c8a1a5c9cc8c828b9f31e4642870318fd10a61568cb50fbe1e0400280810a5e13ac2dc85cf085232da3efc08108d211ac65c93cb18dd173e5c78505173a4a4c3718cbe88531c3c38585c3085231bc09e867b0d12191465c44298b32001404093cb197232bc2348ebb10ad0fe618184ed27d50ab61fc82ad0b9e10a42e78cd689f70e341c987de88531c0c6a243f999964fc46b38d490b9e0014386852b07260e5c1fc85750de21bcc27684fd19a20ce42148c6308aa0bd2214c0651a720014018817100fa1d6c8ce842d0852172427d8d6287f3332c9f88d670b9e34e46a482ad000a0204387870d03aa32ac02683f90bba48e483d859123ba3344aea8c6302e224bc28688e687f334e4002808107260e5c68a83f918c61154b298cd1067248aa1fcc06700620c1c2ec8d631092326c5fe875b07f12ff6861919d107a3e9c8ec8cd1060613b40c18bfc99571b14583c52f09d50ab658393f10b9e3594385870d1996359c6558d61229e02049858d49000a349c65b803b0b3e104c3fe87c70ff246741c683971ad2159c96c86f90d4219ec1ef8d6326e61d1c63f8c9b248a094c156827b04fe524c68a4caba7d235a2583cb070b321654b258d4b27d2354a583c005010214ac1c98cab109a212c4299133246e2c1c6a7929b18d21154b29963719dd2c1e2e78ccb000a02040ea85b926162c1c6a88d3519662dc422a8c5f18a3016c0168c1f82ee01f25b8d19d21861c3c386892f0b2217742ec8d111a9a3e0c33387bc960f020498580050826307c01d8c5108aa2c1c2888b709957170c2e78005010214ac1c98cab2616179c33d92d91aa63514660803b082620043b291f118da1154b2991f7ac6e33d28f8c05b2cc546d6b1b8ce0995700148da45cf99964fc4002915f0b9e35946be85c32c9632ac42591b58bce19ec96c8d7e995732ec68d80670b861c348ce842d09da1bc42ec8d75272234b22e7cccb27e2173c6b38d51195631ac0188d8325b21a9c6988cc790c200a2655c005010214ac1c984552ca658dc67945cfa7e200140408cc71976173c68a8cab248632da655d1b51a91173e65d867b000a170c2e78d1123e2495465551f18b9e32ec68880812522063c2da8b711a2e3164686803110c132ee38685dd2711173e8af964b0cf6001404091f70d4247c49689391060e35342ba85cf252232ea968c0050102348c2e78caf24874a442ba8306a3e3170c8f851f7a2be14bc8fb84ea998f4fc4002870f0e1a4b648fb96510b8657fc37886f309da13f4181832b198e019cb2b91d90ce2203413d9242998f34446558cc7260a019496855ffa5b2177468f85d922be00149f892d923ee5944b2b83030dea13b4aff91d8acaf457c96c965b00ce0014b2b92512bff57fc402565babfe1ea2b2bc06722be592c2e192d9000a0824b2b85e7109a57fe89995feacaf196c6bd56519a9232dc8dad3050ff2430c8ce96510b7a17742ec8d151ac6019c8ec8f8309da46d437a56518e1a1bc437984ed0656476468a51f7800a020494882eb031e15d41b8832b060e347a8dac3030cce0822665d1b519964fc48af845523ee) (q (ReplayFast.packedGroup 6 0x599405d85dd0e1e100c38685bb23aa4aac13ac05b011a49bc8d38597168d043604280bb2cca17742eb8c63254a31aa05dc0852cca16ec05d810d18b61aec3438c630ba6319a086c0bb0cf602340429665000a0204086868f0d0e09d46b18d6b0566346213ac0852cca16f400280810ba6358468a93cb18fe00ac8e5840e821b016c05d867b011a0214b328081000a34a468693cb05ca31dc233802b021a349c101807b0eb6430cb1380e8821b343433d870b0ba634ac2488d3322d6155439c40bb810a599400280bb021a349c68685d31a5612447c188070fca177c25a410d800a0214b3280bb04ea023404085cf0ba617646b08d151ace4f2c08688788b9f016c04296650b7a00142e78d151a32124421588070fca4e8c2efc467089a21522e7c08d010a599404080050f3235ac6b182b3a79617541598d79005621e213ac3990726316c62c8c630ba60a64633849104fe2f942f48bf08177001405d827518b631643cc8c6684eb178404296650bbe0234040800500b609d42e7807b00560acc9e588491a51173e3ad962f239d0ace63b8799190509d604680811a2e34649e5926f18e902ee04296650bb202ec13a8d0d1a3a211c3808d0e84eb021402d96650bb2023400282b304ea34c43808d2126e225aa13ac00504ea58a2159c5e1010a16ec040802d021a4f2c0148cb90e024a4469d4275810a59942ec80811c6a094c002875b0ebe430c8ce87c71f4e1ef48ec82b304f60d3c3748bf91a85043604285bb010200acb30929110cd02ee04296650bb2020471e8c6b0e0231741769296811b021400296650d6202ec0468c630d1216542de810d18b221c42ec85e718d6173c425410d81761ac40468c630d1202040428611093616ec201870f0e1a47543568c6709222e9a046c10d0102021471a861107320e3413a808d2cca17642ed80050f86124c6488ca1108a1fec64547c3810a599408685d90bb6020471a861107320e3413a80bb00a2001404683930a561f0c22793f28f871f7c71987c28fbf0e4c29583970a5e06f42808343089e239a086c081010a38d43088399071a09d405d849b125e1ab404689311521023604080851c7a014420183970a5e075403480a123ce02348ae8145021a03ea05dc081010a38d43088399071a09d435896650b7a0144002852b07260e5c2f085d30baa175c427829910e2114474280bb01220254add87df00d6141c0de834311ce24c62498491193d239e61f8c1d29062d4a438cc5b18ce3164301849104fe4ac47c1486798fe321c3808c78909f1a3433f8d270ba634aa358c84f0d121ac4438484f810a1ac4620844d11ce349a358cc410a1e1ac23e1cce319e61c0467446b18cf60214b3288670bb2176c620844d0c22126c0408e3504a638f4002838d0e160e5c27184e505f61ac439e83df109e349c68a8d670566173c3e1484f810a213c4238d0c909f02040428e3504a600149bd884b109e430c3e382b312d524be344867f1ac5219e0428c410936113430886ad10ce239e346887181022862433c085188211346958d2700b6304a42bc7370a2d1f7ea1f87608f0301bc8f346eb8b8a1a3c433461388d22e3a2dacaad09d510a608581a0882701ac9e6440f80b246b4b1443418e1e479219ec70f07320e4c33780e90bb60a5a175c5db0cf10b96387870b2a910ab623589b4811727043438d28810b0ab43c0800501021c3c19e8d47011632cc98583411a92170cb25808518f64f2c6a586890bce212c427919d0f8e348c207929105d615d41728253055e09ec20984910cf23532209cf8324a23444029821c881f3394691838d07261c2c69a83f7171507de030849324a10216056834101020cf40458cb3261601340fb82eb01090d0619e82ad0f020014040870f0e1607542d7840f0826352c1a0864481170cf4040838d01fa022c6a593cb0349022e07e82ad067a351c00280810e1e1c340ea8611081e35242e185950d12179c425808b125e2e5c356842916e247546a885cf1a2110a629785b481170cf42078d490b8600141568d4708b610a42ba85b90c26354404583071a21022e6a78d4901fa3c64381808a8c270cf420796548853103c19e8d4908524f5c6a845cfa33a430c8c58fa688530cf42078d490b2a0ab46a3870f0e1a075421485910bba176468893c11a9910a6156840f067a35246a386890c220204386893b0d5a14148d0440f867a0ab43c0800501021c3c386870b03aa16bc2098341081e35442ea8591127e24cc30d893a8827351c387870d125e16442e98d4d09222e42207c1d501020014156833d0b5e0d049d286e50dc6308468843419a8e1c3c38685e91aa6164434e8d4d092224da19ec2ad0f020014040870f0e1a1c2c0ea833d0076103c2cf84290b5e0d042348b8f174624cc49884110b221fe42de85d30baa17a45d0867f0c2635e436e8744868310a42d7840f0b3e0cf401d82ad000a02042e7841322be1fe44008d37233a1d943758c61008611641a092c1199e48ec6ae46eb80b6307a2e7c0fd160d10a619e80fd0a5e10a42dac5b909d512e64389123170510a6207859f067a00ec1568781000a0204387870d0e16075421484b91aaa11a45d18933126210445d086130b221fe433f85bd2186358c3a291d50bb234546b386eb1f4d12e6214840f055a1e0404084b908d21a245d044b98b86) (ReplayFast.packedGroup 6 0x122434c904720c2343c2e185991292020c9e59215006237a411286791fb609ecb2249cda95e247c32885890b061a8434d867925c21ac446f88c9117e14dc29f89bd878a25764cd872c9293166401e9214923f1014201849b090e2524a57863d0c22126c48f88df12ba225485785370e320e9c456495d8ca242dc4534949893652bc48f86110c7a1a64aa9895d11be14dc4a4871892bb52bc34c95531106429432885410e5a0f1445f494987420e9c4a4495192a227344ae861f1379359e9a58d3d89ce4cf22fbc5830af6006c00984030bed264e37289929a7700141384d0f8806411c21a90608bef17dca1e4cefa9c65932086c30b021924064198835214a42bc85b890099cb00141cc838d04e13366acc90ad26dd2bce57984031e9210d47a94ccf91b6129c4644ccb8a6e0e848bd4cbf914e07044504cb9880632d66ef8435087a3752659c40508061a7c34b8486880310041f54cab893e156a650ce111069327e419855c932318e497049818a6e14d44de4911a01a4472479c99113022444a6788f2987f1ccc970863b28ca30fa645c57b0b1a17fc36c4c878dca00a2637c0051c7d05262a9814926ba5792620c2330bf530fe1dd802128292e7e20284030c7a2e7a60fc4a12579307631d93e4821b0f542bd801306c2082c1fb8e87071607fc14c82390d3a0432609c2a520212ff6869936e97f30eec36c4bab878a2eaa5f8c3bb03490bee1d482fa97db100c20386d709d52eae1ce952b2a3d2e9e1d090e8974b1c2c86f42fb857a0d7417d49b3874251b2330c2bd06ba0f4c19c4209893e45f20c1d0df072e0e3400282091366060c201840709d5060e0028d0b0726100c0c68183031e1eb46a28cf505a258dc286866093670bfc0c782f893131bc45ed42098806101c2758125041219842828ba3130119862c1858d0de22f6c4c44209800a342c0e784031aa6168c2c48583004a006c2c682d11a8a26cc2188505103a1bc43fc91531b06430c8ce85cd0d6a48ec3f18cdb02be0ca41818d1f00ce08247c1827b0cc219e46bd49b38e162e8c36589b29747100c00d8013011e1eb25d0c405080e35fc2994b9f818612325ced0a52201266e8b78556923f1014201934891f7247c47d81412776266a5a3c70b080a101c5a349b9a126191a4a8c9511372188c4ac49518c3618744a84b9b8e161cea5cac67b0be92e3e1ea91ae971b585c8a3477f8922180c3bf4b8384b64f7a5b8c25b2c912d1e2a8853293630f749ab477f8b921dfa4d5c25f1355246624b88c891ef23dc4d181bf123126ae23789508acb1c4439c40858aca021428789bf0b12160c4d88b470cde26ac32b8f56968f26fc4d88405080e2dc45a3853296e315445c140858aca2dc47ad8085137e101420385330aa2143c5c1c9ab1222124c2488f0496e3021443841218c06048225cc6e3005102162b289bf080602146728cf519ba339c25c8ced0922143c4d544b9807a1a7434c8ce9097233aa2b2c9bf0aca23025a3c9ab0b12160c5b845658b12160c25e84c3168e26e44da856516e319bc32b8cec968f1c4425e85890af6130c3228b470806188c30d895913820edc2b28399010a09c22b2c4c30b12160c337801b080a101c01085650a663db42a8849701c638b25a3cf6919d615924dfcb71137e10d42198b4719d126fe43889be8acb101420385650a6526fe4df893296e3100c67288711ea12d1e5a38431086e2e0c7ad8b711b592e2e862927496e315ec2c18f3f0bf617d49c08233045a1a7c7b48f251e623db42cf8b7097072d1c21b84310b0615ec2fd85f51cda1aa43518f571b463cd47aa8233045a167c0418f2916e300f403393972c852d1e21885830af6100c7a88f490d5217d23bfc06704fe1dfc7634af3880610cc21c8f4a937f100c2198f5092d7160c2bd85f492c70af41d8921e9277429473a493790da1a42499c84919ce21c47ad492f87ba06e2473c5830b1a1bc2438c56321bd219e1e283ea909f14fc29e89be9093159c2b08cf521bd036e24880da908f477407247df8b32110c98a479d8d0a49da192c5a10f39081e19282068c9315d42bf86488f8b01b43be474380ae1d0a25bd0c3233a12dc94347c380b600bc8e4475f8b36179a3a1c02f02e201f235dc2cb0db11ac61d688ea8bbf370c6df45cf874e187429b87188b4b0eb4a0944b588d64eba176c59f17f90b9612e85ec8567169416883e50f8a079213ac5a12c85043604b83f7075e1ce206dc433239a52f205dc59b16dd02362e8843b23a5020630291eb0c8900160028081010a38f41c6839701b5001604680852cca020471e82ed000a177405d91b117da021205dc0852cca00142eb808d010238d44b18d54800b02340429665010238d400283990726258c6928d13017635542e9844d1ab202d614c80b4817702ec0468081010a38d44b18d5d1c7a0bb437e8d5a817702040428e3d05da0214b3285d90baa02340408e35000a258c6928d5b1a2635546ac85972721023604280811c7a0e341cb808d089e138c272926705f5023608680852cca02ec2ee870f08061c342dd91d50bae0acc04682751af21c0469e4275811a02142718274811b02340408d611ac64f2c9378c7e8567020404285bb252238f4176810d0e1e100c38680bb23aa59942eb82b3011a02046b08d63196e33a49e581730e8631fa159c10d010a))) (q (ReplayFast.packedGroup 6 0x436487812121be4c4c086808b11aa15ec2c685ff080a060c61f84bf0db2145c2a98cbf03f624a4365893e830722b41d681a1021a44ac24185df030522b6989808b11aa22b4aa98cbe915b554c1d688ac880b0eb4989808b11aa1014aa98cbf115b23ac4564405875a0684086912b0906022c20284bf0e72177e2738724880b048486f85ff021a44ac2418919075a068407e84e70e4a4c4c009801b011e15ec0ff853b021a126c04588d50b06100c28b8553197e08ec11f855d06c220cc41a914711e6429485788fb0bbe101429b83a70e32096c78b84351e35246608685830af61aa49bf436386c6051c19f41fb802615ec0fd89231ee23c843538f3b04b63d92456c5830b1216342bd957d004a3db448c8e2c8fcf0f3c3f34405a4c2251a086c9310a2622b44878121021a101486f88e78116235465f8553199e009446d88c9119e195c4738950880b228404588d528ca32fc2a084050806237c1d6848721be068429b83a70c22154c07e8719119e220c44485ff0dc642943e888b70e560d5c36592c8821b043446d808b11aa243ca3284050806121c308812121be14ec4a64901892e389a2fbc0250922124c714410d8cf6022c46a8ccf121e19ec49880250b1215ec2028403090e191c2fb8f5712024cf44ac808b0b06163408686f31eb214144c9495989ce4d2a4a9d13324f124c649888c092a31b8c83549319262254c4b589511971254e00d92f5260d254604588d5094612bc4e04931921e24c4460494d915a237c1d385370ea71d4c38c4931880a100c24383ad0116235400d81a125ea24c425188c89263100c65c86a311e9211e1b0930e855b187c827418381161ce20a4c59f26e5048629585830292048422987711262431c0c1412182920e341c9870b0b1215ec156890f08ce0524002838d0726006c009840312a2048421888468243119c0028025080604846a68d2319fa352433e825b12b212fc4a64121804a254c2cf80051ac63404693868124f2096c09049538b3e0014012801b0b86254c67c8d2b007a19f490a49538b3e1a2c4a49215000a00c401d8c5728c232a24a8c005004a100c6948d6b1a06352c6b086850b9200f42d384352429243e487912a92630e341c986a907f9243e00980210189211e677924b2c8e0fda156d3e70c8d0526385808b11aa009420284030292121c30882ad1ab2211c64c8497138a254c2a08537074e4f442ab4847855a05240128d590b92100c6a3800501061c2c2c4857b080a121c323867b08ce0e342c1858d0042211c47586a31aaa4ed44a442ad8e1616242bd8403080a05242438647004a0e641c6852b0726022c46a85830036163401088c909460ab446080e3108e06e4475829907ee1a8c717822908b50ab6012893082930094385808b11aa16242bd80130806008432680c5029235ac6a58d571902124415641498026008406280050e16100c0a4890f0106351c4d58c7c921f127c46246d5800a020c12d8d24829327144da862312a5022e01285890af6052439b87350ac6159c48786470daa254486f8d6b1aae1244045490f875605242b187350e6e16242bd890f21261912487d0df12170e6469d48f7804a41c42489086829316242bd83ad0342052447b890b13721912485c4e72c3d23de1d681a12256004c01088f70292236c00d802101ca507448088c91216241648288b292170094734490581a6229a480c6590cae25ba47bd09d018a139c48286d48293240486f85510ac2153c35883ad004a160c00d858d0d5e025c1fe830107a61bc48a38993003600840758025029240447f18e6720d609f466441498036008407589191ca239746c295b11c8d00962c48583295e052446a80250e6e2732478d10325ad009601290df13461c444788c8b030523c61c681a3000a0e64a57801300421a8434c82710daa0312012c90b1142052446a890b0ac615442a780250036056c47b89a30b06163437888f115e60212478c90f11e204bc3718f0e95e7052446a8551037e229a47bc14911aa15442a789a3121623dc04249bd87b606e24d1c14911aa52bc46f891f87761cc499481a09217052428888d4920b15840c1c183174124061c9838d07f9052648f8651134605242a088c5117e14d44de4149a62616242c18679295e05241eb891f00420eb4aa991190d320a3416dc3d70af60094009858d19ca091c138839b05b655fc0fe4149934615040a4891f295e19ec3288403197e3d6c7a48ce7187e0eb434e898112022bcc7a982130b320ef41e883cf07960fdc48296451216091c1038f28920326044808556934f0d8c74349a3923e2676462849f119125f627382f691eb411c21b8de8829317fc328891f09360524a5786a11a1e1a6c4ce8213077a44da0a4cd0f123e52bc350869b133a126c328897d11ea269c2a082130ab60f44419890f214a20bc0a489a2934f1944a57891f09361a8434d8d0f2bd62676970898092fb343ca57869b0d42126c48f855d106a42bc4be92e1196525f64ce897d0a6a447497089a69a1f126c48f86511a1e36fcaf688f591ea23c26dfc3ad295e1a842c4858311d619e23fbc7f72a65343ea57869b0d424b842bd858d0db2101e2018407023613aa659c1c50936247c32889812bd523d647a85350a8226f24e6c6b10cf1247e48f8467295e19ec2c48583080a100c65989cd090e) (q (ReplayFast.packedGroup 6 0x9dc1c983970dca2e1c1a185d7103b48cc4064277826a35a419b8e091a3e1b947d387a922a2019409a8d69066e09dc406c3010f5909de00282771a1517de09a8d6909da02d45ed427789c613946bf9271198102d638685d50de1019603284ed016a347c83d8bda816b04d46b48065016a35ec2e984ed0e1a262205ac2770ca208041cc8393016a34ca13bc0130ca2080409a8d690e1e0e6438683931a660a6413f8faf12d2195ca4c8be680cb04d46b483370bee09dc6bd85c900ca203440186df1a3e019c7638d328dbf14ac29786de80cb47642168d1f00ca382466d4277802617dc09a8d69066e0014685870f0e1a14ac29785d304ee24b42c885930b5a354c33e880523b2347c36fce091976140233ed133103909de00282771a1517de09a8d69066e00146858b9304ef08ac11a8d1f18da47640178cbc826b0014685859b0bc20cdc38681351976347c13b8c6d0bee10d421c8d531abe4e146998d730d1619f488383031f4e1ea48a888430d571394660467d800a342c6998d7304b60e641c682711a3e0e4c6bd82990d5609fc5da45f7866e04d465d8d1f000a342c2cd83070bb235ec9c88d3284ef0cdc09a8cbb1a3e170c0028d0b0a560e4c017843d060e15d42ec8d7b04ee4e3c27686f5065a47da13bc0051a161c3c385880510164544429883b0ebe094c33d867d0c8e35ca09ac13518da10f46c182771a3e17dc18189748bef10f40028d0b005e170c2cd85f712ea1ba436f938f233e466a36fc2530bc256a421e80051a1600bc2e1859b039e1c2c37486df271e20144059151256e214c0f486190ebe0b2c6b9867b227917de38586e5184516d63728bc084ef34cc009843d0b86001468585e10e1a09dc3af95a90d0a1a2c6bd831d1ae509de21e80051a16016c0178fa4826b360c19b8191108a04d41148094826b347c033806b066e06442e180051a16166c3878399071a34cc42488631af617dc6a985b51abe5254644826f04ee4ebc09a869b08ce1e6c32491de9093178421a88491aa521166c180051a160e641c6852b07260e5c2978cdb0a0213c44278d1f0686211418984350872354c6af93851a6609c46b9825b1789213e19b822900da2e4c0498435008a354a424c4e32b51210e0028d0b00721c3438581e924e20b2c9068d7e8bef138cac645b5800a342c29583930d1e12d4644884327e633d219bc8a1002617dc0eb85b51a8a0014685870f07321c341c68397066e35a42eb85910b5616b42d495db1afe1eb46b98d3304e20b4412d8bb8866f35140028d0b0b6a31b4017843d0b360cdc66d87430eba454442781e8866f17dc19b8c168bef0c0c6a280051a1616d4636802f07260e5c68f833b06723e9c3d4915124ea35fc42784fd03d24a4c2cd8d688b6b35141cc852b07260e5c2978d330b6a01a4036806b19460a5c68f8cdb067209f418285f71b0614042788bd88b6b2124450852f114e1f7495f822d0b691f763868393072e0cec19c85d50fb9229e002870d071a1c2c1cb88a691432124002838d0e1a1c2c1cb88a1114f25f4a8948a1866a360c6a286ff1afd21c65bd834f16f921266a28849109f001468582d1059e35fc2738cc0909335a40028d0b0b3621242718d53007a10d40f487a322a62072424cd691a8a1c0c6bf45f7800a1c345b9948f23e505fe020806b02fe023a13bcd531ae6001468583990a620e346448277091a097cade40f581ea4b6c87045df86a633622c6c2592771160e2c18ebd1b3e05a473b45839cde36340b38d968af7101c55e83551571101e1ab835916f9000e97280032379022e01893a100f502160079226804b046490f40219cea429c767401b873a5842009c5ff002615ec2c683f117f2101a009c02111aa004c42489bf0b06163445088c11192142437888cf0dc6503447b88a710e22d1c012401380422354045801b002622fc45081bf114e154486f850f011e23040428567174500860458021117d100e4808f568043177c00d80212c36237c5d2884f119e154c46480e3080622dc1ce85f72c21213eb0d88df1756100c45b45df811657ba2c4c8312bd21cfa201c12517d90d8e1ce835307d502162018c4e804b0094042893319da12444e242db8bfe0dd20fdc5510ad10436063884e81170b6c04588d5129a231429a81fb0bbe236c08680250a82156c41990a5102a4844459913b018e46dc46442db85b62e940128905129a07ec2ef88db01162324264865711ce248c1b1891920d50b6e482894d0bbe16242bd864505b622cc46d90fb03f6022c01286590992418a16dc10d07560b6a4a6d093021924162ef88db021a022c46a80250036008466788c901c644ec45989050cb6396c2648947818644aa16dc2db1d0d24fe5ce883283070f4c0c149318a8248421b1c6db28360d8c4c94929879e58e2491c10d075600942c1892307aa091c87e89a708c1248e086858300362e3248cc5830b1a506c378490f9ca655cc80948fb87aa444a479c8ad1ca122ee8428fe704fe4052456cfc7050a4042427cf2d1e4d177e9898c3f011623540fd8541109e177c086830b173e2604456855a909f177c086830b0116235461f8cbf26ba2e7c427898103f6155c456c835215e237c88e88b68bbf30fc04588d503f615040868b9f130222ec202c99b24c107ee086808b11aa424c4ce418386ba491a090c3d12801) (ReplayFast.packedGroup 6 0x169c0f182530436318c22087c284370e641c6800504de094c68085a7007a1aec68a919b0f3646742198fab1f3a326a0f1c135031635246aa8433026a062c6a48d5504360194387870b03c619ec34386472216358a0f1c3930a5633a49f980051a0212d463f803d0b9a358c0f1833d08ce254c40f45cd8d3229fa19ec1e308ce4e8a0f1d2352732318a0c5c21b00ca00140c580831a8e169c19e8d5917aa078a19ecd47000a020c387870b0d320cf463084430c2e094c325955529d2119c13d8d5b24f21fe4861924d0b99185e2218699000a020c01e870f0e1644a441d84670f36020432290c304f616c49268d5b0b9b1bf4355433d8b9a1c3c385833d0afa445c322825308ce2f5489445cd800a0e64298838d0e161d420c5c21b00ca00141cc8531071a1c2c347818b087e185c2e68699135e0cf43a8c489273d0cf63a8833d0efb004c01f83970a5e0284909808e8ea301a419e45cd887e17343a8803f0a560e4c3be8cec8b9b17342df843f0d1e001409e8c73007e0014295839319ba1df69f991c32c6d17362df843f0d1e17323a8c0051a0a12d464146df8ea2319a30bc065026a086c0c5843f0e1e185c36f87512352319a3a8c00518ae16640f146df80ca086c0c5843f0b321a3c002862123321a6468292630ec5078e0f187628c2f1a3c002823b0c2e33dc97b8c588c2f10fc2cc868f000a0e641c98b970d320a645bb827f1a0a319c01e86ea83171a3c0028cfd0b36185c12c8c7b0dbe34440c58c5f088a00bc375418b9a22001467e859b071a00fc5ea9641192e01a4047818b03411b7e0028cfd0c2e096463d86df0d76317a36fc00519fa188634792f68c2f001467e868f0c2e4bdc62f461787320e34002861704de33f42cd868f0c42353435d93c11a211aee01f96468c430e641c6800504de00fc34c80e92c8e188233ec08f2b0a47ea310cd11000a33f42cd827b17aa591230bc68f0c2e317c5ea839907262f2c5b5869904523534688829904fe2ec230bc00519fa11140178bcb10761a648a88d4d109a16fc3af421b826a00141cc8531071a1c2c13884870436351c67e8d491a961a3c0e785a104b619f45e68bc716d6185c2368c7b0c4208ec62f8cbb005e354441d85c10dba1d42310c2290c4119f65ea8d488c4348d46889641192d086e09a821b0a62121c0028399071a09c433e86210b8217145ea86ab08d22f1c12d8d09197633da355cd5d1976344a33ec00507320e3413881351a02355412d846908662f1a310c531090e10d400285f7010611a453b45f78d16167c01e825b26d9086e0028d571a06358434785a7087e086c2e085c5005232ec68b45cd8b4e086e92081e38cfa213209ac01300ca001438783990e1a0e342958393026a075c2eb822b1c1232ec2c885fd275a48c42c985ad0d3a1aa413881e304361734b1b8ceb000a337412d8b6a8b9b01c42988487189e0e343be923503490cde12e8c72843700146928cf91a5634a46918d2d1a62073c01e860308d2171c19b41e38026019409a85d704564eb42fe86a90a621c3438781d70b2216b4243869d0436349469581e31a52348c24884691879086e09a85d7045601942fe83990d3a0e4c14e821b0dbe00141c693ad04e2566c304885684ef14c4243839707260d0c13b8d131a3a345c688825b08d21b945e142778b9a09dc0318313005235e412d85ec84ef335413b8cd28b9b2dcc5b4827f05c90d060028d0d1a4a34a467c8d2b1a62348c69681d10b96180c234803d066f1ad4b1187e2826b01940028399071a0e4c09a8771068217f433d869d0d460a6413885cd01aa17dc06d86211a22353419b827f16f1188635586211a26345c219849104b62f22355cd5905ca10cc5b5462180ce09fc93b8b7704b610cc6ab40db9a1a34946948d2b01b6348a2fbc191000a0e341c9839709ca138c3fd82ff06860dc206ac00507320e34138839305321c2c67c8d05010633dc6818d090b9212440e8827f0c062ecc5f986690dba188406a45cd800a0e641c6827107260a642e685f716ee2e443558b6a8683004c3b880050e1e0e64386838d072608d41a0867b0d3a1a8c2f585ef053209c42c885cd0bee26a44a589690d57199c1728d2a8bef313c27292ba8b9b318462c8c5b18ce1dfc6324341846a1dc409a839907260d0414c85cd189e139495d8c6118b2316c64a8c668b9b0e641c98299000a07d46828c671a3235e46ac802f10f107d60fa92a917c90b960028d0504b635aa13bc27f04b62d9209ac771016a13b419a832d0606175409a82e50ba2019c7d387a90f5e4544405842f04ee0d8428186f884ef1dc49d685fd24661a740f18277066e10cc5c18d56866f351c2488d4c85cb344c21d843318b2344411a92b284ef0014041843319f9078e69184331a4904d629583932c6e308466f406580ca04d46b4833704ee175465d8d1f0ba2078c40e427780ca04d46b483370a5614bc6c185cd04ee1b7c2808d1f03c6203403392330ff6174c6368d7b0876357c9c18e211a6635cc1728c8883c7019c03281351ad20cdc0028d0b046a31b43d68d33005e10ec2d684e51abe49fc6608c8904b2078c3cd90c3040a3b1c13d93b31af5078e0028d0b0e1a1c2c93881e30d7635fa13bcd8300ca04d46b4833704ee336c2fb822b046a347c63687ad177a1aaa2fbc337026a35a403285f71b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de2213c30718c606446938c9b060e318c0028d0107320e341c980950452345414b827d084e01aca4a8c7f04de4eaa213cc9b0a560e4c66881bd15fa27ba183cd27000a340401792d90ace19ec35386f91ac20f7c12d85a12c79062663f92231ac1061609a80050312061403a823b087a283a174c0592c550616032807f084e06241748307030a31ac68e8d790322122c033879c830b019403f8185084e062418384350e1a182437986f50aea13f41cc8393053214ac0dc92d90ace19ec35386f907be17340c8867d0d42019c8e08ec704361eac93f8ae9291a352c9f68c968d430e3492b8d108cfb0e3492b8d4c8c13019403f842703120c1c1c692d90ace19ec35386f907be18241b080950b9b3164633833d23810c1e35092d885d306142e686db084e01fc032852b0a5e0ba496c856703220c1a245c52b0a5e4b642b383078d4e145c10d850100d65252174c43500ca01fc213818905d2179437e92d90ace1a8437c83df238259646ba42e9886a34442718c52830b109c0c4807f00ca00141cc838d0a560e4c174848b060e33dc66f963700d60614a4a826f18ea0964512448b98b20c1e37186e518410ba600282e918b2315c635859b060e4e44b2f42e9800a0ba433e848b0b3616642ca8cfd270a340a33ec0050e1a14ac1c98cf719be58dc0358185065a52548838c75258a3462245c00509160c1c9c885d91a09122e2958393060e4e442c285d919da58dc9f9806b030a1df40478c83001a55d48c442e9800a1c3c1cc8531071a14ac1c9870b1a3a342467980670b3658dc431806b030a35e4a4a808f0d42442c137804529ca131a0c4c4271976122c0c48c6b0b9a32ec635800518ae14ac1c98c552c6e4fcc19482e918ce4b14626867d0dbe488c62f467d800a0e641c68271067a16d20c4c43d002606241c9852b2c6e01cc9f981d7071a504a0c4c06500fe32ec33e84ed19e613c42b38cc30312145a33ec06500fe32ec00292d919ba33cc33d85c10ebe494c9c745cda54a538a245c22924cd109e03f8065084e343424585cd18b5185e0c280948b9b14bc295822900da4b3429887c52281122e65d8d310b82080c96c856719c219ec21e852b072658dc3af81891096145c8ce84ed271d109e101842718b64b6433d92f6884f080c2e2870b084e159c39c86a11a56064428b84ed00ce10d469184e309ca34b465792710f36430c8ce87bd0cce10ba213c427071a14ac1c98ce127e601a4a4a81a2884f14ac1c981852369080e0028cf880ff001403f86170406166c67c42038406019403f8427026a122c2e686171a1a19f4429923700b20014b158cf88cfb1714b3885e68407080c03f8c5a8407185c2e68065026a01fc213848b0cfa00146868d2519f234ac64982030b360a1402f92068cfb0e4c29591b500d206140478d0d1a4a34ac022803f1a464f1c63b4617826a01fc69345cd80fe04d40c5448b8316349c0028cf91a1a1714692870d09163e9c61090c309da212c8d0875f1a621a2437e8d2909ba34b2245c70d0606441c3728d30884f01fc09a84270a560e4c670848b03164fca245c52b07260ba40c583292c6d109e09a807f084d11b6ad787ec884f062c6938d251a5612445c8800519f2166c11491a700b6316a0c5cd270872349203fc18b00fe488c9b242e5800a33746768ce9258a31c203fc18b00fe011435584272c8e0b92213c0450a560e4cac2808e85cb185c09a818b00fe0b940f1839907261d84213827b05320a5c32880c708da0cdc12d8d611a2e166c347964488db3c145974427826a062c03f82e50d56185c02281e308da1aec33e88811a2a1a3c0308493084d11b63b085310b9a122c10d8bc719d6339c2368c708d771d8464d8c91193232742cd868f04b6019c9038b2f00422f22355c61700fe0e64295839300da01ac0349637037a0a5c8668c8c8cfb35546ab8d130b361a2cb204617826a062c03f81e307320e4c30b806d00d219f414b86ab04fa287466483368d571aac64d4617826a062c03f8045000a185c114924a8d5710e464c467d9a2a10e46894617808a02422e6c52b072619f2172c04503c600146808005010610e4681859516de212c8ce81f7191e01a4172821b0142591c3ca8cf685cb01a40028d03010614c44a5877d091631cc2368bc680ff062c0f1813500ca001403f82e50c2e020c8bf8d011a06315c2228bcb0b2a2dbc5b586ad109608ec8ce81f70b9a323a30bc0050c2e2c8c2cd8b6b04761aac426884b22a2467441d8001005e31848d3925124ca319a355c0bb1aae1a2c310c5c30ebd185e6aa8d6118c6168421d87c285cb01fc0f1870f0e1616cc91186470c9a1a641728d5518c631fc9378d6285cb004c172867b000a1c34591894b16d62f24315823b0b7a083c3af8bb1109a199c8a8930919050b96002861680ff078c002870f0e1601fc2d992230c8e19ec34c82e50c2f020c62b8c7324de3412172c25918fe4bdc626407f800a0cdc19e807f1a0618846b0407f80260cf410d804b000a096c3468d01088a16545b785c300b621844258853234e109c016923705ca124c654807f191e02842e6823b19ee24b425b8b091989173638785db052a19e219ec00518ae096c63243378daa355a10dc00504360cdc681421b84b6096464041e3800a0e641c6826f2446242a0c5c135000a062c6808d551a92) (ReplayFast.packedGroup 6 0x24f2453c1d703b2312c34b82989143097c12e8f1290f30eec8794871870e0ce2431c3d310af0eb4879484f894241d2424c845265e29fa422c4af09462a42421c20b22c5207e3728a62903b58ec5138a2f0c3628c2406c9e7094e27823fdc5550ff64c0c58947fb894e12b458647dd93f6127c4fc47c59536127c54847c3853a539c24547ad800a0e64485826f0d320cf23d5c3d726591e769de81aa8c87190ca16479587ba4822307c24f0c1d1e2636b944f29ed1dfe0978fba8efb188c37c477987ba1aaa317c39d0c5d1dc615188848ea70e9c311818a8e8f0eb40d187470341067605e956d03391d460dd94a306811d1eb1a862b28391be61d091b907d91b7e1dd90f48dab190ca1546d182fa1e241f546bb8aa22082355c5512412004c0dc46a1837e336233ec3c527f5193636583552c3118b6017805927924a1a179c07105e502ce12e80b28c57028402380128c5306ec1c381a28c2715441dd81a103464d8c90481b90142004a18ec31d0c0a1b3c326460990be474407645df837e177a2fcc5a90bf1181e30380a508c9004e0098b088b4b004c2d245eb802651622e6c0132bcd170600995ce8b6b004ca26459180265652088c013022113ee00994d8828b004c0a2449d80265332245c013226109e60098278884f004ca2a43418026504a19ec01320cd0cde009938c863b004c18e4335802618b2183c01327c5054e0098152823b004c08e42f5802618a2175c0130c550b9600986d0859f004c89f424980260922159c01323a909de0099180826b004c2c840278026009a06ac441297902d621c922d03ed01fe0268e4080cb019403f80b501aa04d466b8005072e0e3459185e1276a138c1c9823907ee1fec37c83391a7e086e28186f4831b14dc2a093fb0ab20ddcae9418b8a6e15043a9413581aa02d42f0807f000a08e450740d584ee086c13b818b00fe02d42f08005071a14ac1c9839700da03540c6818705ee58dc1598cdd19c6329c17282cf23fa04d206ac06d04ee062c03f80b50bc214ac1c980d52c6e0acca4a82e585ca3382159c18b05650356159923901aa4d9401f91c281ab0354295839327e659cc676868505ea00143af82ea85eb14ac1c993f3109646743a38c8c85d733ec3808d0884ef019403f80b5071a0e4c13b8c310bc24ed41c6839307ee1be4022806d0a22023a159c70f05d509de05a8b2300ca159c03f84fa8317019403f80b5071a0e4c0c5827718622c8a13bc18b043702d42f0807f000a08fc03289ad0cf60e341c983f70df22e242888abf06b233ec97b8c5c8317019403f80b5000a0e341c9839700da335c0c583f70df24bd417b851100da00141cc870d071a0254047820f041600fc3798ad504de33ec6a18d2118f209642da418b802617849da804500da26b40eb870f0e1a0e341c983f70df2062c14a86ad0b661644288820f0125062e10d83930bc24ed4271818b135a19ec0028399053a1a6421c8d370106356c19b82b2843710e467341358a560e4c9f98c0319da125c64640d58b8216fc6bc40b5826a01fc03280050e1e0e64298870d071a1c2c05a80d52a261dc44d686a304e20cd417a8277060e086c2728487067a020c69b82d11ab50cf619e8341088234d41688d4e86831c2c5cc8b6b0d96096c6b6433d800a33f468184410c250c1e0028399071a09c45bf8b6708760cda17ac2f518b60c1c692433580265704a4c430788762dfa13bc00518ba315c19e93a918d10356002838d072e035205ac13500fe00141c68397016a035645382f8816b004c032807f026a0c1c1c9838d07ee1c3c298870d0e1602d4035877117361cf435180d5090e109c19a85910bde09da19ac38d00d617ac13bcaad03410356009818700d61c3c38685ad0ff64afc2f585030fba561c2c840b5802614ac1c981b90e161c34032807f060e0e341fb870f17361cf406a85ad008a4afc28185110fba02d42f5859112f223bc4c3890712f606fca4140b597361a7405a839907260a643ee809300d22c544388d2081ab019403f80d50e161c34a898b0681b70d34a7840d587260e341fb8b9b060e13940c487dd066a004c1cc83930d3a0a6435187710a62121c002838d04e219ec385870d2a261c3c21383410b2217ac06a827701b50d0634e877107320e4c14c8005071a1a8c138867b0b2617bc1a0827701a9109e0028399071a09c44bf89831286261424e8336860f0e4c1c683f7000a0e64298870d0e160b2ca89821b09ca1dc45cd86a304e2121cafc92f504350bd60028d2119f20b44696421b800a086c67d8d0705a632a210dd1ab05a20b5465841858b5206120f1c005043633e463b825f1a510626036822d155906163518646826b01fc03293e1026a00140c28239031a0104036808e830b04d40028d011a7214ac1c981851a92062417a8b7f059e078c65b42f5830a35240c48135000a0e342958393072e0bdc0f1d2f105e906160028d39071a0e5c0f196050309078e0028d0105a20b3c6b284e9196d06261c68393081230c49da4135800a340469c838d072e08fc09a82f91aca0b445bf8cef030b349c0028d0103c62d9c12d8259031104d6002823f1a72349c1c68393026a33a41fb83e5171104d62718cee80ff019409a807f030a0c1c6318d27084e064403480051a020254a4a808f045231fc00680451a2a09646a485d100ce)) (q (ReplayFast.packedGroup 6 0x47c48748a783ae23f217cc61105f20f1445383eb0a3215243f690af2ad2270a453c27b03ae07641e283eb0fd61fb485290af0e5a194414c83dd1192244c1f0c5392ad10be6308827b068a0f8446788b7112a42bc17c893d1192229a467c549122e0f744538934916f0d140eb81d90e5a4a0432886db0532233c1ee834f12110be60ed81d50e2a55a4362853905f222da47ec8fd26dd23de9e28281216d0e0e372838291bf00d48c7919a915b043446f48639c5209fc711467191b21c2c2c585850b1e21e449c886307aa22e445886710cb222b446987350de636c2456c8f7114a21e42a683d511621c2c43188b91262226c3c9908d115a227a49cc8bd11b224e445288790776250c1f8889e928706fc1ac93bb11720f644588675854e19d485c4939917a21e446c858b0b0a163c1ee83db116222e433882a70cb21bcc3729010925752cc1f8836e924f1cfc9704925868e0adcab849238c76578a490c3b91839242e1ea890a91bf388c714827f1c4906060c088de91ef1c2c47b491b914a234c0e188bc9233075c008801903aa130c047869f0475243e1aa834f12f124360ec81db19da0e6a05ac4930169210e1af8842823f076c0ea811e920f1f0ca1f48ff837e517247ec7eb2156429443e411f823e0bda479c3a106aa2ff488e48c1a25a583a450c8a111823802472c89f038a234a368c3eb0fde1d540eb81d50da2306438448c5921a259c010899e9177150c8c2487da78a53ac85b4857a15e4cd23eac5430a6e15623e9c6a304751f3614282811f891cbe2a0872c8a471c1443e83ee86db16142be81d7002200640ea808f0bea08ea18bc9192015095627e851683c70fac43e870682b322f445582a911b103862c781e307a61614379831701c20f541eb83bd03ae0064011825506ce0da40ac836d11fa153449288e50dca04b476d827d04fe4c621b6c8fd11ca1b940968ee284ab07540f1838701c2076c12a431781c2078c1e9838703b60754495836704ab049417b40e183c60f4c12a892b01c2078c12a83d507ae249447e8921124e06542a683a710ad09560f183d311720384388825503c60f541e985850afa163c37986d9062e257c1a586e5206e0fcc84443178afa163c0708711062e1b6412a81e30b1e0f4c2c286f303ae1b9484488bb07e61a74625431781c21c4412a81e307aa0f4c2c585850afa163c33886f30db2162c2be87110c8e0c5c4a089730c3a321a18bc1d70dca22ea133c5372c05038612a81e307aa0f4c1eb83bd0032008c07088ff123a241c484890304860adc1d188fd06da0564470834904ce1b9418b87cd28d10c5e85287d30f060c5c29188c484cf0f5c1e9890906920adc1de85850b1e1bcc3728d2f1e7a3b8c3c1816704cd0db61b685850afa075c0ea890e81c3078c1e988b90b1e078c1e985850de606542a6891b07aa006400f83d701c20ef41ef81d7116a22ac372834b056e556c44a87d521821cbc18c83170ca204dcaeb88f29237078c1ea88b0921f4becabd48b38cce034c98d48ad838246123f3c651121e0a0413f8e4885130adc3f342558d8a078c1e983d7077a0e1c2c2857d03ae0754480961f04aa250c47f894512aa1b94930889712421f5c39094750e660fccabd88e884ab1b1448081e3070e1c94480858f03c60f4c2c286f30c221b149a583d707a60f54362961f11660ef42c585850e660fcc8f4854104aa265c4bc890912c20a9490883a3032a090c131889484ab15040ea86e524c222643df82890696350412a428983ae257c4c68243054a22b414442558dca0e8c1a593231fda09547ca48b3923626544b888b31315241626d86ec916f1b2c4c148b3874606542a6885784864c8a0f1c011003e215c385838d0a6222dc49183fd0e72019445981e3129e0312459c5ff10ae1c2c482898f0afa163c36c88b7071a0ff449187390cf624e403283f7068a14c429795c50d4e461c24284eb1166063c282836111f2271ca9a8998920b215c2ff857d0b1e1c2c36c88b7071a0ff449187390cf624e436583f7120a14dc1d380650a82252436583a700ca14c44a686231306253e25f9434929b1b2c385871911064294459878506c225e24a4c1d703b2184434c87190532220c4af90a50a0a52044c3493980ca10c4385858b03ae07546838d1b1a5a096412d8c851ada57140c28467090a35946a785c5129124162be858f0e161b642c2890512720d8437989950dca35f2491c857071a0ff445b85ff0afa215c38585310b161cdc0328647129a248c2b39434929b15f42c7870b0db224046b648b78bfe15f42c788570e161b642c588b71a5a35fc4a687370c8e255c6b6868d0ace356a4a6c5ff0afa163c42b870b0db222dc490895b1afe01944a189550e7214dc2a085f3223a312c4418361214a1e144a2494b86ce312a499c92312b6255c30d894e925b1cb433f855a9247248c4e5861f1375248e311861d136d246648c825f04ba3e2248cce0b04b63832485c1d903b60eac1cd490593161b2c4e4490191ba1b2c45a48f787ae0ebc87948ef82ea361a473ce75212a221246fc5510032007c96381b907ba039246dc3b7018923562c5857d21260edc32295e2919f075c0ed917685b31b1416c43e78e960f9a464c91d07ba25da462c27f0e5d230612d8e0290f31c2c43c48bf8dfe3d1a45bc9430d96256a459c9270d96) (q (ReplayFast.packedGroup 6 0x10ec21b8f591e9e388470381611ed63b1c3d4915109c6432c7b74205806a10c404f85d100ce09cc7a7803d0b4e10cc7ac83011e8a08143d49151231209d49ef92751c0e00a41298f6f0d4a120c32490c6840b08141228fb104f638ac761806910a2485a139c09f006a10c402292170602138c2728ec31e8a3dbc73e803901de05ac3d04035813e07741748dab006a3d6422b83f91e9e4e14710802904e6228451243f9813e0ba46d580351eb2115c3fe83f91e8a08d430b42e9813e1744033802f05d23d6425b8e07038e103c2d0866904f600a49518f6a85d300bc04f85d100ce1e647b582e90ba61d743ad9151218609d4102920f005112de017809f1c423d3c2d384b70eb61e6c3fc8e1904ea466c93c8e2b0052094c2338624896f174403390c31d8e08147b5827b2765027e0338f5f0b361f9425b8dab005e1bac0e3809f1eb112de7af87e50ba200d47ac84b726123c443d1868b22a613a23f2cf5f0ba207741008431087a10e421a8dab1eb23d3c25b804524964c24034879b1c56430c12244b79ebe07741008e07013e10c421e84351b563d3c01f8481249653f41db9256813f381c2cd85d100ce33c43f28dab005e220486193d9249a38ac13d80a101ca01bc76184b7013e01f2440c02f0eb601ea3f2c59b0ba212d43fc884b0bce1a2c274c029270a2a847a744b5a1863e7442f8e2a806b17444408e2b006a3d7c2cd8b6f0fca212c7ce8e06806b22047158069006a381c01f8f9d0f361fe48c88f4f08a2488c5928029046a168413a825b1e8a00e40f28e7d05a213a47b740358f323dac2e8806703ba02b425a82591e9e114449e80350f36430c102827b254609cc5e5869d1ee500d601a85d304ea432c0148f6f0d2e431a49ec5d10fca3d7c2e984b51e9e16b45ca47e58d1e3c421fcc7e50ba2019c76887a9100a4a1c1fc91d88ffb0c04761820124423d123f2ced51cf919a617491d111c9189635291f926c6192a258c7031e89103623486830b7e10fc2cc840d0922180c3fc87fd10ba21643f286690c4a12c41e7853727f5167e22684591e9e36ac234859f0062016c9bb49398a6e1b2c43b911c926b0eec3924925883a11d623a84db0a65003e007800b02bd248e253855c919b0e74466429f85460a7a2efc39d0bbd245e2a0928480ff001403f4913871e546a487c05925f124361a49534921700149614909800a3e6a481c0051c81239602c8ec688270104209461390f2184a0c4c459031107de21c81f683d70b540f541af8a9a06ba213c391084d23860028f788c0f11f430342638746098a46cc34b1ae12356a519450919f0f64ac548cd868e4daa461c3a316150a7e1e0829e8b9b0ecc2e648b9838656aa458c3a32aad229e154956e8cef0d3c33b4889879e4cda0e3c035038d0f261e49474884f0e64213486387a644d23f3c2570fd51c4e1dd943925c119562ae8645a4be20ca200c11b28410f8e29b8a1a85f3091ca6342798802156208fc8ab023e076e17c8670823f09e408f88ab0c8a0edc008802303b6195445841db9162450c0d080fd03b622f42be858f0db2578c30888dd116a24041f1871307b222e20edc7d12bc6075c00881d90046076c45e889f037e22941ee855121b20a643d6869b0ad11f4647288bc87c70f8c38a88890fa22492389c011004643cc3d68d7e8cab23ac1ea87ad1215191646a88aa84f309e445542f98772248a13cc27904f6162c2c281d70032007c072867905f109e613c86450caa22a40eb8011003207541db90932bc6248c46186110d46237429c95690476220c852873d2496520428488cc8cab09e445e464591b222f213cc3ab2bc609bc31d863d0c2209ec0eb827911ba230c45c85390c8a554c32a88a505f21f9c34b90b7112a22a4857894b12021c4a322c73711a6498444a90af0bfe447445a427987a60fdc1b088a884df19c446a411f915609e408f83ab2bc609bc31d867085f31f9c734827d1fc909be1d595e303b2075413780c30bfe22c417c83d30b1615f4453864485f3162c2be86450c22075c17c897712be25b44b083a50a721c6444190ab214a218c7989553120654b4a7c48638e6e49844b842f983ae229c1eb865505f21a64086886285f33cc413e8e2c823f22ac17c8279115622f44708387077a2424308863b0c7a075c008801903aa237446188a9074214e438c88cf111e1d641f58345046e023c1aa811f1169238630889090c7a23841db88a691c3076c0ec88f912da23841db839a921322c446cc2a711b123e6385954e91c301941e288cf91ba22a41d085390be61c64625888f068a50c2453d0f303ae337c67a827f0d32243217cc3b72bc509e6455858b0b0a075c0ec801903aa09e447d890b07562e3c672826f0cde479c34c955284f322f445582f904f20d6444f42798b1616142be81d703b2163c0ed81d5119e0edcaf1826f01861914453829904f21a6467a48a7919e0edcaf181d903aa09bc061861107b20f7447088a7074223e49dd899891c3238448e8913121226cc29c94530fd9233e0ea83b9183a19c217cc2f9115522de454836511710be60ec81d5076e578c13780c305f20e841ce88b7124224f44c788c986d6047a45bc58b0afa22da17cc1d903aa0edc13780c32bc6162c2be82f9116f19c432242f983b207541db826f0186578c49082f9034e4da41ec88a7068a) (ReplayFast.packedGroup 6 0x3cf402b8e2b00aa20043b280ec80ab001c6d5805500fe39f42eb80011e9e114c9188f6f086e4c1202bc09b000e36ac0008f4f00fe39f401d807103923dac21b805b00f21d7489993051ede015c014832502923c8c70380491205015e2d580550bae4ec202ac0071b563d6404f8f59000e015c7a28dab00fe39f40008f4f0882026479185af013638ac02a89d1032624249d28049092619ec2b68e0680af001c6d58e091d86015c0008f4f0882026c03f8e7d007601e43ae9133260a3dbc0538e072a1e0242053c00102663d3a04dc0071b5601fc73e817702d23d147048ec2800f01fc73e85d711c23c8c0538e07000e38ac0598f3d1c56381c7ac80011e9e11ac04d85a704b2237a059c4570bf200a412f80011e9e11bc01d93790ee61e8c91881eb1edd001e0538e0700023d3c4708f230b4e175c03f8e7d03923cf47b580071eb2115c2fc802908de1ffc42d91530441001e12c80011e9e1a1c00340a780da029c22b92cc814f3d644708f2300fe39f42eb80a708b248c47b740a780023d3c2198ed280ff01fc0c48daa80ff029c7ac80011e9e00c4220807f1d86015c0598f2305264c2c7a28f6f02e2168c03c875d22661044234846b00524f7470340b3814e3d6403f8ec300ae00047a784410062175c03d875d2266035401493ad1ee501fe039807f1e4600047a780a71eb21104018805b00f63b443ae40a79f661aa47b9409f83923dac0008f4f006211049cc409195423c8a046c233006b0814791402d9d8618ac715400189ca0002001c2051e5d000679e80031e4600b422780011c5601a40288091011a3d7c01684e31ede000c791822f096100ce07281b1014d00b66d580331e5e02347af8e7d005a10f401a8f590f321bac7b585970b2a3dbc01484dd1ee500d60468f5f1cfa00b40018f23006a331a019c08d1ebe39f40168cc700063c8c0008e2b011a3d7c0198f6b03920a542ed860504463d149e987031ee613747b7403580a24e1a019c08d1ebe000c79180511cfa00cc9c38f58806700b4222939880070004715808d1ebe39f401c8003013e00a4019884d22a24c2441d8e0704a6012c24291f8806736ac01a8f2f1ebe10f402d803311c61a147038f6b01420bca04fcdab1ebe00e4345827522a22134019c43d0c41000e01a8f2f1ebe01140019151109a00cc014868b0b8605843af8f45086208a4a2f40338b364e145b78f5880074c2441d82751c0e094c0148485246900060468f5f00023c8c2cd8003006636ac2258f5903ee494c5b74033800610c40008f23006a3cbc0468f5f1cfa00e402a8e1911c6027c3ae92371c0e00a48a888530b66121441d927104a63dbc18e8f6b0b7e1a143af400380023c8c01a8f2f011a3d7c73e8039000609ec1408f6b006600a4059809f1b5502ce0468f5f1f2205847a2409f811a3d7c0008f230d164bda019c0011e4600d4797808d1ebe39f401c800305023dac2ed827b0b3616cc9118e0701364c2412c88df0f46119c91b841d0016011410e91471b5608fc7b383291d85000e0198dab00aa000c01492231c0e10f44714033808a027c0198e06813f166c04d858d04b2237c3458467230600a2019d2230052000e345827504b64eda000c08d1ebe39f42dd8003000200cc0168e071b56027c797885f0f5e202c0fb8f59089649fa04fc5bb00a2089403693cb18de00a42ed8f6b092e4fb4b1f88650862202c92840038b7601440468f5f000636ac04f822500da31bc2ed80611ed6125cb1f843124a20c8c4038e0715d24f2c9f68028813f000c6d585bb011a3d7c797885f0f521ebc3b6880b03ee3d64225938510aa49fc01484671c0e026c0594003811a3d7c73e809f02ee05a47a28ec30006420c79740038652088c0398219256a09ec2de85db087a000c24b8f6a813f027c21880ed0eb646743048f2f10c21ec40fb80291ed64e547ac409f81da1d6c8ce885510c207dc014847f1eb1023679e808d1c5639f404f8f591c4211247038033020e3cbc122885507f23c8a122c1071e5e3884703809b089216b4233847f005202cc3b5877310ba1e8c9f68f6b0202089c0f38f22820f388470384490ba200d479193cf10aa00a4233825d0edd027e79e85ad020e174c226809f048a3cbc01a8c411e4509162d6840e813f39f40468e2b0926113408385d31b5600b421d93a71e5e12dc7a2824518a2027c4ee875d0ad6064c8a882e8896f08ac91942e980e638244858f451f6e3c8a083c44d011a38ac24981070b5a0ba4207c22d1f410ba671584931b5610ec53c41079c563cf47b58281053628f204fc43b27b5023673e82e900de01a40388ec31b563cbc1028f231e7a00b4077816900a6002c0468f45046248cca8c85d305963dac083923f1d8d0236016808d013e3d62174c5ad1cfa0ba4791890b1e5e113479e840f046608c46d58f45005a09143598f6b1cda3dca04fc2450d66027a207c2e91e46014422688551e7a242c79780671eee546412984b71ed6103c7ac938b0bda00a225bc5d32465103e79e8f2f1ed6103c88983dd0bfa18f48f38f7c881f09fc2488b7887f3096401c92bf1b56016c9be822b1e8a09148cb42e9840a3cbc95f8dab26fa08ac7a2824509c639f46d58f6f00b62ada139c0ef0f4109160bb84e51cf9081601a8f3c82c3138c3818f6e813f05847b5403580ce027c01a82051b56)))) (q (q (ReplayFast.packedGroup 6 0x4ce11d850f2495041e454808d014e17cc032810721e5043645480a701aa04042a8801103b2008c00f8387021a2464483410d8afa02ec2c788a9014e0ecc36c83b701aa04042a881d7002200640ea8569021a066c287808f04761a8c4558901062d04362be858f07661b64080819f00f204342969544821b15442b4838d03ae004400c81d50a66143c26d808f0fa6121a083c3db01c1040696980ea81db075c00c81d5047208dc2f992f481d715440eb81d5037204240c3823681ab22a405385510b0a15f40eb81d501aa55ec0c081a1070e042206ac8a9014e02ec046826f0aa21cec2be858b0c8e15a48078933097a0db205dc0a7115202340eb80110032075443c83bb0ce20f6c84680bb125608e407582368177035433840a79152029c046891b1152029c288808d017503862ff836e817722f444f81bf1149029e454808d0b1615f4053826f0ce2191c39d81d51ed23cfc792825b023d029e454808d003202ec43c911f211a17fc07080ed18960dbc1ec91fb0176076c45485ff011a027c84680e101da312c1b7887907b20354462933d126a1b1407e858b0b0a19e405340ed91524234008801901d717cc04740e18bfe423499e80fd011a027c1dd887903b6075c00c81d5003e08dc11d836f07b2035449a87230d8a1a7446280eb014d03561dd81db003e18e414640a781aa029c4a0839f06b21b42053c1d7014e3c9a06ac1d711da23a41518f26817717fc454808d0176075c4d2891d131e0e741aa95390a9a23f43f590ef12ee42ac328810d278902ee454857d0b1e1b64480808d0b16075479d8f711e42047c12d8253074e3d9438a8185111e027c62587592b7e22f2046c57d01c2076c2c7826f01760d9c36c8253023e02344809016811b15f42c786d901c20fcc04689011a5902ee07083ab2bc6075c0ea94a681671ba400040a78546047a04fc3c51179026615182430782026204dc93b0fd5026673a86672175024612194ba811b0edc879407f8dc6000203ecd9524b501e6008801f00c3068446d819e80b3004400c8023003e13049a2405787662322021c355174d00ee29b86f8806f0f7447c403583e24f92016c6e31ade455a003c23d008608e2001c333065e0e6a000c0031ebe00047a784351e7a001c6d580011e9e00b4429923724e500b60168f2f00063d7c0008f4f0ec63dac2ed80370052181401a867b00760a54339403b80063d7c0008f4f000e36ac0188e2b2346386201ac0031ebe00047a78599006900de0018f5f00023d3c2cc868b006b170c2f3402d80063d7c0038dab00023d3c01887de800f001c02b8f3d006a00b4797403580063d7c2e18f3d000e000c7af80350d1e015a01ac0011e9e000c7af80350b324ab201ac0031ebe00047a78037007600f47038e7d1e46089498593cb1ede00a42588cf304d6087c7b58007006a015e22a8f58806b000c7af8001081a3d3a003c0071b5600047a780031ebe329479e884d100a1d740008f4f000e36ac0018f5f0b32016c2e18b6f085a10947ac84ed02ca00d428b400780023d3c0018f5f0b32001c797806d0b863cf402b8059100a21345b787631eb23dac96681c91ee638ac2b38061085a13b495c851680b300047a780071e5e01b402b8aad1cfa00ec00185711ebd015e0038f2f1e7a000c7af85c300023d3c1128f230bee00a41148f450e063dbc7b98ed1109a02ec9f48f5880ab0b0c9994007800e00a40018f5f00023d3c2cc8f3d27223dac0168f590d36132c01ac5671ee500b60018f5f0b8a00047a7859916de1a3c425813d096a381a003c0011e9e000c7af85c50b32001c2f3884d22660bb4703884b096a3cf2003c0031ebe1a2c79e4003800e3cbc01a800300aa00b46d580011e9e16bc021845900b239f402b819107fe024c2fd8f6f00d2174c9828e2b1d123daa02bc02d1b563ed476184590006015400380571e5d01660168dab1f6a3b0c22c800300aa001c797829300af3d1419f922a8007000c02ac02d1b56001c0468f2e800701540168dab00063c8c02185af086200047a784331eb20404a2f8f6b1c56125c003802d1b563cbc7a28fb51d860c1419f8b8480ab001c7978035005a36ac21882350322001c79780011e9e16bc0218fb50bf6024c76185d300d23cf42198f6b1c563d643009383005100b60008f4f086e00b47a280071e5e01540018f230b5e08c479e88e51ed6174c8d291730bf61a7c014859f1eb101560038f2f006a1ebc91b87a92266001c797802d1e8a00047a78293046239f49828f6f2a1e243c703402d800e3cbc02c80011e9e00c402a802d0f521ebc899923700fa05dc73e84e7251a3dba02ac001086e3d3a016c0071e5e01640008f4f00624dd40038f2f00b200047a78031237600b2019c06f006651da016c0071e5e1ef413d8f83005a00a49519496805b0004b198f4e8007000c003c0011e9e001c1168dab086e015473e80011e9e001c1138f230b4e08b46d5803104563d1479e81d700b6071c703802d0eba44cc8a8927904ea4f7c02b84670052094c7ac928b27323daa016c0011e9e00c470c87430059015e0008f4f000e089c79185a71e7a08b46d5805b038e381c018827527be00a41298483251618947b593d51c5501560008f4f000e08b46d5822b1e8a089c7918fbf0f4648dc21b8c50800f026c0038dab00023d3c03f8e7d0076) (q (ReplayFast.packedGroup 6 0x4f6515818314a20e9c2a6813d14de28541aa83a911fa082c530413d94a2077454a85370279060e0c181d3952e0aa409b8a6e830715340c18a6f142a0ea453081cb857a0d7c166418383a62a5429b8182822b2a6401d81cb14a20e9408a8a970582091c1ea90bf11064c944a38a84822b2a640e58a51074a045453783ed14c2036c1fdd14313c5045608a81dd1529072e2a6813714de0ea40e543edaa8628521d4c3a106d31e1484a9514866f091c1ec90db28f2511417bcce5042e0402160ca6f013a0d1c0e5ca152a86298201dc54d07a200ec52881cb14de0e741f687eb214a1cb432890ab278a031c8e28a6126a228520e5c03b03961ac43998a9705821cd40f98a948583294451583a3057f0f547218a61028228520f9c3d50a9a091c32190bf150a20cca0c41cb875a00ec5288a99074a072c54a81dd152e07cc51588b1110628548528141238a29820f9c3d5048e51e47438ce11c86081c53041dd8e6e1ac20e5c03b153214dc528813d83ae447453090af092d045629b83d50a9a091c17c90bf150a20cc6558a8c807715341e883b300762a5486789e3022a2a6438593bb14c20f6415e90db25320e6c5158241049a072c537940506b20e7c3f587ed2a5e43bc3ce90a5225e031c32881270e561b6c87c8217042a04f404f81110c220bfc0ee950683971cd41fd4115a19e278c2a683d1026e29bca6283a101b61fac3f68a612156429485783d9057a53e4395872d024e1b6c3288343042a43fc08a8455150a4b5c515824728220cf201dc03b153204dc0e585552969072e01d8a990e160ecc1e880d914de072c1f794d3069e28ac86d8a6083970ecc2a683d10fd642ac85293c50e5a4984063865114c24d4415e90ff024a088a06cc73301b100ee0e58a97026e29bc01d94c4839714dc13d854d07a2232c33d818314de332c37c94bf298a16743f590ab214a4f14395872d0d6a171c24a81ca83a70ea439b80d981b22b9a0c1c3d126be3eec9fd818314c104dea7780d986d20d7406c89e2813b0aa45158247142a09ecaa18a61013a2944873854d0232030c4f18a8501b646141d090ab153220cc0e99419152904661db81ed27ca091c0f990e702320dac17e82f7071e0afc16085b128f20cdc19e409d8a9a0f0c0ca839d056e43bc9b7879d0ca6195c3f5813721561e0c04e93c483a740bc54b8675147e2854aa180d9a776298204ec09d01b21dec0e9449794a21fb4a9c8a6f09170eb41e983f706c228520c1c6db024e060a242c35d29dd0fce1eb855307e64bba0dec55301d606f222bc7e72c39115605c80bf004d113e2d585a9126911362a984cf036e06ec31480eb07261f22225c243003d11266508558885b1b4c85a4425a5a64d5a208c0ad22550f26372830787921f5c183440f899e141436b94f7024a43fc91184ea881b181c49a43ff91260dba1fcc55325de0f5c88f933d07e700440dc42098a7e08221f3c62722550db62a9832486830f7408681b4866b14dc460911c86671b1418bc6e3062d0ca6046819e864b0eb41eb8160864704cc9f5431d84861d2218dc7351acd0c5e1ab8704860f225ca0743058a9e1cdc260856885eb019429942f3876e424405b81a1017a0612059c30301650bb630886c512690bae3f5953885d30c6418d837904fa0fa2172c29303710b3e1cf83e885270edc8488011034102ce37a80b28503128440b42778c2224d2139c3a126dd09be308943484d714e430d86f884bb226c92d4245874251ac37f936e847b0ea48eb4227862618b2112c6c50e11088ea7b86d72895087e1e28243073e0f9a10ec24707120b0c13890f10092009a10cd0ab214a23da102c3bb2ac507de34a8891216d07ae1a7835106962b920edc551026606e20ecc39f2c29075e29b8e3724c107561ec8361268103d607a85328393199c10941c7877657820d8c027016e068a0c7c38f21ed00ee3f988190fd642941e285410a6e24b401d418990d221ac85290af29710046008862a830b00443bc418180221aaa0b0c0110ea105660088746802700440094153802216920a4c0110bd5051600885cc827b00442e0413580221642088c011022104ce00884fa823f00440a2411d80221272086c0110915041e00883408203004419a40ed80220c1a075c01102a50356008811c8177004417a40a780220baa04fc01105c9023600882ce80f3004413b4063802204d2013c011004d0166031928280af15bc3904023807209ca00cc5370a7e128c48840118032155405d80a71152023400880230fa2518a011c57d0176163c45480570db2008c0538019002222d446e890106aa14dc5d38feb077e22da011c8a9011a22f200fc3cf2179004604688bd011a047c129801103b2008cae388dd013e0f742a087c30ca21cb444a90af04ce17fc480401981aa234c05388a9011a006400f826f02b1007e2a880590986130403c806505b9006645480a7011a047c1298159003203ac1c381a1031e03b200cc8a9011a029c08f825303ae00440ec801903aa007c080935d0a120194047823706de16d41ee95c711790406454808d014e15442b4811f04a605640eb801103b2006401181d5020217842f9869d011e08dc2ff834506de0f6c3e195c712ce26841e7802c820322a40eb80110032075409940d5814e22a40eb80110032075446980d5020204340d080ed020e) (ReplayFast.packedGroup 6 0xcc435f86f68b2f0f7412383b7022e10a41a0810d023e52ac0dd42eba1560baa2c8d47d112d163e2bc8fac8b1b0e1c3134117876e045a2c5c74d0fc5161629b855b225a4b5a210c6e5084115f62a490ee8ae31c348b2456f83da426a2b6c6e5185115ae0638127258d152e1db840089f7179438344eb87aa0eac12392891d0d13a639d856889bb159c7a844b78766100225ac63d0186516a258c247076e0f74a0f944501da0a7406f80dd028912be08692ae893b02fc194449781be041a1f7c3ad022650440d8810d26422e3a1f4d12b21ea044c05c813306810e0e1ab893883a70c2c9af8c26823b0d34a2040438d96010a01dc1d3211a0fbc53785ff14a20e740e9811d0076278c0df835313fa184c1de83db07ba298451f82b7123e2a5c15383e907061faa245c5392c31074e54c81d30a2204720e9c3ef14de17fc52886cb03a62984372829391b21e1428c864c83a704741f78a6f13c600ec0df89fd06b20f142a883db241206e41498a2b08020e2c0e98a3f151a15242458a8525ae220c8528a1526221cb2245c03b07de29bc4f181bf13fa04741ed92090aa206e40a5835929460a4c51581d3147e037422a832883a70fbc53783a10546074a200c1a30342011c1fdc3db03b6028490443efa62604741f78a990e6a4cb41e98a6102b227f44f1815d025a1bd498b43ef823a05644fe854d0bfe2944365848b14c21e14197c6e511b107ce99e8011223d047654a803b03e628fc1978a6f038607144fe89e307ba0fbc54c870b267a4d8c1dd811d267e042c0868341023e09349b0839b05c602c49a589350d3244321f7c03b038a278c1e285410a6e17fc528911d03ae220c53090a525021cb450a86db0ca20d949a143ed82020872197ca95065e2a642ff8a5103ae122c530432f952a07cc51f85ff262629441ea803b26c60eb488c834513c607044fe8a15108e29841e582b724c21b9444b87d70632049c089834083e72a542a0803b079e07cc53781c3038a27f44f1832f153214dc1d083ed1456090c15190cf14a20fbc53082b7068e22145d392b902361fb4056912f195a0b5413043efa6b6031c9aa8a8c87db00ec0e283fa86d3199c24f8eb483a722140e987ea865f00ec0e2908d13c507ce54a854103e62a5c4988895113642bc40c832f153214dc2e78a2b21260da4542432f952a07cc54b8931113620642a0832f1456424c542853506d312b42ab432f952a447c056933d01fa07cc54b8931112a1f3c1d685410bfe29441d187b50c221c9450a86c5108e437453041f3952a0cbc5159093150a14d4a568a990bfe07cc528432f8a82090c2ff8a5107460cbc54c913507ae0f4c4fe8a61032a4c8a197c53703e707cc88e42ef85de025a170d10324c107ce44181d3a14a39d4546417b8a96196c0698ecf0f22213a07bc541093e117476780d30cce3f7a06cc4af291100ee01d8549151900ee01d89fd01b22a5407b87ab14de184c1ed83dd14c228fc0bd8a97030a0a9c908839d113a29443ac933f2116278a0bdc03b13fa036454a80f70c260f7451f87ab14de40bc0bd8a2a830b0f141539097242105ee15f8a8c81ef2a6401d89fd01b22a540ac8a6f074205ec4f180f714560edc84881a1017a02dc0c28181147e0f6c530834d21de199c54640f782f6278c01d89fd01b22a540ac8a6f0aa22a3415f8a3f07ba1e5441080dd01ed05ee01d89fd01b22a540ac8a6f02f62a6207bc03b13fa036454a814514a2056453783c515320d8c3f690af06524b5c54280bf03b603da0bdcfa901ef0ea453040d983e603640bd81d301ee28aa166c3592be503de5378a970aaa2a3409e853527de2a12039c32f01ee01ca0e9c17b14de036454b81d30fe620644918a8c83a70e7ca8a81d314c105ee06c8a9703e600ec4fe8a8d094e4c1c07e9363077617fc989811314a2278c1ab855d106620dc85287871cea05ec51f8201824e0d0206cc1f30776080453782cd0c762a3406c8535150a1004a1180c313c629448788359073a28fc08cc66721dd036654681f3007627f4166863b126a080453780d9147e0f74490824711f2190c1708a8514a2046465542cd83e608045378a2b073e0eec54682bf147e0b3429a8a850c7e18e4a6494f70d9e294407696110c1e126c2518079296229ea166c03b13fa07cc1008a6f14562a3415f8a3f07ba0f141cf82cd150a127caf5865104090b360f9820114de00ec4fe82cd267a042c88f9363068202e408f42cd93c60b061ac8278857f0f141cf8e750546425a100c03b2a4a27f20f9c1f3153103660c180d883e714dc2ff844914a1074e01d89fd0552534c1f783c106b20d5451f8a1513c64fd4528407380e6057a0c1c49f0cce57aa09ec4a70cae57aa09bc55b023320fc3ac9538822b129c89c40d9a1262a1201dc03b147e0084546409d868a37ca01dc03b022a027452880d914560e8c15f809d14a2036451583a32a1629bc50a811914c20d1c47e82010dca233208cc20b06aa23f206cc09d14a2036454b82c107aa07cc9968a9481b329441dd902f0c762484a568a95126a43c402485b903fa29bca9c95430fd649b4530409d813a28ac0e9809d14560eec2a680d914de0e7c50a81cb06d2298204ec70b21b604dc5308a6f2bd22a5c04e834d142a04644f1411580762a6408a8a2b074e060c528813d057f2a5c15482bf14dd))) (q (ReplayFast.packedGroup 6 0x1ce43858e8706c2233c0638a1913d642a450940f781ee055c01983d5048e0eac2aa87390e163a1c1cd811306e103de163803382ae4c4c0ab8033295a03cc31585c5061603dc3a885372c1a134c372802114bd18ae0ab8033295a03cc3a485410c56156441a90af0ebe1d8c0108a93266a293a315c5370c551d8e522933514651d7e4f8875da66a280a3a8ca0313d24eec533474d940e199c509474986da055a36cc3cb0db11d1e52f8667146917162e281568e87281c509802113d51cb632b8a3c806700cc07990931432281c50886b38a6a1aca36cc3cf146903de4f78a3527762752055c0ab0db224a454880f7151102ae500892913dd00ce849803301ce02aa36cca4313de48f451e439990aa505c13840ab81e61554264864d1c4e3cd4074840310123d5a019d35d02ae0f5c1d583f70db2055c1eb8553075603cc2aa8367037200cc055839901d6132432680a919ce14ca1ccd4d50db100ce2a9815707ae06e4a0d86d9072a0eac1cc80328113022420cc41908b51c5629f9074885f17442174713a4c22bda384c3ab0fed0fb610a83ed073507f60fe869904e10c7e89d8b8f063e1c221b8c3d5048e0eac1b882c9221a23eca7f9550858f081c2aa93630e710ace123820d006a078416382b28e130f5412388f90cde19b439c466f87aa091c1d59299073619bc34c8ce487db0b1410b83ec8df3195c56c46f787ae506c9ae837107ed0c262bc910e829f0c245eb4055829e01520b8c1711b111bae12383ab2192449a36cd2ef02ad0fd62ba83f48da33fe4360905b0d0a418a360c6810d164172055c52f0d820e6a013c02703c202aa367c5370a6a2faa359c4ad125116962aa85a48d57129c52a41378a8204da34ec9f7094627ea34aca4b0946293a33cd35d13b119c62a095b2806f091c01b466987b2196e1b781611e8d194e02291828c9b1934253849f1511193654884ad1505191e51b86439d9e29b2320ca93093e2a2a31fd5a113b518f61ac959c8c4301bc8a245c38a861e2a290c16106de3d020f5c60b015211920b0c52103d60582290c1eb06b20d54571416195e20d5c5fb415782ae103ca088521212603cc2aa847302c215042e18535149a2a0c4fc9539073a006c1aa87eb21de1254a8b45c3878a50248b8863d107e19443ac863f0b8604f433386212a823e4c490953914a918fea9c8a4e8c7b1b9433e45c3aa72291a290c50701e60edc8498157081e29242aa84730d8a18f44fa83d114d614d48b8865126be29644ed83570a420dd4aa085c28c7b133c53585350a82154c1f889db06ae15649af883714b21d540aa87050db61402316c3c510661e9c41f462b940629140108a9284973a044ef4227876e0e6c12582470cf106360f0909082af141c2aa873d2126570c1db80f304a618ac2ff8113034242440c681e109ce13940ab8f711ea23b142d188bf0dc21bf41ba8f61042208c411a8f311e4a089c6d6462bab864d7c52c961b14cd063633e8a75031a2922312c3d10cfa27d2310d5391465185e1e283628c1f0f141e796068b7b02dc2de418d8d9606322dec0bd01d507be12383b703dd078605b81e085870b0c47c4521876e06847a3873f0e7a139c226c63b126905869ae855321260edc2679411089a05849b381a100260e4c299850108ca161c2bf86f288e74d2c49a863b0e7d0bde047921700d206da103c55307ba06ec0dc814d0219067625389fa81e706741db90930a42091c8a195a507aa427474385fb08e6150c0e082070c0215944f4870b267a447c9b188f901e60b9c0d8833d264219445c790b7018e22644f08757109d081e23981c1033a450c84985fb0a6a1484ad28e8707aa091c1db94ad0bfe27a42fc81d7223a27644418571214a42dc32888fb05ee081a239c19d2286424c2fd85350a42569474383d5048e0edc2de8601095a11cc385933d223e4d8c47c80f305ce06c42a0833d2642155c3288b8f1066031c40a884f13f511ce23986098bfe27c22dec19d2286424c2fd85352b4a52b42ff85410bf2181424f89fa8acb15542b241178e72269c71d83d5022e091c99e911f11f2042c2de45eda21a0cf22e7c9f103ae27ca290c5ff033a17b430490930bf6173c29084ad0c0328040e089e68a43067484985fb0a6a15043008a01133624c2239c53514062804302911d0c361484445881108e602b4848460993de07044ea45cf833a17b484985fb0b9e127c30089fa8b9f06742e78541295a17b42fc90930bf614d430086059222280a300c1c10bed17ee4ef81c113f117e64eb81c113e117de2f389e08bdb4c4c2e745eb8aaa12b43e2432f865e49822f3c3cd01a60da22edce751521173e1db819d0b9b0fc4ad245c3946e0f3453680d30b850f1e24f8a6c833b154c1db83c707ba091c0dd81b901ba067407543c7878e154c1eb81b9029a4bbc1eb94a3076e039400681b08b8b154c1eb83e6878f10941e381c513aa11341e0909313be031c1b489e0878f11340638a3726ba29641e390930b851136a08844c8b8728dc535836914d900961db80248b831b948f792608b7f128c53645bd867a02c688680b08b731cc44c845b3842a43e22c5c3dd0c25065e0cb82b9043d0d0e161834283c302f401341df83be07842c545b18e7e1c4a2d2c4c90b3f1cfc7ad459d8c8218c4031459b87b24bf22ccc739226d10162a084048663) (q (ReplayFast.packedGroup 6 0x1012367c009038219c401546c18a82280c4f687dd22f919c6423935d0ce22c9a357c9d902f6274a353cacb163223c438946718a6a14fc302c49f07d912a62a0899b0e4d10462568a4285f712a4540418b879e563a004c009147600ac004818b2b860fe420889f884cf15042ac95dd106a42bc13393350d8a293409282fa8317181400489f9079e45c4333935d03151816004841180422a0a0c5d35f1849045e5498117074e062a004c4110ce2181424f80090ea62fca208c02b0ce21814004836d093e10443a98b5e8823127c2088b19277630b44238ba88823090c1d392d70c46220c44582190f6e104413246718c0a19be24f80331451181600480330c0a190e3538a448c2f28848be8a668c0b0024019855d1066429473a8541145245f454945998aaa16622e1c6f915bd09f613e87cd1c9a09fc72245c1959a4b5c59042b38c36187c59b40d18e664d2c2739306815f17a435740098012127c01583af0a6a02ac3ee864d147a0f3415991710e661b1c3a640ab895a127c29a952526ba4d7c615400980560ebc276803301564b841fc8611015e14d42a0855b106642ac4f78a1d032a00249e240af8a6a15042ad8833214a39d415986c70e85002629a85410ab620d44078833214a42ac51e89d513de22bc22e863329f2503c06580d10dba1b9c05781290ed20022055c53500561ccc05583f90055168e32b8b3e84fb3fec7ec827d1cb5092625689e6804f092401344cd87961702111c3b5044511c624f871486d71a34360402586d60092048c2a50121045629f811488170f7c2bd423d87a608f20edc3db03b50eae1cf9098816713b405942e983821f52170c1c50c2d0b36019803a8507091c0d9427987b2210a110c5a3044109de1e1879c84c707043bf41ff80721e820e4c6c504ee098a0c1c033144d05f629b83a104f104ae1cf82c0805700ac095817d038a277a0bec02b150600cc0958605147500ae015849f025605f40e289e082fb14d4015849f025600cc51e81ff14520f041cf854122f105ee17092d682af29d43a98a22826f0f340ca946f025a0adc1a4878d0f1e502c3a587d7050501e603c89348257044401540ff82f62c02015c2e9030600ac07f83ab0d9e04ac09b83c302ae586c3378bb6826f2cf45a185410b0a055c594412b95c22a942a086710ab620d441f90af0eb2091207fc02b03060ba407f8535081e006c5e940ff825600ac07f83c30a86060c174855b107e1d641b1840f0b8a0e7c0ab8bac825700ac0c182e915ae14d409b840f159d03fe015818307560ba459e8aa50a6a0f142a0855b107e1d641b1840f167100ae0c182e90a822f740158be30b0a055c5d7402b83062b4c1d58b3b07a20ba42a08bdd0a6a156c41990ab035604a409588370f0e20d49fc82130b8e170c4b284ed0dba103c5e8835717be203c0ca853508ba032c32e8525099a1da43a787b301fe102c0be802b08e1060e0c183ab05d207243218749059a56d23a4c2cd0a6a103c00d8b44859b0b3410c8c9e8c870ba40e481830a82156c41f87591066190c1d582e9006656b41664643843250120e4c3ab05d2072429a8b4f004230da0e4c2e9039215042ad88332156190a09ac13500f21a6449a41c985d20eac2a0855b1066429473a8b50830707241d582e903061d2429a802116191d2617481c90756060c2a1855b107e1d642e788b901a6055c5654183955e14d40c18ab0813b02741f546f798364b5c5df46a7943a1a9c51d46eb95fe2c142c28ac68d4f15042c2466f873e1712315d2d7145117161ac961287570eac0ab85c514760ba45418605857e289a2e2c5c5147a0ba41d585c50a6a14fc655883f0eb20f144ea8605073e50a2302c1571439171629a815707560ba42e285410ab620fc3ac8a290b9f0f0415194d28b8b14d40c14581873e54521d5d35d075507265808ad315fe0ba429a83cf039112161a79261212a0da21e3c3a111cd0da61cf877085d356941e381c526ba154c4ea89d913c2277c1a783c10dca0da473a80c7112e22740db87d70eb2049c17444618eb24ffa1e3c3ab26ba0f1c0e08b5116762d3c29f853507db0f3c333895c878f2bfc5698b010bce2aaa141c28306290eae52c8a6b06e314d4202431f8dca2bc2164ca910cb228f2163c65918750ace52f95d1150507fe51e82a3145107f60fe81c514d629d4aec8a2283fb27a44e995d913bd045e5418623145104461e38a6a81e704445f8404d83fe01340248bf08067055c01980f3213903de12383ec81e7055c079932702ae03dc01980f3283638ec1ea82470756045c8d995830f5a0e6c16485790b0243f412381fd08c1045e0ab803301ee03cc71d83d5048e0eac89d866d0d3219bc8938271009243f408b40f381ee00cc17c815701ee1ccc01980f30aaa0acc163935d090a0f542a09583063e51e40a0821523ce1baa18fd5c313e21f7430242c7863e3a1a159c15701ee1cccae180330cf60f5412383ab01e60acc16394ef283e0d9ca22960901da456413888fb0d461a9c038949b0a0a577cae542c781e6055c01980f705661ccc06382c72b861d442e783d126710b1e1d586f703de081a159c3d5048e0eac89d8b8f0cd619b434c866f224e09c4159960929dd0ace123827100920acc08bd58129ad03de0ab803301ee155408b40f78bfe055c0198247075603cc2aa80f726ba) (ReplayFast.packedGroup 6 0x71c14680a301a2060c1eb92ff0c9a50ec00180bb0aae0a8441986512aed060e29a8009007600ac068911f075a0a3405180ad0e1628044f684ad0c3e1b9c44d887b0f72206c4f9823d030617e2133c73312b10936004803b0a6a00ac10282650e160eb4068824d07ae4c1c88f81c7051a1934a7e95f125fe028c05d84e702be000c49a82a10c92452a126c0090a6a00ec01582050a8215640688833214a20d41268a0084cb1c2c004803b295a4cf413383d70c9a02ec1238e8705ce0fba05dc5410a6a155c41990a5106a099403f80bb1485099e2a08535140212b42ab8833106a4294126c0bb13f5081610285ff04990996a408a3c849b002401d83ad04ca09348f0834504ce127c3208279149d099e2a08617108e286c29a8557106a42bc8be911d143d099640d890d112a287cad78a56849b002401d82d70a8214d41268556840b002401d82650582150429a8555040a099c2f585572a760c2a192c6ef07090c2e41990a510360c2c192426784ca002401d82c1040a150429a85550bd6155ca9d8833214a099c5228931153d099e41a90af106642941338a432a6e28ca192ca65126228d2102c5ff0a82002401d8535040a155c16bc49f0c821b8c1c18a4e840b20cc852881b040a12c41859481146908161eb911907de20d48578833214a0812160c5350056280c16085ff0bf10b0648689f307a644641a282798dc624e2132c0090a6a15042ac8835215e09e4132849f0c561902126c835215e20cc852824d25ae520450e4279801200ec13c85410a6a156441990a51036185c1d682c123c21b8c41780010ca20caca24829a85835204321427980120992133c9310bb5099601d80790a6a15042ac8835215e20cc85283d322320c2c371882f290200043288763065623ea126d48114890816a40876283070e8c3719157105e0d5c383837f0d0a099205dc45d2202442427783810a4902ae371838280ff14d430240798dea01fa015c3d104c5002601589df00f200ac0c1800906b200cc13381c510ce1fac852926114b900262aa80ab030607140048079223e249ca1b864d0b3d01e60c1802b04f1002600483d9030600cc015827907760a341268571040a19b433580bb00f109e60e2961b1515099e1cf839d081e2eea0fec1c50b89060e055802b14d503ce05680f2815702ac01586ce815702ac01589f907a200ac0fe864d1512157441990a522122a0a055c3f90056060cae180aa8497215c41a4213a6be2d220fec1fd0d6200220fec36d00561cccae181830bf602ae1338a8a805700ac2a9800926ba00cc05583dd0376071c2f340ab815607f4337839f0a6a071410941fd815600cc29a824b038a09e41cf8212822f0e7c1ce8a1e815700ac2a980ab064a0442055c02b001202ac103855300664d8c19281fc81570b04015866f093e00cc08880ab022d0b0629a824b00560b041fc840514b10b0601985350a82156c41a90af06da101437b4279880a28820f5c1eb0e9a1192125d35d0055084e2a083c5058100ae01589cf0426092c015803313a6279c88f861f015a1a9c4f042138426569400483d50b32092e109802b001200ccad2950b13d21abc124c8472b990916566858114c9084e0158213048a09242d24245842600ac12480090056084c29a85430ab620cc85289e7216a1c4c0a08ac0842700ac13c82450066002412583d10a8614d42ad821327f2194410289d3063e0e7c31689d8840b0f641024245806614d412583d10a86156c9fc86eb106a20fc8578759048a27a213cc02b0012542c019854313a6092c2c289e884b319b4a704157811a2fc2095cb350c462d8a015c12b005618040e0803313da187c25685410a6a45f42ab8a03106a447c40780ad0c6627ea015c02b02ae20e44368835101e1f3c41990a5025600cc29a8009140227b426989fb0c3e12b44f585352202442434986570c661b6c1bb837d0d22096413c87010dfa0b5c4f846c1abf629d2095c033001204ac0e095a52a161b02095c02b006614d40ab875113ea15044f683c502551d460048157106a42bca8580332b4d055e41f87591066429485580330a6a00242a191850ea20f44a7c93c5216e503c3af8127018e194436d83d92a4608142aa873d02ae1594acf8f8f068a219a3afca21025629623a9c24d05191d461d6800907aa20cc85f824d00660a32057c66d015d1d3e1cf8b2a83631e940d8474d849e0a62112c22512691d26105929d03651d0e00280f68e4f0854046402b8a8200aa2b2c3750af63d1a238c3d50aca44da0bdc0c708e100ae29a8558801305ec004802b0d9f0db42fd45f7854a007a0bdc17b0bed1a9e85a8b6d0c6505ee0bd802b0d9e1a9c97780c70066279c49888990f7e1c5604889d28d4f1504367817b001200cc4e986a70c011b3e015836d0d9d1b9e29a88190fd24c32367c541001207040bd80330c0227b4353c4ad055905ee0bd85f7801200ac4ea81c106da27ba0bdc02b02f654942fb802b02f61ccc00481c126961b1443189f306a219c6a82926082f700ac1b6817a8bcf1abc4f4417b8d9e00cc015867102f6179c55a417b8bce2a8c0bd8aa88bcf179c35345f78bee273a338c6710bce211c56046cf80560db436780090066070429a86e7169a101424f8b5e8dcf07041e785410dce4b5c44190a51cea1cac3728b4a8dcf14d45998b2d093e))))) (q (q (q (ReplayFast.packedGroup 6 0x247c4f4853913ae447444190a522ae0c7a186c66701a60c72172c6e515f10a7e2a6829e85af0f04021405793be276c02b89e505ae279c186837905ca0f741ed826301d22b6419b8ad12122195c06392c70b7a0ddc01d4379861a0a9c1e0831905ca0f6c4ec42e58aa20b94904437789da1ba437a901086330d3c860889d0eb222643df88970fae1b949ff837b06f252ec2b58318866f2b64192c3c50503117432b8280861b276c4ef89cf13ce2784a8488970fae0ddc1e1865708ba205c0d48103018e0c3418fc50300750c3637185ff13ae20944ec828313a10c2e2f2869085af277c4f389db013e274c30f8e1b13c10a7e33380d3003d09ce85c839d06aa09ca143c0d3102d09ce230889c81ff14e4858405781fe279402b81dd02b2273c10c89d513c2276437294ca84331cdc19340ff93ca015c07f829f0432276a122d14d1575086612282870a9a086413983a913b109ce12383d9217e1fac16b827284330e8410c42d788160ec419b429f93b6279402b829f01fd0b063f590a51cea278214fc245050e275401089e0850f273c1db840113b20ea42a489e0848b40bc4f440ff93ca03fc12289de84db0e2c3a94245848a276a12bd5832c5909164e98245078a0e7c12b9157007627a44e892d70432223c4e787592a2a19e212bc895215e4b5c4f4424593a6162c4e7839f13a2086610c87eb2a7254544eb81cb13b1086685590a5281e21f4372820b13b103fe4f28057043227544ed824501fe274a122c91f13d1086657f8ac915ae0afc5864105aa621faa07fc539058103ce10c87ea81030414940405793ca020402b89e701e61cd41be40f38e6a3e7a02bc08100ae03cc56680ff15be2c0c15f8b1681ff03cc58183c50b162acc07f90a522ae0c9207fc7eb048a54e457781cb158503ce0798257158e2b4c32c83bb054a03fc5558401063e496207fc0ff15fd095e079825715ae2b24154839f0782173c3f587bb214a090c32c830d22ae42e40488af5161e52dc557425781e6095c5628659054e519a12bc0f30552187c88f80ad053e0c2a079c9db050e027c2c5826d13a60f1430f83ab2c3a1fac3f690ab214a44bca7c93c5216e503c09380c70ca21b6c3728af707b243e4a918215217e095c9b0824106ea03cca81426d95460eac558409f8552274a02bc9e700ae02044ed83b904c609b44ea89cf0802276404f90c084db275433a834506aa1e244eb405793a2279c02b89de813f22741a795fc80af015c1bb82f3013e159c2ff8520813f550c4e7405781020b5c1dc87230e42424402b91ed04da027c7a88f250862094c3b342c3848e0f64161437d81d20ccc7b643778942278204fcf3f013e3db43428f610bfa5504418865a813f174c2638f610d1e3d6a02bc24707721c8c31887210e16167404f866900ad0c2e5698e1b15b10b5e79f826393aa0a9c4ed408181020b5c39c408185ae2c4458f8b1d0c36098c3588add0cb2020216bc9df04c60b5c18585c1110642940ac8ab324b60c962818b1a861727a416b861b22560eb40ac828d015a028c18589d3074e4b5c44587b725c62752185c9d3139e4b5c44183d5217d0b5e4ef832502b22acc18582d715bd0c2e0ac830b15650c961928159139d02067b480811ed90c9619289e90a9a2754ac883a506bb17fc4eb43338cb21be2192c30b05e6273a185c3d528f244ac98380b707aa44642ff932101190b5e0108b1685830a8c1e0877c84c727a44ed826313cd0a1e56483ab1619098e4ef83a1264a220c852950913c1089629b8262843b1ba449c41378a820f2c37781d30a364fea015c13700560b5c2aa873f1acd04de09b83d70a8200ac00182871512193454186e30cae440425488971132147428d882b0eae13cc24c8127018e06d209bc287000617ec001940d13f102ee2ff8a4c805704dc05d81370056000c004803b0bfe0ddc068cbab149900ae09b802b0012000c01d80d1044a0b0410e940d27ee04c45a442c1a81a2eac5a24225a81a2d3a109c5e10d4608920e9c81b02620c9209bc02b0a6e000c0048c470bfe0b04604402b85ae00ac05dc5ff0012000c0e281c101760ccc0e081c500062d3c5a2890d226a0f4c5a440bb86162d52015c2d701760eec0018009026e074cb078833214a206c0159525043a3052015d60f106642940158b4f04261ccc1ae948115ce2cf209bc003001204dc1bbc00306675494535430baa4a30e209bc3bb026e00acb078b4f168a20dc399875506661c8209bc3bb1872301c5aa8733295a542c1fe8bcf17d20f4c1d18137184d0b9e3ac82e085af17fc16b41d383a630e216bc003050e293400182c181562a2a143c009007509968ed8286849b199ca6f40f787b60edc12380f684470d7ca52421d857a049487f94d106be088a102c131025e27ca09ac3571491044610583bb03660a6c12c824f0269000e00181c50a6a02ee004803b0dc619f2001c0bb047a02ec004803b0a82081429a802b13ea243452c83db0dc60e0c53a870b0776447c0e3828d036a044453680a3095201fc0018651054228da07bc0f70ae218dc08080ed28f503de12383db076e43c467280b701ee0e6c14b80df0439081629a8009017600ec2a08205047b17fc52442058dc615541ab838314ea11cc3628705022249ea0c1c6c508e502ee102870b0a6a002401d802b075a1504132824d223e) (q (ReplayFast.packedGroup 6 0x293c4638a2925aa54e4362811701e6090c0cb852308de1fb488f90ef0dc21b7406780c9225e02b432f81df04c117e61dd84d30bef34f4a6444d38056134c4ef40d18032109498982cd2bd217dc29a80d114d517de1e68019091a0b320e4c243079e52041ab848d112a0ddc28f81c886ff0dfc2a08a0113de484444d8819033a1572208c7931136455a1bfc5ff06fe290c51e849908590dfe208837e8b8314dc549437f80422a4416680210cb203a41bf8a28882310440108a9100421964a05812f084a2782208c5990076170420886548b83170401589e70d66277a2e0d3130b3200ec1e885c109a603422e0ca7314d61acc51b45bfa84e27d2112c9d7044a295a2cec59d27c9168e8a1801882af037c0ab42b5813e279a128c2b504a1166600480330031164600c89d2866b0cd453342e9859a0062125c24b05d10b5e16b89d6822b006456f8ae1022a2b6216bc33513d1063e16b818e8ad7175c19f45578cce27ea29ec06b02b50e261c496008a430d5c1bb451395b60cd457044ef95b62eac56944c58bfe09bc553449f8a860f0c1aa846f83862452223c53504391096849801887e31bbc2c8410586aa04120e9c54503a50b5e83d82d687c7059429043658ff6015a198c1c111750bee16583f28007119c001402b82ca00aa16bc3950661065e1518196843f0a8c10f42d5888e249212ec335007500669898018843b150c27742098ad6168a0d6c5ff143d050e29a960e8033043c0a18019035a144c53485bf0ab906b64fa883321564294a7c940f24c2049c36d8a590c8e17dc50641938a0e00ea0a1c5070bfe00640a1803b032619140d6879304b906b62a183c3035a124c2ae41939756293a0c5cbab0075050e00c810f0bfe27c428981428033062c8468a750bfe2924536810f0a2600643b0418b821e17fc0e189f1211a280c29b818b2b5a0b5c4f7418b8a6e15040e192b907e2144c0c9869d1336062a0c9c3872a4d062e3288598828f416c81e846f1c1d050e34e801a823f128c00d410f821e109401d410f823e423429e85ff2b86043c5138a1f1452127c518410fa11a047c0a193130aaa1cf495c94fd07e20e2408783870236144c262818b028e4d6ca4e8341246a012c0c98345041209e43204209ab8614f42fc88f522fa2a020c5d5c305f6062c1e2821d0b81062e53586c1293e296208fc3f10712043c95c838702364c4c846956b01f6144c05c845528ae047c13781b500d2064c1a2818b03f309e4518418b83260d142aa873d09da07e41b286f50c1e08240c588950a4e1bbc15b8dfd1b02556c21d8a3883f317fcacd81f91d323e3416a83e3141a286c5ba8ba6831714f4104889b1032155c28f8537031517e629e89111515062e533818b1489149e52f84a314b51336811825b1fd1127e24f8910895f049c1a5c34b056e1332214d48110ae225217dca8b14ce0bec20242098db2206c3a3872e828717fc50f8a4f149a082452b410b8592199c32b8a4281f755ac07d8143095e047a07dc3dd068206e408584290a4e03ea2fbc365268d17ae25386570951179e3558a4e8bb738dc73a421d869608720c5c18b292116462c8881a8b9f129c51445c590ee580a2e0ca2114ce0c7452e41f78cae07da0d2c455034916f61548a0c8b4b46cca61407980f200ea2cfc61b183d16661e2872e82e305ac0b84585a002124c729407989da01e2127c24f0539160677e902902d63ab229fca9309462a0214fc2a504860a7c4f043ed8a7e128c1f6456b8cce19645ae45318a820fb42538a008a4b28a48478a92833b06745004411882228ea290d465005513be4cd925a89a714d424644998932290a1f9c5ff146509be2ff826f14650ed612185f684df09bc2ff83b526262922137c5ff04de275c849802a84df09bc1dd84ef0bfe0ed450f8a4914aa134c2a08243054a0fcc32c88970076293c00f882b0dc6129c1f680c70a364a8497f44ef8bfe0ed41379525149109be2ff83b514920f5c1d683f3007614f44eb8a1f14ae0f3c0159157074e14dc89588950c4e293c857852907da1c6424d826f0d29134e4988a5489635354b1643238646522c97f42c78cce0b1a242c819102642842ab44218cce0b221f9d30707e6068a128c53104a1102e37a84210001045608a8ac4869f0d3c33843b5881628cc20583b5090912662538a3c876b4cfc1da83df0aaa275424c802a890b102c522961b038a433c4ea440b890a17fc527908d13ae0d64015840b057e287c16690eb0d8a0dda242c5ff095a102c5278425007612148a18a1e890b17fc12182a3090a1b8c523955f111112b62ff961b14ad126636b950d10611236b0795291065118639e94fa881f129c54942c185820da2205c1c513ad0fe6365870510e621d441490af2b2d0fbe1e691148773197433192b683f3193c0fc40fb871203ea1d4cdcd1e8605cc74e40f3878606fc0798362870b0e244384105874604141b44383870605e40b78d9a8707373c0b68ee687032364395437f854a3ce208ec3bf037e04720fccf9903f212321bec1ab21561facb0e437b87b21d22026c3bb25d201321bbc6e31ae2520202bc9e500ae140c1bb4379869645521bbc9df063627a429c85ff02b200ec4e789d700fb1b2c1d2807c850f199c14343378e6a15a2172c6e305c9015e02b89da863b23c48ab405780ae27944ef85ff078a) (ReplayFast.packedGroup 6 0x1342ff821714ad015600485ff009a0f44001802b05f2287c0b283d5075a0f8c52b82250a6e0e9c01d80551066156202ac055061e291a02ec00900560174849804d0bfe295450f80798756293a02ec04d001217fc0158003149227c41d6940d277600ec52380550bce327a026c009009a0d4c2a083c502fa013400482e10fd6429403c839d078a245c0fe805d007501e6026800905c21fcc40c855d093601e401585410fde1d541a9839d21de194431c899104261ab203cc0cb00f203cc0688a9e81e7002402682e10fd642941e2950901e5043e06e92ae81e700cc2e0852480f3032c02683df001200ac00185550e161b7c079804d001200ac03c83df0aaa06742d840f387ba154c8ad873f08c64b840de847d02ad032e0c5804c80f3032c004802b0a8601341ce8353078611bc063936f0fd6429413b812707be43bc94086510db6085c2ff80030aaa1cf403c40cb801201341a9839d26de1fac852854325021b6c877865100060f0c23780c704ee049c1ef85ff0aaa1cfc1ef807982ca15947a3952306dd0136068824b0006013400483e3005601e4501836d0076045408740798496002402683e3000600ac17c8a3107460f540ca83d100f2299c1a482b7066204b43c6878f28161d2c3eb865104821dd418a40798012092c1d6804d07c6000c015940d00760154419855d00bb141429f4055a14a42ac9e294f9216e503c06381270ca21b6c95785b3011a01540d2404d81a2092c004802b000601341b6811500f1013607985ff0aaa01745018a0113da06744fd804d0aba195c4198839214a21b4417803b0a0a132c4fb80830bca036412d869080bb03cc12580090bfe000c2aa82510076141426588490aba20cc85590a5278a53e419890b7281e017409485c70dba050432b80cb0cba235c54f8a2f03be0134041414194be05045094251a81a0022079c0f30011092e0688a75001200ac0a18217877617da0e4c6e30e0a21cc43d90a5103220bc248855c8287155439f8d6714e9047ea0689f4822b0eb41f440c98ca20322080c2c30e164d8c27583408037091c1ec857101da091c1ec85712226085c3a1810104e10026004801b0bfe0d744f482d70a824cd429b961b0076220c44689db06da42ac8528819139e4f1485b855b092a278200dc00926260ba400180190b2e1094ae186e30c4a1232004c00906ba4c4c38580030aaa006417485970daa006c41985890286293200dc0032156429400d90db24b627c2004c11f2626278408a803b00120db4a3289cf101a10b44f34115a6260724a3295250229072637189e1101a279c49f855c823f0724174803b13b62784282811f13b907262d1824a822b273c1e884d2819318ec22682472a82544200dc9170b7d000e0e480c9022a006c1b6803b00560eb4089912b08aa0f5c1f3853b00060f8c2059353018e07e624c81f9147a087e242889b105d072600d826f00060344522411583920324001801b04de00ec08a839d078a28f40fe8505094628e20e4c01b04de2eac08ac003146d032606484ed0392045410f8003003609bca928512822b006c0e483ad09da000c13782cb0aaa03a410f85c3101a3d5c26484cb212644ac87a8431082e4c1c0898115009a02e41918455286e3d3478f8da900a63d8c2d087e0843f000c993840a83f31cb452141c9803613b4001826f0b4613ba067cbe10cae2f7a064c00305d22752045c05508a9000e00180c901160f8c00d83d700560f3c137836d21260eb4895803b07ce515c2959481112a226c40c960f0aba147c29b849b0a7e28c4a1a955b04d24cc2045c0030192150400d826f0116072416680cf0ab214dc2e08a75057e28c2067c01b04de032400181c90076154c166808b00561c2c1dd94c90a0a456c362855d019e39d4251889d05ce29a2067c01b04de032404585410ab2147c2ae802b059629b496a8a29069e087c06785268393022c015960f0aba14dc0cb8a750a7e2a4c1a984b5057e07e20cbc02b077653243628520811720cc41f90a50eb239d41708a6c8007006c0cb80e901920594001802b079e0db41d693072256108487a811301721cbc22a83231136014c6d484e510323d342ae88450115065e06483cf003609bc210872f1136227440c875905c229b44918a72821f02cc19a40c98192065c00d826f06da0972064c01b032e03241b6803a8193065c064842513d22784a328e75101a1b4a064c01b032e0f3c0e480c9021e134a064d4ad019107262aa80e9099219342108f56832f006c0cb82cd0391065e00d826f032e1094125cbab13b5072608789d313b60afc4f04197879e168c26940cf87b6094200dc01b019e27ba068c5370a821122067c01b06fe03442ff89cf13e2033c16689ed13f639d415f889513ea42bc1f1875c819f006c1e780cf140614dc2ab9170819f006c06889cf0bfe27c41e7837f019e0f8c4f695b90391034600d83cf0032033e166848d0a6a424c4fc401b8036034406783f3148a092c4ea40f3a12600aa068c01b01a217fc166801900422a4c527824b13c1034606880190bfe006ca0682d681a3006c84983cd0193570c246401b86fe032406782fb07e6150c4ea940d07c60d5c1668a370036045c51e849f092a43ba067c3f300324c4c1668bab146d03261e683bb06fe150c01080d10bfe17e401d82cd0b325194a6489e114da))) (q (ReplayFast.packedGroup 6 0x527c38b401f803e17fc021c00314a5007e00f80430236013203cd2c7037201ce1c39448809b15440cf858d0341010e021804c80ab424c2634021804229e200fc511003d010e0018a410c5e0a8c8a18a2c803f000c4ff8003003e01545a08195074a290446886cb06aa2a3c0699143257228b4056824305460da402190d50fd61fb428e861921561eec3c1912f0f9e06641f7921905760ae498081390cca077a02ac5110099014e29c807c809b4c4c0044033800630ba00fc033211a007c31782a3228628c201bc003211a2a72019d08d148900ae0018a9c803f4c4c8468a74801329c4001c5a3000600240e281c3139e007c01d85990aa600ac4ea8207021e032a015c003001207142d1801f007617fc4eb81c3139e4d744ec834700660b044e9401f8b46000c00481c50bfe275c00f89e909da0d54048401f8012000c0e285a3003e070c4e7802b07ba0eec24b81b5024e18bc1a582b513b204444e8401f800600240e281c30b46273c01583dd0776125c0da82cb26c64cf488f84ed006e091c05b801f00e604cc05882a08057002400185a3038a070c26289d5005610a44f4402b8b46000c00481c513aa070c26283df0aaa18bc1aa8e3903060dda004c5a3001214dc001807904f601341d684710cf647841a2805500560704849912b0bfe02e498380ab13e2287c1b68a4f00761b8c2e286c9022a02345238053079604c4202802d07e2128c90340ab80aa03341b680aa819b000c0e081d7049227ca02ac5ff13ae0eb48f0834500aa0db4048c2790075015600181d704922762026c079009a0154015810f012200ec2a982070197208424e409180aa17fc0488a4880f3168c0048079019603341b6826f015702ac01d40cd8006032c0e085ff0a6e27bc066803b13f614141f68760819b000c0e080ab13e1032e29b835d13aa176c4f04079809a09bc2d1800913b601e4048c0ab001101e601d935d03ae2962026c5a32b4a000a00fc44d01ee0b8c01b4019858e033a004c009003e013403c836d0076024400c89e9005617fc52b890d022a299a048c07906da00ec1d6826f262627a44868a6724fa286a03cc0031406070498989e8809b29d400fd33d04ce4cf407e83bb26c61504026801f040e00ec00c89db0056424ca6485ff14461b1452486e306ae0e8c02ec31710e621d485287cf25921caa00cc597003101361dd801f04de013401d859926ba532452c86c5065d013600f826f009a296448680558b46276a026ca37003e09bc53681970cce39d44ed8899084a4d6c3ab817b14d5007e00183bb0b9900262a080030012050c1d68a9f262627a401581c1225643d405c8a030bfe052452b803b081e2a4c486865714ce04cc97f80c7043d00269b183bb0012007c1b6803b009a17fc02a805d00f201fe52a890d14c901e603c86ef121a074c527851b0bd501e62a08a5f0dc6129c32b91010952225c28d811310560804279405d80aa17fc026931307764d8c4ec89d7022612bc1a0405580aa01341b6803b262609bc07486f500ba24345328a21146a19643718c1280bb03a44f389d313b21b8c4ea83331aee230a02ac04d2626424c015836513be0dc44ec404da6260eec02686cd13a20454015404da62601341b6800300760eec9b1933d223e1504074811300aa02e422a813306464d4c06381f90842520444c889b0f7e01741c18361143215040488a290b9e121202ec71513cd01562a0802b06ca277c4f389d3055a2752026c5412126040401589df13aa01fc4f0401fa626000c300804d007617fc00f805513e2273c4f9834900061b9493088970eaa1c1c282958880ab4c4c0018601009a00ec019801f00aa0eec9b1933d223e1c2c01985ff000607044eb8591074627640ca83d50a820174991824122320e6c3d285ed2afd01562ff933d01fa447c056854100aa27c44f789cf13e627b44988349056e0e8c3da88950c221f3c16c893480ab17fc2a08003032a07042c889d713aa27641d18288803f000c98983bb00aa007a02ed5cd0005007e0019313009a00ec01985ff223e166405c8601015a4cf42a0808d00a6017445189f113de27b44fd819d0412090c1e782a5209e24c41d18531003e185444a88990a3e0334897955b10da098415d82b90bc6077a02ec0030382164414f89d4809b4c4c00184ed0bfe013402e81c113ae27648c9834a80bb27c44e7890d13e5013600193130776013402ac6cd2b990136989800306060134849860100aa20340e0819c80ab17fc2a0805513e227bc4e789ed0a420bb482740558a82000c0e083d1043a496c2c889d50a3a226412182a50cb20c343df886d01b20992026c02b06ca277c22389ce8013000c9b1911f0a82168cad289db0056424c05c8a23001200ec2a9820701d606dc51b939b018e0b1c22540098006168c4ed802b0bfe292488f80b92b4a29cc9b18541121a296409983db036a031c53684a70cae087a001c00300aa0134256400380ba00240158055078a000c17c804d0bfe045c03c803b03fa141434a407987760024015805d29921b1402a804d0bfe293c1ac81c880bb01342ff807900ba287a03cc04d0bfe295403c805480bb013400485ff14aa015401580030daa295c52785370279015602a804d001217fc015800314920db408a803b026e291a02ac05d009a17fc2a089f100aa2924b0d80090056) (q (ReplayFast.packedGroup 6 0x2ee2159c0cd0ec21544159870b267a447c16e84e708190ace3b082b314b60f6c9ae85ff0076034406685512c6e049c54089dd03f2292a159c5ff05650a4e37286cb05250ace52586e515021b2c46c87c114f10ab60d3876126de54e41cf8bb8854b40bc0fa42138bfe292a065c0cd08ce069c3b080cb14b64eec28880568197069c3b080cd019604843f582a5144a292c507812504250a7e1818a25053e292a152d53914d10486852925b063d032e06682a50f1a1fb423383d1055a048412980ca855b0c7418f40cb81960f440d387610bfe3014a9c8c35075a44ac9839313051a03f402b80a506ae564c621854f099e0bd2090c1a70ec2423402b8121063d0a9606690af25ae119c0d387611502423402b82a3a81a0c7a14fca5b00ca436a14ec3ab14f105c6a129521285d05462c1815102de05c2144c547025e0d5c1fc42798a8a1b8c1ac808084ef0f1410e424f88ca182c12742598dea41fc000411984b204620e1d509026d039673a813681af067c0d0949500d2482a067c1c300fe039406b802b019e05f20c1c009037a046c04040cf801206741df834d0236033c0de931d25021b1444e844d0eb20b3c09e40cf8012033c362819d077e0d340de8143a63a046e2a48136819f0eec9a58935089a532434c9565019d035e072807f01ae1ccc08d40d781ca035c08dc0030235035e07283af01ae05f2072c14301ca00ac17780a28287050c072c19d02ca03949dd414380fe1ccc0c186e5060e17fc0a1426f826247d2134c0a905b9099e1ca94dc84cb08d42fe4261825e04c45a5425d82da363a128c5792cd5092e801867f2009092643790b4848711ac44392cf031509062e5928e844f059c74f422582e605b473942239b22059c6ce421fa03210dc6e4421d873e11b41f5421386be258a104c2ff057a0dca100c57b0aca3a7c0fec1731ba505de0bb84391969077e7608da702d239ea0ecc50f10a906562db872482ef32d4219843b1bad02061e2808080ff06540ec8a0102ee2a7c281803b0a22279c1dd85ff080201fa0bbc1df14e61c440ca81fd0bfe29541aa86cb0a22140c01d817714ca0dbc374903b0d6e40e20bbc1950a0600ec0ec8a010bfe29540ef8a7306aa15441ed81b9024e05da0fec1df0e221cea0efc1d9000628020ecc1d701a2279a0ebc1df007604bc0eb81d9153e07e61ab817683bf140c0ca41d9832a0c7c0ec8a73037e075c175959883b30c6c0ca41d78bfe29520e9c3c101210716371856c82ef151437183f882b315d4a6d41539d663c0c0b5902c82a3160c0a888ef1b2505460bb8e6f1cd504ae1598b310c3a2d62086c12b16ad039600481bf0259028e05193130259028e021819d000605f40de830680070db42ff80030076007c0ac80a1825a0674486804280070eb405192ff092e000c01d801f2a4a028c97f912b0142056407280710cc204b4021819900561b2c290400382b206541eb80a3037205640a88003021a424c29d92ff018e04f41da819882a3028c97f83ad092d043605192ff2256028498380470076007c1d680572892211ca608151021a091c0e2415182b213240748003032a064c09b84a11eae04ce6f1816d1df1028e01d801f07ae0eb40a8815325da14ac8959307008e04cc051839b06420fda0e6c0011bee05e4819415382a2054a0e4c3a90392369c0ba8d8e839305dc0bc8e7a838b0f5c0e292ed0372004c98341c587ae0eb429587a5260d05260a481c381a204b20a4c35906ae17fc0a441c186d61b44343868f20e5035603480a101aa52520dac4410369000e0018bf480af000c02b41bd8006207a05ac003016906d600193c2834b000c76b419d8006298a0ccc0031481065e00184b2832b000c54d419380062a1a0c5c0030975060e0018c3282fb000c4ff417b80062bb20abc003181d05260018c008287000c60841418006073209ec003145904e60018a16826f000c547412d80062792094c00317dd047e0018c0a8237000c5b040cb8006311201ac01f0075006e00d9541006a0edc08d4035803655041ec9407006a03b403182c5044d014e6d681691cfd00d631b954c80370a0c05083b700a604a401a801a80a707bc14180a100a604cc3c04053908e032c01d81ef22860a0caa0820b07b2088c08f8053021a45a41a140538006015c0298a49037e27c2029c053037e0d4c4fc8a030d961b8c245405393ea29d40298a6a823f000c42380cb0076450c02b812d05e6047c5d5954313e104b600180091756294a065c3b70d9a0a0c0638503019504a631b801a8237091caa590f0823303b4213829c822f15449049367030104562d48cfe80c71c343878062821f16bc9c94073803e00ec9ac807326ad040600f850b007503de884889d0eb20762079c0a50189036600f850d0075034600f8192819f000c5388a2d05462902066c00314f9032e0018a71150e2a3c1928a9a8163152408c401f8bfe007a03ec545078a4c7a00fc5110006294c989801e806f1b8c1e8931c803f000c01b80b117f601f4001801f01f6298c4ff86e90a8e04ec1fc407d806e02c400183a5150e298c365853900f902c600180b1003e2a3c50b9433083e29f2058c009006e007c36580b100062a6c07d89ff0786229c8498a2c8163000c388874115362a1c30d8a8f0992128418840ab878a115a048c2a70631007e288801e80fb) (ReplayFast.packedGroup 6 0x126c06f83cb2126274c4f483a70c3a062418540fb81ca03ec2848021020212944f0410193c2000c02b909301ca03ec2848021139e153c0588657216a226443685e50d22274c30e89e881f7037c01d86ef00060c0c0ae86f5139e04ec77d881b11361e4c09f849313c1039606f80570006273c03f81dd060a27544f088b30075037e02b909313a6039416580df13c2195c33d800307be274478a836701ce040c0748e551c520d6c3ed8797028103964eb80df13c2000c1d189d101ca03ec4588883214a211c85a8aa881f7211c57d40e593c2152406f912b015a0eb499587350c221b1c47587b515a1037e03f821913b1036e095810c81b31ab403f81c10da2092c36886830d124022067c35902690206010857b06ea025404040cd80d651fc973815a8197179401040a789560082044d183032a1072031c41f0041001e00380338aa20022003c0330006001c23e86350c72032c01084bf0112029c03184d10a6502261ee80890a2a02be0dd81b911aa00449f040898e7a02ba019c00708fa032c0108553006617a404440338c6a0334053400781b2032c01080070006143c33d80cf0e2200ca003c0fb000e000c1b94033829200ca06cc0bf040d02260658021011212fc20c8206811300fc10340078196008425f85f3000e022410340cd80c61352003c0090f2a032c01084bf019a00249fe867b0be61ab406c803b0dea09ec06f80dd052a0a3c0038239000a036c0b086e3005240ac7e585952c89036e1ee85b4819b032c01080d900060382065c3dd0196002426093fd01c2154408440cb81f6032c05180dd01be033426093fd028a0582066c0030291032e00485510196028c06f843107ba06e497a818701ad032e00480c90aa215a433d80cb019210c405180df010201941ee8551037213940cf86ed01f21152065c0cf0e22000c39e40c989820022019c03308c1028e1ee809ba4120022040c21f086610ec6e340438c7a18fa015c45b02ee0082004c5ff0102026c01580cd0102026c01580c900861b2ca0880a3001251ac44190a501ca0f148ab8199040e00ea064c0a300120344021817d199a424c47985390325026e0518009008603440968353073a026c03f80c902fa33349b787eb214a070a064c0810146010c064819d08e606f408d86c50195032604080a30012010c068812d06a64d7401d83c508e60286362808a81371c4404080a30012010c068812d06a619ec22680cf0d8a0f14045803b026e02840a186db0135028604085490e2219ec06783b70146002402180d1025a0d4c1ce8ccd020243bc06481988137133c2a981548117151498f40818146002402180d1025a0d4c1ce813d01360f14040803b0d421514050817d026e03dc03f86e3263a04e4365802b0776125c0884081814600241e2809b027a010c068812d06a60e740458711023a133c06d811b0aa6020409b86db01ee033c0aac1550a01036e0518009008603440968353073a0f1404d808b023a0fac3f590a5215605f4a0790b701b64f14a7c86db0ca2067406381272a4604e208ecccd26c6081a045c02b014600241e2804301a204b41a9839d0116049c08e83eb0fd642aca7c817d02aa060a08ec0a3001203440218ccd26ba0a4c0ce408b8136028c068808b05e23332045c4cf0056028c00483c5027a010c068812d06a60e741f5821d0fd6064c85281370a924a0436d808b0aa61402045c0a30012010c068812d06a60e741e283eb0fd6429409b854925021b6c2be86512156026c0be80db278a067406385b3255e0ca4046808a813704f40cc81370146002402180d1025a0d4c04d83688203028c00483c1008603440968353073a05f466693be819b14e48498192806f151c01b40a381464c3c05183610271032e1e5838080bb0d5c371854500b90086066810113ba032c01080cd00061d8415140cb8042000c4fb40b18e6a4cec19b4025824e07e2010ca690162009401090e5078a0acc08e8a2514f2152415f872b010228e444a90af25ae29dc06589f701f617fc868411d823a27dc065c213019a034406589dc823b29e41598021144a0afc51c83dd019a15440dc86e50dc6296c0aa803a816300945404021878a0acc0668021228627741b187eb214a032c4fb82f30161032e2ef831e816328e473a8a788043292c8678a4b004a2a041d082530566277405889f70a9a047452d829f004228e2058c3b1004a2a041d082b3019a10041798a5b14720d340588a78804b009406680cb073e01fc8178a248197072c0c283df14ee032c4fb41cb819a16e40128a7e830b0f1415980cd0b16447c9b183fb14b60964a8a86e50fd600048528729030a16e40fa41858b160a949b1911f0aa21c2c0e380c5258e029427f4025804a283a048c6e3007500960129093144a0acc14e4025804a19ec1e282b3150229dc1d0932504d6223c89090d70eb2450c00d83eb00ae0d3452d4025830a033452d83c5056600942c59121012219dc5f24025804a27da0c2c0cd004a06141ec861313ed06161e282b3019a448401280d100ae50143f590a522120eec2008b52804b0acc2a682b914b6072c51c8675030a09cc5258359073e0af402b80251449072e159954303950ae615993bb055b034402b41cb8a9a0f1415983d90396082c15c82ad0fd642ac85291670356503c1ca947085730acc1a283550156)))) (q (q (ReplayFast.packedGroup 6 0x9142f785f100ed073e01e93df099a49d47fe825b20c9030680c813d1b9101de2d780830b5a16ac2c990471fb6588401e81e90f36430c2d5906f0b5241a42d78083039e164c35c906d0b96180c3a286b520e258c4184405f8b5e16b42d485ef0be201dc116827f001201fc263826300be0304a018561242e06e435c911301ce0884142c10b202508863408fe51f8241545b88e6880bf01dc11682630bde09fc2f8822b0b5e16b42d485ab0b261ae4263846700fe025c1428093202e088402f8fc8850b1a047b690351f820f9412d8a2284ff16a42d5800904fe159c840427f8456002413f8567012d09fe22785a90456002413f8567206109fe2f785a900ee08b439d82851fc2403c13d827f240241f2142c5a90b5a16bc03b822d1fc241447de82850f7901de00485f1045616bc2d685ef0ace0a8c152807703ea1a0409e8dd31b6e36b46fc83e504b62e0c90082ab0f3d01de0fa84dd203e3e8c6ee817900b601da152c5670b5216b410e42a38bde01fa14fc29f1bf5088604980691fea3fbc168803d03d21e8ca30915304423a6214fc13d20ad0a1601e8b8a80bf394c8078ff5202e404c01e805e84eb061c136c085242d01de017807704e908ae115828504c7159c004422b84c608d42d68ddd0b5216b4131905104c616bc2d68fa30be217bc2d485ad04da098c115802f04ea1e6c86187bd11ca09ec9009054845708ac7e8822b00fe1a0435c8fd284c717c409e82850bde17c4131829f099608d411582850ace36ea131c7f904da16bc2d485ef0be2164c13182a3007a1052151c2351b660a8c35c8db485471a0403f429f8bde16bc11a826d00ce430c3de8ec704f648046da803d04da08d42d485ef0b26480414f8df0851f019c217428584da08ac11a82450b5e16b42d485ef0be2020c109825904ea1e6c861828f0be217bc2d68245046a08ac13685af0106084c2d4825904ea1e6c861813d1baa3f3c47287bd050a410214fc2750f46454c131841484b3096481f429d827a3f3a149c13d20810a3e6ea8db904d61ef4142c27b240109ce281800884db08d412285ad0be209b412ec25d1fe109b611a85ad0be209b42b381f484db17bc2f884ca84c7119c1158235048a16bc2f785f1098e020c131825327be1e6c861825d0d7209ae09e8db91d9a378a131c467098e16a412c844f08ce207212ec13d1b81096609e8de084ab04f46d142458bde091403f424b87a200b2122c5f102fa029c5418009048a1c4424d85ad0b5217bc92e84e90be205f42d485ad048a16bc2d585ef22160344125849b091e05f40ab9495045a04e4034829b0592414a125c6cb149e0d9cafa909e848b17c40be844f1525090e09c81431bb108261048374826b374c0a190288043008409a817702aa372a010d0191b92008481041359b8e04d480d42419ba6407c0bb9028844b18bc3a787f4844704e40a18ddc82af055c6f2813d2085087e6d6813d1ea108766fa813d20a1084e041960b007a37520abc1570286376a0abc17702ad081e81381431ba1077e0ef820702e6059c6cc420784ba39c20f5c1eb028204e47a54203827a374a0ffc1f902ce01720facff5027a37120f5cf4902763d4a0ebc13b20c1072e09e8de88387037c00441c184c601fa0ddc387259506d62618008822b1a3408a4191856a276a012c025037105ee0848b8106922df20a4d045027a379a08fc11f0291055e09c8de48293368409d8da4823f051409e8f4a80bf073c2e5805f0c061ea4401857316b5024e0ce80931f0a047c0a481571b5e06447bf80931f0a138c3818f8882af024c0a28f848293024c7c2817b02923b2427e8f8b02763e0427186fd1f1105260da8f8109c63e240a4817b0406139474181bb1f1613e40ab41bb81261bf47c241b5812604ec7c2417b829206ec28b415788ea3c4c0b380568293024c7c28141010504a62408eca823f04ec7c04093836a36bc22c8093023e020c09c8f81008a1444281962d010d047e0dd8093836a36bc04983011efe047c35480970291047e0da8daf243a024e0da8daf08b2020c09c8f81023e0344049411f836a36bc22c808302723e042718f8909ca3a0c0948f7f05fa0b4c0bd850702ae018c08f4129836a36bc18081651efe07047418129231a3b22094c1b51b5e116427381291f1107060ba8f1282531bfc12a8f8a812706d46d792bf1eea011422c82352466024c2e980691f0e0a6c71890e3050a04a20dac1b50106114c09e8f81037b388476541bb8ace3e320c4d1bf031106d60a1819d8a1e00220cccf5b02723d420cbc0d100ae06fc4fc419582421faa0c9c16d1ec1051e053814681df3c3c8448eb91f8603bc0b381fe831700242a7803b14da143c031407b886201ea0c4c431032d0616218818a830710c42154021888600820bec4a5004105de220802082ab10fc0104145887a00820a1c43b0041050621c8020827b10dc010413b886a008209cc433004104de2118020826b1114010412d844a088a08bc123022d03de1e280f68257091c136411d887e090a08dc5390b3d045601881b480bf017c12041118d2e0452087c5d7021d043605481ea8213091455e4101a126015a07dc4bd001103960b2803b01be04bc377800309da0c0c0ae86f510363c3c44b87370eaa075c1a884fb0a1e008206fc0e513c2195c895805701f6120c99584bd0042) (q (ReplayFast.packedGroup 6 0xa5c07681a081ff3bb409d8ef481eb058407a40ed80120e3c07f801300ee450c272850309be139c0b0836f0dea1b0c084803d01da1ae2084c23903e203b485980f4820f048c08440ff8012450c009807706de058436a805705e609cc01d815d01bf1bd4044c6e3040a3ba2009c01b00260a0c0f9800903de0a0caa086d5076e40bc12383d90ae209cc8b4833f01be041c004902f076e01a4044850f098d037e11885d30b390226004802b0a1e0222009c01b26c6450c009933d00370edc00d81a0814f029c012401b8036504406f40fd848e432487840dfa286004e03b837500120edc0d180b7048e0f642b88299052e004c19f8503234101de00483b7048e4c1c1ea81dd1d0e424c9968077108e037ca9f910b19fe4a4413840df80ee44ac05b8727260d01de0048e87068a0f54996930701fa424c8a180df05e6009407f807714ce0f2452b407780120bcc98380fd07aa4cb474383452126009407f81dd00fe44ac056811b148e471444a8077149d046e0049093004a14e498380fd1d0e0d140ee807f225602b4a9b888b1022046c8588a5e81ff280c4f980ff13e105ee0b38ea882f308fc11d836f041608448fe41759b3a36b40b78dd2822f45a40c7401ba126006a082c1890305029e053807e81cb007c2de807e817b02ec2b585f4817717f401e91108143088c0e54025817600940508a6b032e0284535802513f2045c00440a18012140c01289f900124c4c02b83d106ae00ec09781f915160284b0f4025804a000c5354025801215442ff8a4d017a00ec0128a8b02ea015c7d48a5d068e0adc082951d01ca28ea0bac5ff149a05e41ed817514b905e60128a8b0c260022012c0bd007617fc52680090aa205e402b817514ba0f6c0124179806a02f62ff8a4d26ba29741a3817902ea015c8a180bc82f34d7452e85ff149a0024082858b147502f64d895b70179041600481d3020a01fc8178a2682eb0024486831e82bf0f0c1be40bf86ae1b2c0c58037011607e405f89f4822f0654a9c407d84e600ea00fc009003e0c7a02ec03d0bf9007e02e8a23003e06b202ec1ad00ba01f4518839d0012045c1378a210776100447f89ec822f1f5c44b929481cb049c497407d8d96007c511835500f9017606889d2803f017400f89d280bb0d5c072800900ba28c43d5803713d9017607283a5105a0172072c0090d8a1b2cb0f8a3081a7002426080d100ae057c08b81dd01a6140c07240d394be034c51a415f8432002208bc0090982034439b81dd0a06069c073805700760574a4340eb87a203aa07ad02d0276407a078c13b1fe903ae22e828681bb080c80f40bf877a51ca05cd16d007a39b2057c50f09ca136c27195c880ef203c08d4073aa12195c8824007801203442ff80732126001c0d090f5034602e406e855100ee45d416e4077800e08dc0d0400780e605e42a88387071a482ca5181b900ee02fc22a80af07f6551c07a847b0056001c28785fc80ef01dc006825a80ef15441c394a3065101ce03b914300e501de2ff8076817b2a0c54583c7147501de05e807700ae000c1ba80f11e6502f60758057000600245088a0d14120d4c05e83fb1416045c1db82f30342281c07e82a700fe40bc07f8a1a822f566c8fc8794817b000c03b80eb017a4d8c08b4123ab4605ea08bc057140a286c5088a0d14120d4c13b40eb8012067c091825a81bb0e4c1c68181034101de07580090006045cacd87950d7603742878077065255842b38080829b090c12c40778012000c07581172b361aec0bc87950a1e037402b814d06520234ab0837503fa01da0a6c3e51419045e0758009029a045ca24819b02f2015c001837502e90536075800900f215449058629080253f4af8815e81e3000c20340798aa201e2057c551017e115423b83fb01e2053496d80ae822f09141318003001209f40cf81a3070e045c0bc81f484fb12f41ba8057080e3fba12dc1a3071a0e1c2a88629033e09a40c0411789c2045a122c009033e08de00184e50a1e02020afc50302bd05e60bc806b0826526c0cf41798aa24b1c0dc8069070e52820bac23702f205d46c542379b7a05cc74640eb8012091484980032286015c1db8401141628341a69091016e02f40d0818105e6281c50883bd046e00ec07592c7018e284c14083c700fe40bc50d4245876e424c00182f30802282c5088a0d140e0a9c03f902f143614e41bc822a846f2434115c5ff141107a634f84c683cb17f401e85f4805f00bc03d41cf839e04ec09c905a839f41240a0903e830f415409e8df880ef363409e8e9a80bf13c476f403d845609142d785ad0b5216ac2f785f100be020c03b803d045a09740ab825901820b4435c80670d022954afb95f5213e1cea033c2931bc500f6115824500be16a40c390230b5641942d780830b5a40fc01e92750f36430c7eb85ef00ce1ef40f28ec703d1061e0c3805f0b5e0914041822b0b5a16a42d582370f5245440e78ff0846f08ac12281e484430a746dc41e59fd23f14033883d1f4e478c77083031ffe13f4a2141878b2616ac2d485ad048a08ac02f85af0106096c0f2879f0f8e1e6c86185f1046e17bc03f8681221608847ec902504f609f441e84b1030e3be2110c2af0d021ef47ec41e5839e0794b12901883d309ec900906280ef091402f85ad0be201dc11681cb8396411a03bc05f0456) (ReplayFast.packedGroup 6 0x286c05b80af01a2067404a813500d105360038273007603144f58289045504d6068819d012a09cc2fe92eb01be37f2099c273007605b44f581bf141a4c1c2ff84e7141206240fc8a1a823f04ec6e3411d815e03440ce809504e6031400092eb023d03161398090815f067426d84e5015e041c03280c5015e0674032810701e7139426d804b833e4b7c299804b01e50316876841b018902be05784e5260d02be068811d05b602ba08ec129023902be27280d1033a025402b80af0401047608e84e509c60344a108e35026a047427294211c6a138c068819d026505160a28141028637ba0a2d061028a37a208ec4e509c603440ce8855023a04d61ba83b304110476068819d012a02bc08e4133812a0bf408ec57b026903d6347811c801f013c007814304e600ec031814d09ca3aa40688f5502e62782007c04f029a1394632800f1bea041c482819e801f013c0a680f509ca0ab43bb8273007605940ef81c9001e0cb425c40f5809e03d46f081411bd503d60a1814520b5013e07a8133009e05ec09482ac82f706f40b984e502f506f60a28f5c82f705147574133837a04ca07ac2631be903be8629270809f013c82481451bb1013e09d80f48073077c01c819d009e03bc0a08eaf1d0a04e4752404f84c63ada01cc1df02ca0674139804f1d8205ac7a18f37060200ec04a8f5d026208a41178f2b1e3a48bc01c87a922a24c2441d8e0504a65572027c1df02ce05ec07781411dfe3a14027417b84c63c1a077cf5502f63bda049c0951d223a4c077803d046a08cc271804501263a3417e8e952c5a55e470a86ff09263a5c74c8aeb03ba0d645ff414f828204e475140ef82723a3a010c1ed004203bc0a0814e81df00840f6826302764162010c00103da03bc27281ef0042059c0a08045242e3bea0f7c1411d55031696f819f0dda0312077c02109c6011490b800104c60414272806501de16ec16a402183da008413181451bf907b60f68ded027a412c000817303e107b60f6905f0272412c0f781f189ca3ac20f7c1ef1e02059c00041ef83da417c09c904b008a485a0f6c26320f1071e82c813d1bf901e603c8ff682af01b43ec413384c6087207ac13d1bd501a603480c1827605146ee40b986de03d2034cdef027a4132033cef302723bf2016c3c50059013e09c8ef0808f011c03492170266029c8c18263005602e473281e50bfa175c12983f5016e1c6c0ab825d009e1ea48a881c7046207b406080cf0559013e110806704d623946ea4047a5ba04cc13181ef009e011c01590911cc907be0f7813380d21a8c131813324d200aa0f3d495033d02fe53a80bf149101a603482ac83973fc40a08ff282d3079c753416382823bba0a4c19f04d20ca2034c13300d21a8c083826300ca052401592f5002a4d3a0a4c165033e4b7caae802a82671394911819e80f304ec7f84069820e098c03280a7026601a403c85a9222202e473281e50bfa175c12983f502c61c6c38e81690292019c11081570dfe0304118825d272e071e1099567010505a60e5918324464564a6a4069826601a40e3864a80d304cc03492f525bd053e82f813b208904ce053826302663afc0b4865303d616a488880b903ca17f42eb8265000222b420194e1067e053c7a0416984aa368c7a484e51cf205a41564133855a029c13181f1017207942fe94e1021604cc77c826502de40920f8c165020e098c032807903de07c4848860705b907c6325955d223d07be96f81ee80f300ac8c184db001a01e20f7d33d0c95079e09d8ea083bb037c88841db8b42079c12f879b0f3e430c42c87bd0cb24a7a0ecc2a713dd05f60be807e80f34d34299400980f20022057c0af0011074e2a58008816302c400440cd819a0022090c1210011035e06b80088397076400441b1896e00220d6c87f001101360268008834f0cdc00441a587f600220cdc4010011065e0ee8008832b07ec004418f83b600220c6d2a700110626b0f8008830750740044181a05e0022091d2c70011046e2a78008820f158c00441058ac2002207cc509001103b6398800881bf1cdc00440b78e6a0022044c569001100bea7a91c7005d020624885c9020901de2e992a30abe19ca013cefb1dc6069470e4021828205146f340138012143c0324005876e06840028081076e091c00983d90f4a0632009c009004e450c03b837505e609cc040920300264ad408385dd2286424c0108056800b02041db83970726001405b808c8103424c004914325be01dc0138013042a09cc179805709ca143c06f8080800b091c1cd800522b1009e0048013041e083410581ef00ee450c1db824705e605841b78089024603b4296852f07360a4401384d701f2136437d802081db002417980770246004c105820d0436450c1b78161076e53cc00480210a9e1402044c013041a07bc1db8247071e0e5c0d892de8043022401d4013801200848a1909300ae004c03b82f304e6037e004815d00760dbc0b08567040a3baa010c3b7034200242879143002601dc1b7816101da0edc0109093048e0e6412040218012450c009807706de058407683b7048e0bcc84980570732008405c829b0c42140c06f803a81db00248a180ed0a1e0252076c00901da142408d8123a286040208dc00905e6004c8a1815d00ee00ec084c36f02c2037a076c1ef22860edc123962d0536))) (q (ReplayFast.packedGroup 6 0x430c76e87bd04f601da015c0551dca012c22c8d9d022a3c1c015804b00aa11640108d9c80ab102424d80668043016c03a80118022012c22c80210021012e0358055009501ae7818dff01ea3b9202acf030d1e3b92025c49b029e3c0c204804b032a5402025c0b51c3d00ae8b98f0a8023102424d802508d23c1c0b9801100561a5c2488f0a8043126c03381411d0a3c0a00dc0d1012a1ae40aa8162802b081401d400d81a2002c272803b267a018c0064013833e1bb4025400b80160344057810504c6004c03c8021041617fc6b3801b00d24b74047962d002a06ec035828c80430084037800b000e01549cd407980de002c13180d10bfe02e2037c0af0016098c04b83610dea03440e180a3007501ae0d181a108ee0b72010c00b04c6401c005826301e1002e00581cb027201e2005c085016601940838021014e01fc34681cf00de12242318329010a00840be80d113c200ec015800b00d6005c06280fe80df029c068802b292a11f4035816705ba01ba010c0b3010a019408380d1005600840e780bf292a181c03582dd00de070c0808190817f02cc0428021039e011c05f802b0912118c194806d2256424c0d181bb273502fe06880bf00550086068802b004202fe96e962c8043184401d808501a200ac05f80c900fe03643458063026e0334247916913c25254010806b09e203fa066c0d10056015c0128147292a01b40358fd501fe04bc91240c98276396205fd03d0d1601fa059c0850152029c0eb9046815302a4015808501a202240d6925d091200eca4a806b01fe359c06184f102b2163c37880208153034401d80a580c6278204cc01f0022034404c812f02de02fcadc82248133276c4ea81030131028e3718020813b3e9c927828e811b03bc7d340858022018c01d40818d96447422f831680eb119c040405f80be3fb2037c11d03d5018619f9205070a045a026c0fb012901262288094802303444f08011000e0654068804903120eb41fe83d302ba1bd40e2803b04c23c3a024ca6d078a0d640088007032a03440c6803b01161b149a5800c80230044024807d009a05ec36583a503fd013606889e0809303b4549401181da0344008827300922c64624940d0165012600883a101a201f413c8bab0bfe2baa008c0df14d900364f0812113f5002626380078bfe003400181b501a2032402b804900ea098c07980cf00120184003838b28910026001809b07b60132003c5ff001a000c0da80d10192015c02480cf01e6098c00380750012037403494d506de07a42cd4009801a03240da804900ea034402b80130bfe098c0798003019e0184004803323f200440cf4061800603440e9804d86de0372024c08501a206d4006801d0006001c064826300de013496f819f112604ac8fc804902f207a42cd806080df021406881b5001a0074009800300660324008892f03720024aa3839107b642440f0807100de0dbc0b082731b2e00ec37a814c80df003400380d1036a00742b786a5288d004603780110291021606881b5001a007400180a3013601341ed8263024a01861b781611ba5007606b804102fe58b40914017806658b404781b7002e0332006c09d032e00740828013001a027406880c900ae04ac13980af024a023416e803b240602a40d98108803b003404e801d002a032403084650b0e15dc0928005051a02bc1c3811880c3041400982dc803b0414009800d05ba0054006809d0192038c0868387051a0494002400d820a004c00680d3013a0344064805725be01840cf812b1126005400e80a523f214cc042815106ea06cc1b7408589ee056a006d583001a027406481b501a2041404280e1245213dc1ec824f05e903860c0958301a6027406880c900ae054407080d106f6224c1ba40e181a20ffa042c1812b06034c04e80d10192015c04280af02a20dec0704181ab060034069809d019206d4082818104a21bd405783d90232093c35e82f48303041406880c900ae06d427a84fd02a20bd42328f7b0b0e15fc30686f307b20cac15040f38192004c08280f281a7060434d80d1036a025404e80c901a65574095856f0009034e04e80d1036a025412b80d3041a06ec0d140d381a206d40694181813a03440da825701d70a6c03680d3a5e6079a04ec0d10192015c24d8025013a060406981bf146e03ac536418193de032401289fb01a2015c0d889f51cea225444e90af0eb20d641b489ed0302280caac8608836327ec06881bd00ad027606480d100ae06c44f789fb013a27d40dec0df22360eb404b83fd13e20d141e989f3056e093403e409d836227ec4f780c9004a034402b83c11cea0afc44a889d13da42bc3ac818106c6280c4f589f10a720e841f0809d28d506c606480d100ae503403e41a58dea176437886bf0671063e83881431bf904865368a93037e0e841ac936f02421faa0c4c0df031905ee2ff8a4e81672d7c5d580b3181a06c46164173833a029a0b3c17d13c1047607f8167023905a649784b10245058e064909327360a120aac22d04ae0a6a0a7cefd02aa3c0a08fc033137903fe07f8139023d05362788dd0826b011417b4133831e069416f411f82c603fa071c07101c504760a78168818b04bc4fd40af81a22744062811d015e03440ce809504e6001c09981350bfe0dd42bd8dd125d6047c6e54135823a001c09980c5029a) (q (ReplayFast.packedGroup 6 0xc60578019262609b4015802f802601ba015c00706c202ec35c81d502160732013c0270006034452c89db00fa243411e4027a126000400380d100fe007c01389f513f627cc05880111082195c50180f9113218740be80cb126d009e00080270162276c52c86e5060e08f2013c001000e009c07d80f90112004439d4027804609cc008402394da018c03e401181220042010c1dd00ba17bc057401b87a20f144fa401580020f6ca51811f0136052c22a81488027000426d84e5002500360df93ba800f09cc0ce80848003003400083ad000e0f4c08383fc801b046c01d40078002046c01980148003046c01a811b007614ec006802b000202bc00d818b0046001c02b86e3252a226c3c980210352085c4f485ff13ae0d541fc402187a2520c0b889d8800f008c015800707a2003408d803b006604bc01894010f26226c010815d0dea010c3718ee8804700ac01c801a804302bc29d93510fe200ba00dc02b023600ec92d889b0f2606bc09380268003046c00d86f500761b8c01f8000803700ac08d803b007e503400d803f007a008c003802b07a2003429d940f11361e4c0d581270042082c4e8403f8056046c01d8031020206440c5862f06b900f60158039823600ec01981030062503200dc02b00465214003802b07a2003408d803b285e06bc0188127003604040c88021041617fc2bd8e4a8043046c0304007801a046c01d803301ce46ccac185a5007200fc148829505160cf4003803d07123e3c9a380fd0af6039402f40078236031c015803b2952003401980e7007e0a5401080072b0646cc1458291067a01c408d8039005614a4018805705ca43fc8c38161011e081a01fc039023600cc2d280c70056003401d833f007e00c4172940f11361e4c09f89d8807f046c063802b07a200ec20893c4807b046c063802b007652a4015811b006601fc01889e12326092201cc00d02361bd401980e70b4a008401980e702361bd41ec8295034900c60df818a805f02bc10583d9023600cc9a3833b0b4a244a015c11b007600cc0c589cf078a0d6404586c50056041c9a5402b878a0d640458a030d961822010c0af023600cc9a8859b0b4a099a006c021023600cc083819d04ea0032010c021004f041c0ce800c8047046c04840218066046c0ae832d0076067408381050dc6063a00dc07f0066039c07483330206070472740158dc6004600880150031004637a931302ba004477d8ee30036119c01180851dc63bec01180af0cf60f7c0c285f310461f2c010827b0561008e03f868f0d0e1a347808f09229200a2008d31302ba098c008401ba626057437a801b1dc63bec780868f00fe065c010cf0101ce009a00dc6f52626057477d80af003617cc042401ba626057437a807f002202dc77186870d1a3c240888028802f0f4c1c483f6801b005c00682730015005e01080110046005c0b28095046a006c0b5816f1cfd006e1138f46802f005c01080d1020a05a40038095046a025c00d805680470084068802300ae025411a8041002e58b40038123012e006a011c02101a2025411a803d0466010400b962d02ae001c00680110246025c01180bd0c79008e04b8f471f9a407c7f78f971cae01fcb2481a9055227d200bc00d004200440d680d10046015c2448487031a00fc054803b002e066400c962d24d627840808d670bfe03ac2c280990321008e01080d1012a0034008819902de008c11a818d0015008e80f813920510036068802b004200340228095011e58b40368023046a138c272802f0282397c7568fdb20de020c80080ef10bd00be83b8e631fba3ee4759900724e2174490d4023801a06342728021008a023c036962d00560034008808709c600ec0118581026204bc0178e171d16018c09b8141244a024a017c16b207202347e64023805e3ab4011906e805f02140b3402b804200bc272802a805f03441178094805700340c6808501a2008404a8233001a138c015953d205100ae0b3814102a500360109385000e011400880d109c60414272871f026a04a413980570eee215401d800d007204bc38480da8043008401785750056139493f819e805701a401080d10056001c03f86b9030e195c4f0402b805e008400380110056030401880bb0d72175c10f81c7030e05b46ee81751b764e7427384f103a20c4c02c8db7053e02743d485a70d6a0ee2017c021000e079401780688063064c6f7402f80420414068806509ca00ac23a8056805700440968052804300842f08144804300440158de91bde00842eb85d30baa36ec6fc818f092213c4189809c804300ac6f78de90042088a015c0110286418405084e51d5a00ac83880210bae2ef47ed40218042209a015c0bb004306340424019a626070a008c02f1e06004477e802b01f6119c0038cdb00323674010813d007a3bcc0828e21104e11fc35c82d51bfe175c0278f0b00a23b740ed8ed8803303440178f030056004477e804d046a3bac07d8ee5000e041435c8ec5012e3c2c1f28019125e0552017c0111dfa00ac07d8cdb020a04ec23a8ef28057067400880091df900860088efd000e17f2008c0111de6126c0ce80210286367406884e3009206347868085046a02ec77586ff1e1d00860ce81411e05004624d840900960044233805508b23674018802b0be6016c010802f00f63c2c76c875b021e) (ReplayFast.packedGroup 4 0x33a0004002800b000600240d34003800e01fc06582730076002c002931300ae000c88d800d14ae280c1ab824a801b001c002800b04e6000c0088327008e0eb4089911b22564c1c03f80cb00761b8c9898057004a186c29c8081001e00a44f8853d01aa0084730940c801701f4003800d002629d400280d100ae1b8c012807f223e0eec05685ff1492033c4868a59033627d4097925b006e225444b86c5101e20ac392861114da002c60f4013801a00140688057004a14e4040823c801b001c00280d100ae01fc0ce8273019600ec1ac802c80171464a76400580160f7c0ce8065001a09cc00280d10bfe0054009801d06b21bd4048836f1ba240ec80e826302ee409a006c2730076067406880a4800b001c002819d00fe032c00580d1001a059c4f081f72126027a006c007000a15340ce807f0196002c1ef801b01a20d6400681bf0cea424c00f82a9073e0eac0af952f03c643bc52f8a3d024e031c36d86510156548c16d4005800e067403f80cb001603444e789fb06b205f407b8073003e076400280c3224a27aa005c19d004e008c0ce80af06c2002c1318096801709cc01d86e3015e0d84032800b002e00040448065004200ba005c0af006200cc003818300324c4c00580bb0056428c25840338002106c26d84790265)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40666 : (runProg 6 (evenMask 217) (s40666,get4 s40666 0) p40666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s40666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R (R Z7666 u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4780 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1658 u80 80) u88 88),Z5603,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2681,(R Z6932 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3868,(R Z7847 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1158,(R (R Z4866 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨Z2844,Z7202,Z2844,Z2844⟩⟩,⟨⟨(R Z480 u14 14),Z4196,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1359,(R Z5004 u103 103),Z1359,Z1359⟩,⟨(R Z2241 u99 99),Z6380,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3061 60),Z7386,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4432,Z594,Z594⟩,⟨(R u29 Z1475 29),(R Z5352 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2512 113),(R Z6709 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z7502 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7706,(R u65 Z30 65)⟩,⟨Z988,(R (R Z4801 u8 8) u72 72),Z988,Z988⟩,⟨(R u35 Z1772 35),Z5668,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨Z2752,(R Z7068 u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3976 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R Z4921 u20 20),Z1200,Z1200⟩,⟨Z2033,Z6164,Z2033,Z2033⟩,⟨Z2874,Z7249,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z502 78),(R Z4254 u20 20),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1389,Z5052,Z1389,Z1389⟩,⟨(R u45 Z2303 45),(R Z6452 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u110 110),(R Z7408 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4530,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1504 29),(R Z5386 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z6783 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,Z7529,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7744,(R u65 Z63 65)⟩,⟨Z1042,(R (R Z4821 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1831,(R Z5764 u103 103),Z1831,Z1831⟩,⟨Z2778,Z7093,Z2778,Z2778⟩⟩,⟨⟨Z292,(R (R Z4012 u8 8) u72 72),Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z4944 u20 20) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R Z6232 u64 64),Z2070,Z2070⟩,⟨(R u113 Z2939 113),(R Z7302 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z536,Z4314,Z536,Z536⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6525,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3316 u124 124),(R Z7436 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z784,(R Z4636 u103 103),Z784,Z784⟩,⟨(R u29 Z1555 29),Z5444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R Z6821 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3543,(R Z7563 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3821,(R Z7807 u64 64),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1116,(R (R Z4843 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z6000,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2803,Z7158,Z2803,Z2803⟩⟩,⟨⟨(R Z347 u72 72),Z4054,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,Z4977,Z1342,Z1342⟩,⟨(R u106 Z2171 106),(R (R Z6304 u80 80) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7335 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z563,Z4374,Z563,Z563⟩,⟨Z1444,Z5305,Z1444,Z1444⟩,⟨(R u108 Z2466 108),Z6656,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3355,(R (R Z7478 u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z901,(R (R (R Z4743 u8 8) u72 72) u103 103),Z901,Z901⟩,⟨Z1611,Z5538,Z1611,Z1611⟩,⟨Z2628,Z6858,Z2628,Z2628⟩,⟨Z3589,(R Z7626 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3647,(R Z7678 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z962,(R (R (R Z4786 u8 8) u20 20) u72 72),Z962,Z962⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u113 Z2714 113),Z6951,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,Z3876,(R Z7852 u64 64),Z183⟩,⟨Z1172,(R (R Z4872 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1972 u110 110),(R Z6100 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2852,Z7209,Z2852,Z2852⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4206,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1370,Z5015,Z1370,Z1370⟩,⟨(R u108 Z2273 108),Z6396,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7393,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4448,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1485 93),(R Z5363 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R Z6749 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R Z7509 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7711 u64 64),Z35⟩,⟨Z1023,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1023,Z1023⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5681 u103 103),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨Z2762,(R Z7078 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,Z4925,Z1216,Z1216⟩,⟨Z2041,Z6180,Z2041,Z2041⟩,⟨Z2883,Z7267,Z2883,Z2883⟩⟩,⟨⟨Z513,(R Z4264 u20 20),Z513,Z513⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7415 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z729,(R Z4558 u103 103),Z729,Z729⟩,⟨(R u93 Z1527 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z6789 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7542,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7754,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,(R Z5826 u103 103),Z1856,Z1856⟩,⟨Z2783,(R Z7106 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z314,(R (R (R Z4020 u8 8) u72 72) u103 103),Z314,Z314⟩,⟨Z1304,Z4957,Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6248 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u60 Z2957 60),(R Z7308 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z545,Z4328,Z545,Z545⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6548,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3320,(R Z7445 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4702,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u29 Z1565 29),(R Z5465 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6831,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3550,(R (R Z7577 u64 64) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R Z7811 u64 64),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z4849 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨Z2810,(R Z7169 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4062,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1346,Z4982,Z1346,Z1346⟩,⟨(R u106 Z2182 106),(R Z6328 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3009 60),Z7351,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4382,Z567,Z567⟩,⟨Z1451,(R Z5315 u20 20),Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6672 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3366,(R (R Z7482 u64 64) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4749 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1628 u64 64),Z5553,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2660,(R Z6862 u64 64),Z2660,Z2660⟩,⟨Z3613,(R Z7635 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7683 u88 88),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z4790 u8 8) u20 20) u72 72),Z970,Z970⟩,⟨(R Z1735 u33 33),Z5645,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2734,Z7029,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1191,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1191,Z1191⟩,⟨(R u35 Z1983 35),Z6120,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R Z2861 u64 64),(R Z7230 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4216,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1377,Z5024,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6412,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3158,(R Z7398 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z611 108),Z4476,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1490 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R Z6763 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7514,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7726 u64 64),(R u1 Z39 1)⟩,⟨Z1030,(R (R Z4811 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨Z2769,(R Z7083 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z3994 u8 8) u72 72),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4929 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2051,Z6192,Z2051,Z2051⟩,⟨(R Z2892 u88 88),Z7281,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z522,(R Z4277 u20 20),Z522,Z522⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R Z6488 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3304,(R (R Z7422 u64 64) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z767,Z4576,Z767,Z767⟩,⟨(R u93 Z1531 93),Z5421,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,Z7552,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R Z7762 u64 64),(R u65 Z71 65)⟩,⟨Z1091,(R (R Z4832 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1860,Z5964,Z1860,Z1860⟩,⟨Z2787,(R Z7116 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z318,(R (R Z4029 u8 8) u72 72),Z318,Z318⟩,⟨Z1322,Z4967,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6272,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2979,Z7314,Z2979,Z2979⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R u60 Z1423 60),(R Z5260 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,(R (R Z7452 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4735 u8 8) u20 20) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5510,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6837,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3566,Z7592,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7817 u64 64),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z4854 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,(R Z6044 u80 80),Z1946,Z1946⟩,⟨(R Z2835 u127 127),Z7183,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z4991,Z1350,Z1350⟩,⟨(R u35 Z2209 35),(R Z6341 u80 80),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7357,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4402,Z573,Z573⟩,⟨(R Z1463 u124 124),(R Z5322 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2498 49),Z6684,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3376,(R (R Z7487 u64 64) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z922,(R (R Z4771 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1632 u64 64),(R Z5562 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2670,Z6874,Z2670,Z2670⟩,⟨Z3617,(R Z7644 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7689,(R u65 Z26 65)⟩,⟨Z983,(R (R (R Z4795 u8 8) u20 20) u72 72),Z983,Z983⟩,⟨Z1751,Z5658,Z1751,Z1751⟩,⟨Z2743,Z7054,Z2743,Z2743⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R Z1196 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z6140,Z2001,Z2001⟩,⟨Z2868,(R (R Z7237 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z497 78),Z4232,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1383,(R Z5034 u103 103),Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6436,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7403 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4506,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5380 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3472,Z7523,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7731 u64 64),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),(R (R Z4816 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1824 35),Z5719,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2774,Z7089,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4002 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1260 29),(R Z4939 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2055 u8 8),Z6216,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2927 113),(R Z7292 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,(R Z4294 u20 20),Z530,Z530⟩,⟨Z1407,Z5222,Z1407,Z1407⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7430 u80 80) u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4608,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z5433,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6810,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3533,(R Z7556 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7768 u64 64),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z4838 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u108 Z1864 108),Z5980,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2796 63),Z7146,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4034 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1330,(R Z4971 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z6288,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z7319 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,Z4356,Z559,Z559⟩,⟨(R u60 Z1432 60),Z5283,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6616,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3339,(R Z7466 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z6843,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3581,Z7608,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R Z7842 u64 64),(R Z163 u8 8)⟩,⟨(R Z1147 u88 88),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z6060,Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7194 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z4996,Z1355,Z1355⟩,⟨(R u108 Z2221 108),(R Z6356 u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7373,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z582,Z4422,Z582,Z582⟩,⟨(R u29 Z1469 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3386,Z7491,Z3386,Z3386⟩⟩,⟨⟨Z931,(R (R Z4775 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1654 u88 88),Z5588,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2677,(R Z6880 u64 64),Z2677,Z2677⟩,⟨Z3632,(R Z7662 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7673 u88 88),(R u1 Z4 1)⟩,⟨(R Z957 u20 20),(R (R Z4782 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5609 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z6934 u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z175,Z3873,(R Z7848 u64 64),Z175⟩,⟨Z1161,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1161,Z1161⟩,⟨Z1966,Z6088,Z1966,Z1966⟩,⟨Z2846,(R Z7203 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4198,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1360,Z5008,Z1360,Z1360⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6384,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u60 Z3067 60),(R Z7387 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4434,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1477 29),(R Z5353 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R Z6712 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R Z7504 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7707,(R u65 Z31 65)⟩,⟨Z1017,(R (R Z4802 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u35 Z1773 35),Z5670,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2754,(R Z7069 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3981 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1203,Z4922,Z1203,Z1203⟩,⟨Z2035,(R Z6168 u64 64),Z2035,Z2035⟩,⟨Z2877,Z7251,Z2877,Z2877⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4256 u20 20),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1390,(R Z5194 u20 20),Z1390,Z1390⟩,⟨(R u45 Z2305 45),(R Z6456 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3208 u110 110),(R Z7409 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4532,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1505 29),(R Z5388 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R Z6785 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7530 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z7745,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R Z4822 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨Z2780,(R Z7094 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4014 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1292 93),(R Z4948 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,(R Z6236 u80 80),Z2073,Z2073⟩,⟨Z2942,(R Z7305 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z539,Z4318,Z539,Z539⟩,⟨Z1412,Z5233,Z1412,Z1412⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R Z7439 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z787,(R Z4642 u103 103),Z787,Z787⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6823 u88 88),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3545,(R Z7566 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7808,(R u1 Z102 1)⟩,⟨Z1117,(R (R Z4844 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z6008,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2804 63),(R Z7162 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4057 u20 20),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,Z4979,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6308 u80 80),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7341 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z564,Z4376,Z564,Z564⟩,⟨Z1445,Z5308,Z1445,Z1445⟩,⟨(R u108 Z2467 108),Z6660,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3357,(R Z7479 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4745 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1620,Z5540,Z1620,Z1620⟩,⟨(R u60 Z2633 60),Z6859,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3591,Z7628,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7679 u88 88),(R u65 Z19 65)⟩,⟨Z967,(R (R (R Z4787 u8 8) u20 20) u72 72),Z967,Z967⟩,⟨Z1731,(R Z5627 u103 103),Z1731,Z1731⟩,⟨(R u113 Z2719 113),Z6956,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z187,Z3877,Z187,Z187⟩,⟨Z1186,(R (R Z4874 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1974 u110 110),Z6108,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2853,(R Z7226 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z486 78),Z4208,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1374,Z5017,Z1374,Z1374⟩,⟨(R u108 Z2275 108),(R Z6400 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨(R u93 Z1486 93),(R Z5364 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z6752 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7510 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7721,(R u1 Z36 1)⟩,⟨Z1024,(R (R Z4807 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5683 u103 103),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨Z2763,(R Z7080 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z3990 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4926,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨(R Z2888 u88 88),Z7270,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z517,(R Z4266 u20 20),Z517,Z517⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨(R u109 Z2320 109),(R Z6480 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7418 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z747,(R Z4560 u103 103),Z747,Z747⟩,⟨(R u93 Z1528 93),(R Z5403 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z6791 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,Z7543,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z7757,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,(R Z5828 u103 103),Z1857,Z1857⟩,⟨Z2784,(R Z7107 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z315,(R (R Z4025 u8 8) u72 72),Z315,Z315⟩,⟨Z1307,(R Z4958 u103 103),Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),Z6252,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u60 Z2959 60),Z7309,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,Z4330,Z550,Z550⟩,⟨(R u60 Z1417 60),(R Z5250 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2397 45),Z6552,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3323,(R Z7447 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z802 u8 8),Z4714,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5469,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3551,Z7586,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,Z7813,(R u65 Z116 65)⟩,⟨Z1138,(R (R Z4850 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨Z2817,(R Z7173 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z352 u103 103),Z4065,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z4983 u103 103),Z1347,Z1347⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6332 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3012 63),(R Z7352 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z568,Z4384,Z568,Z568⟩,⟨Z1453,(R Z5317 u20 20),Z1453,Z1453⟩,⟨(R u49 Z2490 49),Z6676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R Z7484 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z908,(R (R (R Z4768 u8 8) u20 20) u72 72),Z908,Z908⟩,⟨(R Z1629 u64 64),Z5557,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2661,Z6869,Z2661,Z2661⟩,⟨Z3614,(R Z7640 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R (R Z7684 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z971,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z971,Z971⟩,⟨(R (R Z1736 u33 33) u42 42),Z5653,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2736,Z7039,Z2736,Z2736⟩⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨Z1192,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨(R u35 Z1984 35),(R Z6124 u88 88),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R Z2864 u64 64),(R Z7232 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4218,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1380,Z5025,Z1380,Z1380⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6420,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7399 u80 80) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4492,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5376 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z6764 u80 80),Z2522,Z2522⟩,⟨Z3465,Z7516,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7728,(R u1 Z40 1)⟩,⟨Z1031,(R (R Z4813 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u35 Z1819 35),Z5700,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2771,Z7084,Z2771,Z2771⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3996 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4933,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2052 u8 8),Z6196,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2893,(R Z7282 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z525,(R Z4280 u20 20),Z525,Z525⟩,⟨Z1403,(R Z5214 u103 103),Z1403,Z1403⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6492 u64 64) u88 88),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3305,(R (R Z7423 u80 80) u88 88),Z3305,Z3305⟩⟩,⟨⟨Z768,Z4584,Z768,Z768⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5423 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,Z7553,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7763,Z88⟩,⟨Z1095,(R (R Z4833 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z1861 108),Z5968,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u63 Z2789 63),(R (R Z7117 u64 64) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z320,(R (R Z4030 u8 8) u72 72),Z320,Z320⟩,⟨Z1323,Z4968,Z1323,Z1323⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6276,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2989 106),Z7316,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z556,(R Z4340 u103 103),Z556,Z556⟩,⟨Z1425,(R Z5269 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R Z7462 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4736 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R Z6838 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,Z7593,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7833,(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R Z4855 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R Z2836 u103 103),(R Z7187 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z4992,Z1351,Z1351⟩,⟨(R Z2212 u44 44),(R Z6344 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7361 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z576,Z4406,Z576,Z576⟩,⟨(R Z1464 u124 124),(R Z5328 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6688 u64 64),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3378,(R (R Z7488 u64 64) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z926,(R (R Z4772 u8 8) u72 72),Z926,Z926⟩,⟨Z1639,(R Z5564 u103 103),Z1639,Z1639⟩,⟨Z2673,Z6876,Z2673,Z2673⟩,⟨Z3618,(R Z7646 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7691,(R u65 Z27 65)⟩,⟨Z984,(R (R (R Z4797 u8 8) u20 20) u72 72),Z984,Z984⟩,⟨(R u106 Z1756 106),Z5661,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2748,Z7064,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6148,Z2030,Z2030⟩,⟨Z2869,Z7238,Z2869,Z2869⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4234,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1384,Z5043,Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R Z7405 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u78 Z714 78),Z4508,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5382 u20 20) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2526 49),Z6775,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7525,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7732 u64 64),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R (R Z4817 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1825 35),(R Z5728 u103 103),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2775,Z7090,Z2775,Z2775⟩⟩,⟨⟨Z283,(R (R Z4004 u8 8) u72 72),Z283,Z283⟩,⟨(R u29 Z1261 29),(R Z4940 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2056 u8 8),Z6220,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2928 113),(R Z7293 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R Z4300 u20 20),Z531,Z531⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨Z2382,Z6516,Z2382,Z2382⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7431 u80 80) u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4614,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5434,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2558 113),(R Z6817 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,Z7559,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3816,Z7803,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1108,(R (R Z4839 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1867 u99 99),(R Z5984 u88 88),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2797,Z7148,Z2797,Z2797⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4036 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1335,Z4973,Z1335,Z1335⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6292 u64 64),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨Z560,Z4362,Z560,Z560⟩,⟨(R Z1434 u20 20),(R Z5286 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2459 u64 64),Z6620,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3351,(R (R Z7467 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4740 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z6845,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3583,(R Z7611 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3863,Z7844,(R (R Z164 u8 8) u20 20)⟩,⟨Z1148,(R (R Z4862 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨Z2840,(R Z7197 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),Z4116,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,Z5000,Z1356,Z1356⟩,⟨(R u108 Z2222 108),Z6360,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3051 u127 127),Z7375,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4426,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1470 29),(R Z5340 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),(R Z6700 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,Z7493,Z3388,Z3388⟩⟩,⟨⟨Z932,(R (R (R Z4776 u8 8) u72 72) u103 103),Z932,Z932⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2678 u124 124),(R Z6882 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3633,(R Z7663 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7674 u88 88),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4784 u8 8) u20 20) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5615,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6941 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z176,Z3874,Z7849,Z176⟩,⟨Z1167,(R (R Z4870 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨Z2847,Z7205,Z2847,Z2847⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4200,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1368,Z5010,Z1368,Z1368⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6388,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7390,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,(R Z4438 u103 103),Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5355 u20 20) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),Z6746,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R Z7506 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7708,(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4803 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u35 Z1783 35),(R Z5672 u103 103),(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨Z2755,(R (R Z7070 u80 80) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3982 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z4923,Z1205,Z1205⟩,⟨Z2036,Z6172,Z2036,Z2036⟩,⟨Z2878,Z7252,Z2878,Z2878⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4258 u20 20),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1391,(R Z5198 u20 20),Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6464 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3209 u110 110),(R (R Z7410 u64 64) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4546,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1507 29),(R (R Z5391 u20 20) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R Z6787 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7540,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,Z7746,(R u65 Z65 65)⟩,⟨Z1065,(R (R Z4824 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨Z2781,Z7099,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4016 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z4952,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6240,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2946,(R (R Z7306 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z543,Z4322,Z543,Z543⟩,⟨Z1413,Z5238,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6532 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3318,(R Z7442 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z796,(R Z4644 u103 103),Z796,Z796⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5448,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,(R Z7570 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3824,Z7809,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1119,(R (R Z4845 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1920 u103 103),Z6012,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4058 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6312 u80 80),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7342 u64 64) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,Z4377,Z565,Z565⟩,⟨Z1447,(R Z5313 u20 20),Z1447,Z1447⟩,⟨Z2469,Z6664,Z2469,Z2469⟩,⟨Z3359,(R Z7480 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4746 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1623,(R Z5543 u103 103),Z1623,Z1623⟩,⟨(R u60 Z2645 60),Z6860,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3594,(R Z7629 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7680 u88 88),(R u65 Z20 65)⟩,⟨Z968,(R (R (R Z4788 u8 8) u20 20) u72 72),Z968,Z968⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z5630 u103 103),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2726 113),(R Z6979 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1187,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨(R Z1975 u110 110),(R Z6112 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2856,(R Z7227 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z488,Z4210,Z488,Z488⟩,⟨Z1375,(R Z5021 u103 103),Z1375,Z1375⟩,⟨(R u108 Z2277 108),(R Z6404 u88 88),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z606 108),Z4454,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1488 93),(R Z5371 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R (R Z7511 u64 64) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7722 u64 64),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4808 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5685 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨Z2764,(R (R Z7081 u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z247,(R (R Z3992 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1223 u20 20),Z4927,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2044,(R Z6185 u88 88),Z2044,Z2044⟩,⟨(R Z2889 u88 88),(R Z7271 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z518,(R Z4274 u20 20),Z518,Z518⟩,⟨Z1396,Z5210,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z6484 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7419 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z748,Z4568,Z748,Z748⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5418,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2551 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3503,Z7544,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R Z7758 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z5956,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2785,(R Z7110 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z316,(R (R Z4026 u8 8) u72 72),Z316,Z316⟩,⟨Z1316,Z4962,Z1316,Z1316⟩,⟨(R (R Z2107 u33 33) u42 42),Z6256,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u60 Z2961 60),Z7310,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z551,Z4332,Z551,Z551⟩,⟨Z1419,Z5256,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6556,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3325,(R Z7449 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4716,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1567 29),Z5471,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6834,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3563,(R Z7587 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7814 u64 64),(R u65 Z117 65)⟩,⟨Z1140,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1940,(R Z6028 u64 64),Z1940,Z1940⟩,⟨Z2820,Z7174,Z2820,Z2820⟩⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,⟨Z1348,Z4986,Z1348,Z1348⟩,⟨Z2189,(R Z6336 u80 80),Z2189,Z2189⟩,⟨Z3015,Z7354,Z3015,Z3015⟩⟩,⟨⟨Z570,Z4386,Z570,Z570⟩,⟨Z1456,(R Z5318 u20 20),Z1456,Z1456⟩,⟨(R u49 Z2491 49),Z6680,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R (R Z7485 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z920,(R (R Z4769 u8 8) u72 72),Z920,Z920⟩,⟨(R Z1630 u64 64),(R Z5560 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2664,Z6872,Z2664,Z2664⟩,⟨Z3615,(R Z7641 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R Z7685 u88 88),(R u65 Z24 65)⟩,⟨Z979,(R (R (R Z4793 u8 8) u20 20) u72 72),Z979,Z979⟩,⟨(R (R Z1737 u33 33) u42 42),Z5654,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨Z2738,(R Z7041 u88 88),Z2738,Z2738⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,(R (R Z4889 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1987,Z6128,Z1987,Z1987⟩,⟨(R Z2865 u64 64),(R Z7235 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4220,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,(R Z5030 u103 103),Z1381,Z1381⟩,⟨(R u108 Z2286 108),Z6428,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4494,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5377 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z6766,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3469,Z7520,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨Z1035,(R (R Z4814 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u35 Z1821 35),Z5715,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2772,Z7085,Z2772,Z2772⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z3998 u8 8) u72 72),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1254,Z4935,Z1254,Z1254⟩,⟨(R Z2053 u8 8),Z6204,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u49 Z2895 49),Z7285,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z528,(R (R Z4282 u20 20) u103 103),Z528,Z528⟩,⟨Z1404,Z5218,Z1404,Z1404⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,(R (R Z7426 u80 80) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4592 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5427,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z6802,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7554,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z7765 u64 64),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4834 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u108 Z1862 108),(R Z5972 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2794,Z7124,Z2794,Z2794⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4032 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1327,Z4969,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6280,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7317,Z2990,Z2990⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R u60 Z1426 60),Z5279,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3333,(R Z7463 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4737 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z7606,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z7835,Z141⟩,⟨(R Z1145 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7188 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z4993,Z1353,Z1353⟩,⟨(R u108 Z2218 108),(R (R Z6348 u64 64) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7371,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4408,Z577,Z577⟩,⟨(R Z1465 u124 124),(R Z5329 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,(R Z7489 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z927,(R (R Z4773 u8 8) u72 72),Z927,Z927⟩,⟨Z1645,Z5577,Z1645,Z1645⟩,⟨(R Z2675 u124 124),(R Z6877 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3619,(R (R Z7651 u64 64) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,Z7695,(R u65 Z28 65)⟩,⟨Z985,(R (R Z4799 u8 8) u72 72),Z985,Z985⟩,⟨Z1761,(R Z5664 u103 103),Z1761,Z1761⟩,⟨Z2749,Z7066,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),(R (R Z4896 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z6152,Z2031,Z2031⟩,⟨Z2871,Z7243,Z2871,Z2871⟩⟩,⟨⟨(R u106 Z500 106),Z4246,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1385,Z5047,Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3199,(R Z7406 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4520,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),(R Z5384 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z6778 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z7527,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7742,(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1828 35),(R Z5753 u103 103),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2776,Z7091,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4006 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1281 93),(R Z4941 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6224,Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R Z7296 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z533,(R Z4306 u20 20),Z533,Z533⟩,⟨Z1409,Z5226,Z1409,Z1409⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7432 u80 80) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z776 u77 77),Z4616,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1553,(R Z5435 u103 103),Z1553,Z1553⟩,⟨Z2575,(R Z6818 u88 88),Z2575,Z2575⟩,⟨Z3538,(R Z7560 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,Z7804,(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4840 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u45 Z1873 45),Z5988,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2801 63),Z7150,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z340,(R (R Z4042 u8 8) u72 72),Z340,Z340⟩,⟨Z1336,Z4974,Z1336,Z1336⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6296 u80 80),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7331 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z561,Z4364,Z561,Z561⟩,⟨Z1440,(R Z5288 u103 103),Z1440,Z1440⟩,⟨(R (R Z2460 u44 44) u64 64),Z6624,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3352,(R Z7474 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z883,(R (R Z4741 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R Z6847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3585,(R Z7622 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,(R Z7845 u64 64),(R Z165 u20 20)⟩,⟨Z1154,(R (R Z4863 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1960,Z6072,Z1960,Z1960⟩,⟨Z2841,(R Z7200 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4190 u20 20),Z459,Z459⟩,⟨Z1357,Z5002,Z1357,Z1357⟩,⟨(R u108 Z2225 108),Z6364,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3054 60),(R Z7376 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z591 u44 44),Z4428,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1473 29),(R Z5341 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),Z6704,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3390,Z7495,Z3390,Z3390⟩⟩,⟨⟨Z933,(R (R Z4778 u8 8) u72 72),Z933,Z933⟩,⟨(R (R Z1656 u80 80) u88 88),Z5598,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2679 u124 124),(R Z6883 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3635,(R Z7664 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R (R Z7677 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R Z6944 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z177,Z3875,(R Z7851 u64 64),Z177⟩,⟨Z1170,(R (R Z4871 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1971 u110 110),Z6096,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2850,Z7207,Z2850,Z2850⟩⟩,⟨⟨(R Z483 u42 42),Z4202,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1369,(R Z5013 u103 103),Z1369,Z1369⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6392,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7391 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4446,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1484 93),(R Z5357 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R Z7508 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7710,(R u65 Z34 65)⟩,⟨Z1019,(R (R Z4804 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5674,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨Z2757,(R Z7074 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3984 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1210,Z4924,Z1210,Z1210⟩,⟨Z2038,(R Z6176 u80 80),Z2038,Z2038⟩,⟨Z2880,Z7266,Z2880,Z2880⟩⟩,⟨⟨Z512,(R Z4262 u20 20),Z512,Z512⟩,⟨Z1393,(R (R Z5200 u20 20) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2318 109),(R Z6472 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7411 u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨(R u29 Z1509 29),(R (R Z5393 u20 20) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z6788 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7541,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7747 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1855 108),Z5805,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2782,Z7105,Z2782,Z2782⟩⟩,⟨⟨Z300,(R (R (R Z4017 u8 8) u72 72) u103 103),Z300,Z300⟩,⟨(R u93 Z1299 93),Z4955,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6244,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u60 Z2950 60),Z7307,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z544,Z4324,Z544,Z544⟩,⟨Z1414,Z5248,Z1414,Z1414⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7443 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4686,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z6829,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,(R Z7576 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3825,Z7810,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1127,(R (R Z4847 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u63 Z2807 63),Z7168,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4060 u20 20),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1345,Z4981,Z1345,Z1345⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6320 u80 80),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u60 Z3007 60),Z7349,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z566,Z4378,Z566,Z566⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨(R u108 Z2478 108),Z6668,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3363,(R Z7481 u80 80),Z3363,Z3363⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4747 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1627,Z5547,Z1627,Z1627⟩,⟨(R Z2651 u20 20),Z6861,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3596,Z7630,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R (R Z7681 u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z4789 u8 8) u20 20) u72 72),Z969,Z969⟩,⟨(R (R Z1734 u33 33) u42 42),Z5638,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨Z2731,Z7010,Z2731,Z2731⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1190,Z1190⟩,⟨(R Z1976 u110 110),Z6116,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,(R Z7228 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z489 106),Z4212,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1376,Z5023,Z1376,Z1376⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6408,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7397 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 Z607 108),Z4462,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1489 93),(R Z5373 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),Z6759,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7512,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7725,(R u1 Z38 1)⟩,⟨Z1029,(R (R Z4809 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5693,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2768,Z7082,Z2768,Z2768⟩⟩,⟨⟨Z266,(R (R Z3993 u8 8) u72 72),Z266,Z266⟩,⟨(R (R Z1224 u8 8) u20 20),Z4928,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2047,(R Z6188 u88 88),Z2047,Z2047⟩,⟨(R Z2891 u88 88),Z7278,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z519,(R Z4276 u20 20),Z519,Z519⟩,⟨Z1400,Z5212,Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R Z6485 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7421 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z750,Z4574,Z750,Z750⟩,⟨(R u93 Z1530 93),Z5420,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z6794 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R Z7545 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,Z7761,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1859 108),Z5960,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2786,(R Z7114 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z317,(R (R Z4028 u8 8) u72 72),Z317,Z317⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6264,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2978 106),Z7312,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨(R u60 Z1420 60),Z5259,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z7451 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4734 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5475,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2590 49),Z6835,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R Z7816 u64 64),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R (R Z4853 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6036,Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),Z7177,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z4987,Z1349,Z1349⟩,⟨(R u35 Z2203 35),(R Z6340 u80 80),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u63 Z3018 63),Z7356,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z571,(R Z4392 u103 103),Z571,Z571⟩,⟨(R Z1462 u124 124),(R (R Z5319 u20 20) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2494 49),Z6681,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3375,(R Z7486 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z921,(R (R Z4770 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1631 u64 64),(R Z5561 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2667,(R Z6873 u64 64),Z2667,Z2667⟩,⟨Z3616,(R (R Z7642 u64 64) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R (R Z7686 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z980,(R (R (R Z4794 u8 8) u20 20) u72 72),Z980,Z980⟩,⟨(R u106 Z1749 106),Z5657,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2742,(R Z7052 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1195 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u35 Z1996 35),Z6132,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2867,(R Z7236 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z496 78),(R Z4222 u103 103),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1382,(R Z5032 u103 103),Z1382,Z1382⟩,⟨(R (R u108 Z2293 108) u124 124),Z6432,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7401 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4498,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5378 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),Z6768,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3471,(R Z7521 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7730,(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R (R Z4815 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1822 35),(R Z5717 u103 103),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2773,Z7087,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4000 u8 8) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1255 29),(R Z4938 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2054 u8 8),Z6212,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u113 Z2921 113),(R Z7286 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,(R (R Z4284 u20 20) u103 103),Z529,Z529⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6504,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3310,(R (R Z7429 u80 80) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4606,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5429,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7555,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R Z7767 u64 64),(R u1 Z90 1)⟩,⟨Z1106,(R (R Z4836 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1863,Z5976,Z1863,Z1863⟩,⟨(R u63 Z2795 63),(R Z7127 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4033 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1329,Z4970,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2991 106),Z7318,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z558,Z4354,Z558,Z558⟩,⟨(R u60 Z1429 60),Z5281,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6612,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3335,(R Z7464 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4738 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,Z7607,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3860,(R Z7841 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1146,(R (R Z4859 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1954,(R Z6056 u88 88),Z1954,Z1954⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7191 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R Z4994 u103 103),Z1354,Z1354⟩,⟨(R u108 Z2219 108),Z6352,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3049 u124 124),Z7372,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,Z4414,Z579,Z579⟩,⟨(R u29 Z1468 29),(R Z5330 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z6693,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨Z930,(R (R Z4774 u8 8) u72 72),Z930,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),Z5587,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2676 u124 124),Z6879,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3620,(R Z7661 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7696 u64 64),(R u65 Z29 65)⟩,⟨Z986,(R (R Z4800 u8 8) u72 72),Z986,Z986⟩,⟨(R u35 Z1770 35),Z5666,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2750,(R Z7067 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z218,(R (R Z3974 u8 8) u72 72),Z218,Z218⟩,⟨(R Z1199 u88 88),(R (R Z4899 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z6156,Z2032,Z2032⟩,⟨Z2872,(R Z7247 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u106 Z501 106),Z4248,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1388,Z5049,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z6448 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3205 u110 110),(R Z7407 u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4522 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1502 29),(R Z5385 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z6782 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z7528,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7743,(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R (R Z4820 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,(R Z5762 u103 103),Z1830,Z1830⟩,⟨Z2777,Z7092,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4008 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1286 93),(R Z4942 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z6228,Z2068,Z2068⟩,⟨(R u113 Z2934 113),(R Z7299 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z534,(R Z4308 u20 20),Z534,Z534⟩,⟨Z1410,(R Z5227 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z783,(R Z4628 u103 103),Z783,Z783⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z6819 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z7562,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,Z7806,(R u1 Z100 1)⟩,⟨Z1114,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5992,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2802 63),(R Z7151 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z343,(R (R Z4044 u8 8) u72 72),Z343,Z343⟩,⟨Z1337,Z4975,Z1337,Z1337⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6300 u80 80),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u60 Z3003 60),(R Z7332 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z562,Z4370,Z562,Z562⟩,⟨Z1441,(R Z5290 u103 103),Z1441,Z1441⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6628 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3353,(R Z7477 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z900,(R (R Z4742 u8 8) u72 72),Z900,Z900⟩,⟨Z1606,(R Z5534 u103 103),Z1606,Z1606⟩,⟨(R Z2626 u99 99),Z6857,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3586,Z7625,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3866,Z7846,(R (R Z166 u8 8) u20 20)⟩,⟨Z1155,(R (R Z4864 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨Z2843,(R (R Z7201 u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z473,Z4194,Z473,Z473⟩,⟨Z1358,Z5003,Z1358,Z1358⟩,⟨Z2231,Z6372,Z2231,Z2231⟩,⟨(R u60 Z3056 60),Z7383,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4430,Z593,Z593⟩,⟨(R u29 Z1474 29),(R Z5342 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),(R Z6708 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,(R Z7501 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z934,(R (R Z4779 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2680 u124 124),(R Z6931 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3639,(R Z7665 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40666 ok40666)
