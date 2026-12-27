import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371729710346070769708) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8560172030501967134728) (lf 1368103) (lf 1368103)) (lf 1008921229187940496) (lf 3318163)) (node (node (lf 10268778631) (lf 1753174) (lf 10268778631) (lf 10268778631)) (node (lf 35737416622125) (lf 16509747248) (lf 35737416622125) (lf 35737416622125)) (lf 1728715) (lf 3195205)) (node (node (lf 711647915559436422) (lf 137998776074262) (lf 711647915559436422) (lf 711647915559436422)) (lf 1581245) (lf 16443547845) (lf 3383707)) (node (node (lf 118207768879251) (lf 108862053597232) (lf 118207768879251) (lf 118207768879251)) (lf 57729259986953) (lf 1990771) (lf 112160387203096))) (node (node (node (lf 4630585349) (lf 7379517380278345973806) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 6051207674188580175886) (lf 15637733513) (lf 15637733513)) (lf 1531287650685304852) (lf 3326223)) (node (node (lf 7453250302387237781643) (lf 738675560435449868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443023509) (lf 17181491270) (lf 16443023509) (lf 16443023509)) (lf 8523604055) (lf 3359067)) (node (node (lf 10035389090457605750796) (lf 2056248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953575607) (lf 15638257863) (lf 7527046280379342618640)) (node (node (lf 1253401) (lf 138004682096696) (lf 1253401) (lf 1253401)) (lf 114912455598217) (lf 2023543) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 9371900848231422787630) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 90170020102166) (lf 15772016811) (lf 15772016811)) (lf 16577650887) (lf 3195173)) (node (node (lf 112711552835723) (lf 698140415144149006) (lf 112711552835723) (lf 112711552835723)) (node (lf 855784546461073558) (lf 7305658340891777351716) (lf 855784546461073558) (lf 855784546461073558)) (lf 17248821457) (lf 3211625)) (node (node (lf 12013723795) (lf 747687708499165220) (lf 12013723795) (lf 12013723795)) (lf 140750441922748) (lf 1908937) (lf 7379562399781945344016)) (node (node (lf 1269907) (lf 1130534361642156102) (lf 1269907) (lf 1269907)) (lf 44535388872717) (lf 17249001717) (lf 9371909845535072895004))) (node (node (node (lf 10134610055) (lf 112163071557696) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 107763145932836) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1745049) (lf 3309873)) (node (node (lf 7527046286980976582788) (lf 1107970730014720014) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1564843) (lf 1153056757691367492) (lf 1564843) (lf 1564843)) (lf 7852597349) (lf 3211639)) (node (node (lf 14295441557) (lf 1130512369261789222) (lf 14295441557) (lf 14295441557)) (lf 1630279) (lf 130307497500845) (lf 85772107743256)) (node (node (lf 999903581552459926) (lf 82472499068936) (lf 999903581552459926) (lf 999903581552459926)) (lf 130306960629901) (lf 141304358953199) (lf 109961766567966)))) (node (node (node (node (lf 1161938600137375748) (lf 100067101294636) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114368627269638) (lf 8560226073697495678984) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1008921229187940496) (lf 3514795)) (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (node (lf 1369121227842879504) (lf 16509747256) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1663131) (lf 3162439)) (node (node (lf 783713206178758790) (lf 1130512368188047382) (lf 783713206178758790) (lf 783713206178758790)) (lf 1548445) (lf 7449944167) (lf 83572547584016)) (node (node (lf 118207768879239) (lf 127553751547952) (lf 118207768879239) (lf 118207768879239)) (lf 57729796874249) (lf 16443662547) (lf 116558433779736))) (node (node (node (lf 2483200005) (lf 9371765740242601426990) (lf 2483200005) (lf 2483200005)) (node (lf 127554490237064) (lf 107761669537806) (lf 127554490237064) (lf 127554490237064)) (lf 16443416773) (lf 3211543)) (node (node (lf 15944059559941) (lf 882790748511567884) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152365310100) (lf 134154378182736) (lf 134152365310100) (lf 134152365310100)) (lf 15101321375) (lf 3408225)) (node (node (lf 114908697043081) (lf 16845946950) (lf 114908697043081) (lf 114908697043081)) (lf 12819292335) (lf 16040911015) (lf 6715398548333900709904)) (node (node (lf 31337759285257) (lf 936856485035114564) (lf 31337759285257) (lf 31337759285257)) (lf 14027399305) (lf 13798732086116386390102) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 7822284278442500816950) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 114359276273686) (lf 59926403964941) (lf 59926403964941)) (lf 135804116164759) (lf 3326245)) (node (node (lf 95118293082253) (lf 738675560569667598) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974220062870) (lf 8560181053094384680996) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 942183) (lf 3342697)) (node (node (lf 15944596496403) (lf 891802896575283236) (lf 15944596496403) (lf 15944596496403)) (lf 46734412161093) (lf 16040960235) (lf 9371810759746200797200)) (node (node (lf 1279055281468424204) (lf 1071971070926241872) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 114912724082885) (lf 2105589) (lf 9371720695450234617886))) (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 129753378816036) (lf 61026184060967) (lf 61026184060967)) (lf 1008923978503880856) (lf 3211577)) (node (node (lf 25840603766799) (lf 1130494775867523092) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466523) (lf 1153056757825585222) (lf 1466523) (lf 1466523)) (lf 7315693637) (lf 3309943)) (node (node (lf 14295408773) (lf 1130531060959739942) (lf 14295408773) (lf 14295408773)) (lf 127008023060679) (lf 1067481769849749676) (lf 86871619387416)) (node (node (lf 160535408902181) (lf 9127264264) (lf 160535408902181) (lf 160535408902181)) (lf 8707854107422429315212) (lf 9445881521099197104318) (lf 9371864810638310735902)))) (node (node (node (node (lf 1138823) (lf 9371810775139363586092) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 6051171644292049518604) (lf 15503581351) (lf 15503581351)) (lf 14295916691) (lf 3227913)) (node (node (lf 13490135177) (lf 738675560167014408) (lf 13490135177) (lf 13490135177)) (node (lf 1499315) (lf 129755526299716) (lf 1499315) (lf 1499315)) (lf 15101304989) (lf 3293511)) (node (node (lf 44531361898509) (lf 1130533258909286422) (lf 44531361898509) (lf 44531361898509)) (lf 4362592303) (lf 7986864231) (lf 6715326490739862650896)) (node (node (lf 100615985488007) (lf 138005219033136) (lf 100615985488007) (lf 100615985488007)) (lf 14027399367) (lf 7852679253) (lf 6715326497336932417564))) (node (node (node (lf 10000343173) (lf 7822338317239982850094) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7231862345302922264590) (lf 1400875) (lf 1400875)) (lf 9003002017000365523092) (lf 3391773)) (node (node (lf 42334217805837) (lf 1130517865075179532) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796951) (lf 130857453863016) (lf 31339772796951) (lf 31339772796951)) (lf 1843297) (lf 3514795)) (node (node (lf 114358941237384) (lf 16846225512) (lf 114358941237384) (lf 114358941237384)) (lf 17114325167) (lf 1908841) (lf 7822203192758487072784)) (node (node (lf 10268893333) (lf 1130537660042870852) (lf 10268893333) (lf 10268893333)) (lf 5167996939) (lf 17114783987) (lf 100066027552796))) (node (node (node (lf 4764852231) (lf 112162400469046) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 7305649325995941199894) (lf 59926403915789) (lf 59926403915789)) (lf 1761493) (lf 3260711)) (node (node (lf 112710479093893) (lf 137998239203342) (lf 112710479093893) (lf 112710479093893)) (node (lf 516139) (lf 17180327984) (lf 516139) (lf 516139)) (lf 1925349) (lf 3211631)) (node (node (lf 10182981044251920580612) (lf 1071946881670430756) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11953940565910847266820) (lf 9224444023324234301610) (lf 9371864802941729341456)) (node (node (lf 990895282651873420) (lf 1130534363923857512) (lf 990895282651873420) (lf 990895282651873420)) (lf 130305886871693) (lf 2089211) (lf 7084369466302363254814))) (node (node (node (lf 9739988966106397196292) (lf 112163608428616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218744414351) (lf 130853024677926) (lf 96218744414351) (lf 96218744414351)) (lf 1810643) (lf 3350935)) (node (node (lf 87420906365067) (lf 936833944576983060) (lf 87420906365067) (lf 87420906365067)) (lf 2056347) (lf 6778560549) (lf 3219847)) (node (node (lf 47830836387863) (lf 1130537658029604902) (lf 47830836387863) (lf 47830836387863)) (lf 1035945575462789254) (lf 1648378493627318318) (lf 95667712540696)) (node (node (lf 11611185285) (lf 127552476479496) (lf 11611185285) (lf 11611185285)) (lf 53331750395921) (lf 141304291655872) (lf 116558836432926)))) (node (node (node (node (lf 1089541) (lf 1409068) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 108861046964236) (lf 127005875364007) (lf 127005875364007)) (lf 1744981) (lf 3195149)) (node (node (lf 9597722763) (lf 698136016963354636) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 114362497499206) (lf 16308953267) (lf 16308953267)) (lf 1008927826794610844) (lf 3178833)) (node (node (lf 26939175837705) (lf 11141341222) (lf 26939175837705) (lf 26939175837705)) (lf 8523341879) (lf 7986798631) (lf 86871082516496)) (node (node (lf 7895918115861830975622) (lf 138001997414456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13490512009) (lf 2007283) (lf 9371657643955939688476))) (node (node (node (lf 11074117765) (lf 117659421818926) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 90169885884436) (lf 11745468587) (lf 11745468587)) (lf 12617996332616565440534) (lf 3408159)) (node (node (lf 95117487743115) (lf 1098963530625744908) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 135255903092846) (lf 65424633258023) (lf 65424633258023)) (lf 23623114832) (lf 3228003)) (node (node (lf 3422740499) (lf 16510050422) (lf 3422740499) (lf 3422740499)) (lf 1441187619047702576) (lf 197919140266056) (lf 7527091316375616405520)) (node (node (lf 237595) (lf 1044943975603830854) (lf 237595) (lf 237595)) (lf 15772246155) (lf 16577781943) (lf 1277980))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 8560226081394077073430) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1761481) (lf 3309867)) (node (node (lf 7526974222789667537028) (lf 1130517865209397262) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1548459) (lf 1044949469739221048) (lf 1548459) (lf 1548459)) (lf 1990891) (lf 3482023)) (node (node (lf 14295408787) (lf 137999849816102) (lf 14295408787) (lf 14295408787)) (lf 954875284611965060) (lf 7315693613) (lf 9371900831738748370960)) (node (node (lf 10551960982613777399822) (lf 1130537662727225452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130306155323533) (lf 25502253116) (lf 7527136360068471586846))) (node (node (node (lf 9740205143287027277830) (lf 1671244) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1071961176664260774) (lf 13288128560) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1827027) (lf 3506497)) (node (node (lf 96217938927759) (lf 16845553686) (lf 96217938927759) (lf 96217938927759)) (lf 532541) (lf 15638241445) (lf 3473789)) (node (node (lf 47832447049751) (lf 3758489627) (lf 47832447049751) (lf 47832447049751)) (lf 57729259987013) (lf 131407344877742) (lf 105563317338136)) (node (node (lf 15369281669) (lf 936823494652919816) (lf 15369281669) (lf 15369281669)) (lf 114912724066449) (lf 3219847) (lf 6715398563727063498796))))) (node (node (node (node (node (lf 90117) (lf 7084369473998944649260) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 7674737322161552801800) (lf 56628540203047) (lf 56628540203047)) (lf 114912656949392) (lf 3326211)) (node (node (lf 13490004103) (lf 139652339056726) (lf 13490004103) (lf 13490004103)) (node (lf 26941189365777) (lf 2097200) (lf 26941189365777) (lf 26941189365777)) (lf 2056403) (lf 3227973)) (node (node (lf 783705509597364358) (lf 882790749182656534) (lf 783705509597364358) (lf 783705509597364358)) (lf 12953559213) (lf 16443547813) (lf 3408255)) (node (node (lf 87421443301511) (lf 138001997414448) (lf 87421443301511) (lf 87421443301511)) (lf 57729796874309) (lf 7986913395) (lf 117657945423896))) (node (node (node (lf 1409392645) (lf 7527091332868290822190) (lf 1409392645) (lf 1409392645)) (node (lf 15637717129) (lf 90169483231246) (lf 15637717129) (lf 15637717129)) (lf 14295916741) (lf 3457297)) (node (node (lf 1155085) (lf 747682759690207244) (lf 1155085) (lf 1155085)) (node (lf 103366039732372) (lf 127557308317776) (lf 103366039732372) (lf 103366039732372)) (lf 6376054815) (lf 3391835)) (node (node (lf 79724190736521) (lf 13154607172) (lf 79724190736521) (lf 79724190736521)) (lf 12953575599) (lf 15638257831) (lf 94567664025616)) (node (node (lf 13745439023113) (lf 138005219033144) (lf 13745439023113) (lf 13745439023113)) (lf 15638012101) (lf 69826975260759) (lf 9371720694350722990108))) (node (node (node (lf 1105927) (lf 139649654702126) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 10066722838) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14430036119) (lf 3227941)) (node (node (lf 86321394720901) (lf 1130485979371716622) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107989974220161190) (lf 8560036937906308562980) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1153045214564942032) (lf 3228009)) (node (node (lf 14161207443) (lf 90170355744804) (lf 14161207443) (lf 14161207443)) (lf 17181450430) (lf 7449976939) (lf 7527136352371890192400)) (node (node (lf 1269899) (lf 1130537660177088582) (lf 1269899) (lf 1269899)) (lf 59928820162573) (lf 2105591) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 9371864829330008408128) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 108862657576996) (lf 1433647) (lf 1433647)) (lf 1843401) (lf 3195187)) (node (node (lf 1171471) (lf 698140415546802196) (lf 1171471) (lf 1171471)) (node (lf 1564827) (lf 8560226107782356140102) (lf 1564827) (lf 1564827)) (lf 7047258181) (lf 3228023)) (node (node (lf 10537312389) (lf 936839992360697894) (lf 10537312389) (lf 10537312389)) (lf 47833655336967) (lf 130307833233612) (lf 85772107743256)) (node (node (lf 999903581552459918) (lf 7231799291609604079624) (lf 999903581552459918) (lf 999903581552459918)) (lf 8707854109071898132676) (lf 141304358887647) (lf 112160789856286)))) (node (node (node (node (lf 1106053) (lf 9371765739143089799212) (lf 1106053) (lf 1106053)) (node (lf 1324114369164140550) (lf 1153035862943596552) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 5839167571) (lf 3547567)) (node (node (lf 13490004101) (lf 698134917183275016) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381414416) (lf 108864805060676) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 9224371956932425629850) (lf 3211591)) (node (node (lf 1187857) (lf 936833944711200790) (lf 1187857) (lf 1187857)) (lf 12684992669) (lf 7986815079) (lf 83572547584016)) (node (node (lf 118209782161559) (lf 138004279394352) (lf 118209782161559) (lf 118209782161559)) (lf 114912455614661) (lf 16577880275) (lf 117657945423896))) (node (node (node (lf 4630683653) (lf 105564793733166) (lf 4630683653) (lf 4630683653)) (node (lf 127554490237064) (lf 130851414065166) (lf 127554490237064) (lf 127554490237064)) (lf 14295802005) (lf 3277079)) (node (node (lf 24740957921293) (lf 891797947766325260) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675118133396) (lf 135253889826896) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 17114587351) (lf 3440993)) (node (node (lf 79724123619464) (lf 13959913552) (lf 79724123619464) (lf 79724123619464)) (lf 12819292319) (lf 16577781959) (lf 7379481334988652527632)) (node (node (lf 1261021641035644936) (lf 1044942876092203076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 128107132035209) (lf 13798732086116386258998) (lf 95667980976156))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 127553416003606) (lf 26941055082509) (lf 26941055082509)) (lf 122609976533143) (lf 3162407)) (node (node (lf 112710479126669) (lf 747682759824424974) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737953558553) (lf 1153049058962374692) (lf 35737953558553) (lf 35737953558553)) (lf 942187) (lf 3178861)) (node (node (lf 46731190509587) (lf 1130512369127571492) (lf 46731190509587) (lf 46731190509587)) (lf 55531042086981) (lf 15906726091) (lf 109960827043856)) (node (node (lf 846763051944411276) (lf 1130537660848177232) (lf 846763051944411276) (lf 846763051944411276)) (lf 114912724082829) (lf 2007273) (lf 7527055295275178770462))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 135250937036836) (lf 61026184060943) (lf 61026184060943)) (lf 778315) (lf 3359035)) (node (node (lf 25840603750411) (lf 882790749048438804) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056371) (lf 1153049061915164752) (lf 2056371) (lf 2056371)) (lf 7315693605) (lf 3342711)) (node (node (lf 7822122132367603810436) (lf 1071947981182058534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 126458200129735) (lf 130307430383788) (lf 94568200896536)) (node (node (lf 1315106069726666756) (lf 107761266884616) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1712209) (lf 9408965512754617893054) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 7527172396562072010796) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 90169349013516) (lf 12282290311) (lf 12282290311)) (lf 14430134419) (lf 3293449)) (node (node (lf 7379382255801213173892) (lf 882790748243132424) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466515) (lf 130855037943876) (lf 1466515) (lf 1466515)) (lf 14832804045) (lf 3342663)) (node (node (lf 26939175854089) (lf 1130534358420930582) (lf 26939175854089) (lf 26939175854089)) (lf 4362592287) (lf 7449927751) (lf 7084261372214724771856)) (node (node (lf 118208171532423) (lf 107762541953080) (lf 118208171532423) (lf 118208171532423)) (lf 128107132035271) (lf 7852564565) (lf 7084261378811794538524))) (node (node (node (lf 11074084997) (lf 112161863598126) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 7305649321597894688782) (lf 3154485291) (lf 3154485291)) (lf 1761367) (lf 3440925)) (node (node (lf 80999653353768227677749252) (lf 1044920335097200652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772698647) (lf 135255500439656) (lf 31339772698647) (lf 31339772698647)) (lf 193520556818512) (lf 3539297)) (node (node (lf 114358941221000) (lf 15838961772) (lf 114358941221000) (lf 114358941221000)) (lf 17114325151) (lf 197919140266084) (lf 95667175669776)) (node (node (lf 10268893321) (lf 1130538759554515012) (lf 10268893321) (lf 10268893321)) (lf 1486246156249423882) (lf 16577880247) (lf 9371765730346996776988))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 8560027923010472411158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14430150809) (lf 3309863)) (node (node (lf 112711552835717) (lf 882790748645785614) (lf 112711552835717) (lf 112711552835717)) (node (lf 11584834534455200006170) (lf 140753058463792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1990885) (lf 3244399)) (node (node (lf 86321931657363) (lf 1098968479434702884) (lf 86321931657363) (lf 86321931657363)) (lf 125908377247941) (lf 1941613) (lf 1179664)) (node (node (lf 8117414155484147122316) (lf 1099005862830047336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 121510062301381) (lf 2056435) (lf 7527091324072197799966))) (node (node (node (lf 79791760533807327459983364) (lf 112163608428616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384971407) (lf 135251071254566) (lf 131403384971407) (lf 131403384971407)) (lf 1810635) (lf 3375425)) (node (node (lf 96216999387275) (lf 1044920335634071572) (lf 96216999387275) (lf 96216999387275)) (lf 9224227824150015983770) (lf 15906709733) (lf 3375485)) (node (node (lf 47832447000599) (lf 1107976778201088038) (lf 47832447000599) (lf 47832447000599)) (lf 126458200121478) (lf 140203773485231) (lf 9371729699350954491928)) (node (node (lf 15369347237) (lf 135249057988616) (lf 15369347237) (lf 15369347237)) (lf 53331750363153) (lf 3162371) (lf 117658348077086)))) (node (node (node (node (lf 872488965) (lf 139649520484396) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 127552744914956) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 64327135043605) (lf 3244301)) (node (node (lf 13624254603) (lf 698139315498287116) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 127556637229126) (lf 16308920467) (lf 16308920467)) (lf 6510338135) (lf 3244369)) (node (node (lf 44531361882121) (lf 16845684774) (lf 44531361882121) (lf 44531361882121)) (lf 4228243487) (lf 6912794663) (lf 9371657637358869921808)) (node (node (lf 7896026205551489900690) (lf 138004279394360) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 128106595147913) (lf 2007269) (lf 6420241642551826022428))) (node (node (node (lf 13221601413) (lf 1425454) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 9932570644) (lf 11611234443) (lf 11611234443)) (lf 14430134471) (lf 3490079)) (node (node (lf 112709673787531) (lf 1107970729880502284) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258007) (lf 17181818990) (lf 65424633258007) (lf 65424633258007)) (lf 15101321425) (lf 3260771)) (node (node (lf 10134659219) (lf 16846340214) (lf 10134659219) (lf 10134659219)) (lf 1441187619047669808) (lf 197919140249672) (lf 7822239221555506102288)) (node (node (lf 253979) (lf 1130531063107223622) (lf 253979) (lf 253979)) (lf 128656552321162) (lf 16577650871) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 9371909859828724056118) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 91270471270436) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1761433) (lf 3457325)) (node (node (lf 7527046280383705464964) (lf 1044920335231418382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548443) (lf 7674737355146901635140) (lf 1548443) (lf 1548443)) (lf 133056612319460) (lf 3195253)) (node (node (lf 86321931657349) (lf 882796796832153638) (lf 86321931657349) (lf 86321931657349)) (lf 1026932878649892996) (lf 7315497005) (lf 117657408552976)) (node (node (lf 122606218043535) (lf 1130537662861443182) (lf 122606218043535) (lf 122606218043535)) (lf 130306960629957) (lf 2089087) (lf 105563719991326))) (node (node (node (lf 9740205143287027277828) (lf 139651667968076) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071952929991475342) (lf 13959299120) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1827019) (lf 3522881)) (node (node (lf 96217938911371) (lf 738675561106538518) (lf 96217938911371) (lf 96217938911371)) (lf 4094009373) (lf 16443613413) (lf 3506557)) (node (node (lf 84023517546404981246148614) (lf 16844783664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 40136939708425) (lf 139654017663150) (lf 105563317338136)) (node (node (lf 11611185285) (lf 1044909887320424456) (lf 11611185285) (lf 11611185285)) (lf 123709085556881) (lf 3227907) (lf 7527055302971760164908))))) (node (node (node (node (node (lf 90119) (lf 100067101294636) (lf 90119) (lf 90119)) (node (lf 1324087980348203014) (lf 8560181037701221892104) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 123159329734800) (lf 3350935)) (node (node (lf 84122371432581) (lf 1835104) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622097) (lf 13288128568) (lf 35737416622097) (lf 35737416622097)) (lf 1728667) (lf 3293509)) (node (node (lf 783713206245908618) (lf 1130511268676403222) (lf 783713206245908618) (lf 783713206245908618)) (lf 12953559197) (lf 15369543845) (lf 3506559)) (node (node (lf 100615985504407) (lf 114359611818032) (lf 100615985504407) (lf 100615985504407)) (lf 44535120437257) (lf 7852679219) (lf 1245208))) (node (node (node (lf 2483134469) (lf 100067235512366) (lf 2483134469) (lf 2483134469)) (node (lf 11141415048) (lf 91268994875406) (lf 11141415048) (lf 11141415048)) (lf 134704470319301) (lf 3277077)) (node (node (lf 15944059559947) (lf 85221546852364) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036513444) (lf 129756331606096) (lf 134153036513444) (lf 134153036513444)) (lf 8523603999) (lf 3318163)) (node (node (lf 114908697059469) (lf 16845930564) (lf 114908697059469) (lf 114908697059469)) (lf 12953575583) (lf 16577847527) (lf 94567664025616)) (node (node (lf 31337759301653) (lf 891820488761327684) (lf 31337759301653) (lf 31337759301653)) (lf 13490495625) (lf 69826975162455) (lf 6715398554930970476572))) (node (node (node (lf 1006706695) (lf 7527136373262611120182) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 10066788374) (lf 1417261) (lf 1417261)) (lf 16577650839) (lf 3260709)) (node (node (lf 95117487743109) (lf 10403037198) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974220161174) (lf 891802890870849572) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 843877) (lf 3260777)) (node (node (lf 7748434236364146507923) (lf 90170355810340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17181450428) (lf 7315742763) (lf 7822284257551779889168)) (node (node (lf 1286173) (lf 140754334302278) (lf 1286173) (lf 1286173)) (lf 59928551661581) (lf 2023657) (lf 6420241643651337650206))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 114360215797796) (lf 26941189349391) (lf 26941189349391)) (lf 1843353) (lf 3277107)) (node (node (lf 17043571204107) (lf 738675560972320788) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056383) (lf 1153035867104346182) (lf 2056383) (lf 2056383)) (lf 7047258149) (lf 3252619)) (node (node (lf 117108525670533) (lf 1130517866820010022) (lf 117108525670533) (lf 117108525670533)) (lf 1468229558448218118) (lf 1067481769849749676) (lf 6420178589958019465240)) (node (node (lf 8191210140077751713934) (lf 7674521149379438624776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8117504253868195217548) (lf 9445881521099734106334) (lf 7896125284738862252062)))) (node (node (node (node (lf 1138821) (lf 105564659515436) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 1153049057083326472) (lf 12282355879) (lf 12282355879)) (lf 14430150867) (lf 3178761)) (node (node (lf 10268844169) (lf 10402988040) (lf 10268844169) (lf 10268844169)) (node (lf 1466419) (lf 114362363281476) (lf 1466419) (lf 1466419)) (lf 15101305045) (lf 3227975)) (node (node (lf 9346855575561) (lf 1044920335768289302) (lf 9346855575561) (lf 9346855575561)) (lf 1564735) (lf 7047274567) (lf 6346382602065745772560)) (node (node (lf 100615985488019) (lf 138004547862576) (lf 100615985488019) (lf 100615985488019)) (lf 13490512069) (lf 9224480056519836713138) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 105564793733166) (lf 4630814725) (lf 4630814725)) (node (lf 15570616456) (lf 135249460641806) (lf 15570616456) (lf 15570616456)) (lf 134705007206597) (lf 3424537)) (node (node (lf 42334217707533) (lf 1130512367516958732) (lf 42334217707533) (lf 42334217707533)) (node (lf 134153036398740) (lf 17181573200) (lf 134153036398740) (lf 134153036398740)) (lf 14967038111) (lf 3473761)) (node (node (lf 936828446616682632) (lf 16846028880) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325175) (lf 16577781927) (lf 7527055287578597376016)) (node (node (lf 1261038683667218452) (lf 1130531062973005892) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 8560226109437932765320) (lf 13798700558169410289718) (lf 9371729701549977747484))) (node (node (node (lf 1543626759) (lf 9371810780636921724982) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 135249997512726) (lf 59926672416805) (lf 59926672416805)) (lf 135804116066455) (lf 3211559)) (node (node (lf 112711552868493) (lf 1130494775464869902) (lf 112711552868493) (lf 112711552868493)) (node (lf 171527639580696) (lf 91263223595046) (lf 171527639580696) (lf 171527639580696)) (lf 1594336947366314084) (lf 3195245)) (node (node (lf 46731190542357) (lf 1044925283906158628) (lf 46731190542357) (lf 46731190542357)) (lf 46734412128261) (lf 16040943819) (lf 9371846788543219826704)) (node (node (lf 990878240020267148) (lf 1130533264412213352) (lf 990878240020267148) (lf 990878240020267148)) (lf 130305886871749) (lf 2105577) (lf 95668115193886))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 11140464678) (lf 61026049810447) (lf 61026049810447)) (lf 1558297153620230170) (lf 3391803)) (node (node (lf 25840603750407) (lf 891797948303196180) (lf 25840603750407) (lf 25840603750407)) (node (lf 1400987) (lf 1153051262549065832) (lf 1400987) (lf 1400987)) (lf 7852564549) (lf 3449251)) (node (node (lf 1237015) (lf 1130534359494672422) (lf 1237015) (lf 1237015)) (lf 117661167575174) (lf 1957999) (lf 7527055291976643887128)) (node (node (lf 160535408844804) (lf 108860778528776) (lf 160535408844804) (lf 160535408844804)) (lf 53331750395977) (lf 17249067233) (lf 1294366)))) (node (node (node (node (lf 1204363) (lf 109962706092076) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 9395634188) (lf 15503515783) (lf 15503515783)) (lf 16309182611) (lf 3326217)) (node (node (lf 1006739467) (lf 936833943771676680) (lf 1006739467) (lf 1006739467)) (node (lf 1990835) (lf 135253084520516) (lf 1990835) (lf 1990835)) (lf 14832803997) (lf 3244363)) (node (node (lf 44531361898505) (lf 1130538756467507222) (lf 44531361898505) (lf 44531361898505)) (lf 8523358271) (lf 7449927719) (lf 7379409277394614468624)) (node (node (lf 118209782210711) (lf 138001863180344) (lf 118209782210711) (lf 118209782210711)) (lf 114912455614601) (lf 1675403390463279188) (lf 86871887822876))) (node (node (node (lf 13221568645) (lf 9371864819434403758126) (lf 13221568645) (lf 13221568645)) (node (lf 7181033515) (lf 8560027918612425900046) (lf 7181033515) (lf 7181033515)) (lf 65426781003799) (lf 3490077)) (node (node (lf 81000834017446539126980612) (lf 1062934733606715404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 17181769832) (lf 65424767508519) (lf 65424767508519)) (lf 23623114846) (lf 3162467)) (node (node (lf 1543675923) (lf 15973179502) (lf 1543675923) (lf 1543675923)) (lf 1581121) (lf 1621353597059760200) (lf 9371729694952907980816)) (node (node (lf 10268876937) (lf 140754334285892) (lf 10268876937) (lf 10268876937)) (lf 15772262603) (lf 17114783959) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 1490998) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 7674728322658879438870) (lf 130303739076749) (lf 130303739076749)) (lf 1843415) (lf 3326247)) (node (node (lf 112711552966797) (lf 891797947900542990) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 936856480001851448) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 3285391)) (node (node (lf 10268876947) (lf 1107975678689460260) (lf 10268876947) (lf 10268876947)) (lf 117111747289221) (lf 7315742797) (lf 139647641436176)) (node (node (lf 1302559) (lf 1108013062084804712) (lf 1302559) (lf 1302559)) (lf 130306155323589) (lf 2056427) (lf 100066161770526))) (node (node (node (lf 9740205138888510980100) (lf 117661166649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 458800) (lf 131403384938639) (lf 131403384938639)) (lf 2056413) (lf 3408193)) (node (node (lf 87420906365063) (lf 1071941933398343700) (lf 87420906365063) (lf 87420906365063)) (lf 4362575917) (lf 16443580645) (lf 3391869)) (node (node (lf 30238650327059) (lf 1130538757541249062) (lf 30238650327059) (lf 30238650327059)) (lf 1646665) (lf 140203773452463) (lf 100065759117336)) (node (node (lf 1351813) (lf 17180983304) (lf 1351813) (lf 1351813)) (lf 1513262256791060552) (lf 3187075) (lf 9371909846634584522782)))) (node (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 129751768203276) (lf 11208532105) (lf 11208532105)) (lf 1531287650685304900) (lf 3162383)) (node (node (lf 11476787339) (lf 698140415009931276) (lf 11476787339) (lf 11476787339)) (node (lf 12013838485) (lf 129755660517446) (lf 12013838485) (lf 12013838485)) (lf 8523620447) (lf 3391829)) (node (node (lf 44533509398541) (lf 1269808) (lf 44533509398541) (lf 44533509398541)) (lf 8523341871) (lf 16040927463) (lf 6420241635954756255760)) (node (node (lf 7896026202252887867526) (lf 138004547862584) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 14027399365) (lf 2007253) (lf 7084324429206577840156))) (node (node (node (lf 11074183301) (lf 139649654702126) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 114359142055956) (lf 15772000427) (lf 15772000427)) (lf 14430134423) (lf 3522847)) (node (node (lf 95118293049483) (lf 140747891376140) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 135256305746036) (lf 65424633159703) (lf 65424633159703)) (lf 17248821471) (lf 3309923)) (node (node (lf 12013707411) (lf 2097307) (lf 12013707411) (lf 12013707411)) (lf 1441187618913452080) (lf 1908967) (lf 100065222246416)) (node (node (lf 1286299) (lf 1130533262130511942) (lf 1286299) (lf 1286299)) (lf 1679437) (lf 140204310192311) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 11006246948) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1843413) (lf 3211569)) (node (node (lf 7527046286980976582794) (lf 1071941932995690510) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2056381) (lf 8560181070686570725444) (lf 2056381) (lf 2056381)) (lf 1876069) (lf 3309941)) (node (node (lf 10537345173) (lf 1130511269750145062) (lf 10537345173) (lf 10537345173)) (lf 1026937276696404100) (lf 13429720636300764741676) (lf 139647641436176)) (node (node (lf 855771350710796430) (lf 1130538762373087342) (lf 855771350710796430) (lf 855771350710796430)) (lf 121509793800333) (lf 1720444884563509310) (lf 105563719991326))) (node (node (node (lf 84122371432583) (lf 1736788) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260750) (lf 15838576688) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2056415) (lf 3547567)) (node (node (lf 96217938911367) (lf 747682760361295894) (lf 96217938911367) (lf 96217938911367)) (lf 499757) (lf 15906676933) (lf 3539325)) (node (node (lf 87421443301523) (lf 107762541953072) (lf 87421443301523) (lf 87421443301523)) (lf 57729796874311) (lf 139654017630382) (lf 109961363914776)) (node (node (lf 15369347237) (lf 7305793433487435923464) (lf 15369347237) (lf 15369347237)) (lf 123709085524113) (lf 3260675) (lf 95669054717996))))) (node (node (node (node (node (lf 155659) (lf 7822239236948668891180) (lf 155659) (lf 155659)) (node (lf 1324114369164197927) (lf 1153030365385375752) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 123159329702032) (lf 3416479)) (node (node (lf 9731907717) (lf 2080894) (lf 9731907717) (lf 9731907717)) (node (lf 35737416605713) (lf 13959299128) (lf 35737416605713) (lf 35737416605713)) (lf 2056395) (lf 3342661)) (node (node (lf 783713206245908614) (lf 891797948437413910) (lf 783713206245908614) (lf 783713206245908614)) (lf 1548461) (lf 1892455) (lf 7526956208386795044880)) (node (node (lf 100615582834823) (lf 138002668585008) (lf 100615582834823) (lf 100615582834823)) (lf 57729259970569) (lf 16577896691) (lf 139648178307096))) (node (node (node (lf 4630618117) (lf 100067235512366) (lf 4630618117) (lf 4630618117)) (node (lf 15570616484) (lf 9529851918) (lf 15570616484) (lf 15570616484)) (lf 14832804037) (lf 3162391)) (node (node (lf 42333143932939) (lf 137998104985612) (lf 42333143932939) (lf 42333143932939)) (node (lf 134153036513428) (lf 130855843250256) (lf 134153036513428) (lf 134153036513428)) (lf 17114603743) (lf 3375457)) (node (node (lf 114908697059465) (lf 13288824902) (lf 114908697059465) (lf 114908697059465)) (lf 17114341567) (lf 16040911047) (lf 9371720687753653223440)) (node (node (lf 31337759301641) (lf 1130512371275055172) (lf 31337759301641) (lf 31337759301641)) (lf 128106595131529) (lf 69826975031351) (lf 7527055294175667142684))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416811) (lf 108861718052886) (lf 59926672416811) (lf 59926672416811)) (lf 118211661586583) (lf 3309861)) (node (node (lf 112709673787525) (lf 16845488142) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107986125593821334) (lf 1044925280483147812) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 876647) (lf 3309929)) (node (node (lf 1220629) (lf 882795697320525860) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 7449960523) (lf 105562780467216)) (node (node (lf 1279055281468424212) (lf 1044949473161969744) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 12249124497688531386380) (lf 17248985321) (lf 94568603549726))) (node (node (node (lf 11208417415) (lf 1572928) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 127554355527716) (lf 26941189316623) (lf 26941189316623)) (lf 1646745) (lf 3178809)) (node (node (lf 17043571204103) (lf 747682760227078164) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466539) (lf 1153049061244076102) (lf 1466539) (lf 1466539)) (lf 7852630117) (lf 3277175)) (node (node (lf 14295474325) (lf 1044926383417786406) (lf 14295474325) (lf 14295474325)) (lf 12027736550504451858438) (lf 130307833036972) (lf 86871619387416)) (node (node (lf 1351717) (lf 8559964864919107715080) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 9445881521099733975230) (lf 112160789856286)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 1153056753664835592) (lf 11745419399) (lf 11745419399)) (lf 16309199059) (lf 3211529)) (node (node (lf 13490069641) (lf 16845438984) (lf 13490069641) (lf 13490069641)) (node (lf 1378164161762451474) (lf 127556503011396) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 15101305037) (lf 3260743)) (node (node (lf 26939175854093) (lf 1130531059885998102) (lf 26939175854093) (lf 26939175854093)) (lf 4362592311) (lf 7047274535) (lf 85771570872336)) (node (node (lf 118208171532435) (lf 130852286480432) (lf 118208171532435) (lf 118208171532435)) (lf 110514274869385) (lf 2007157) (lf 6420178592157042720796))) (node (node (node (lf 9463472261) (lf 109962840309806) (lf 9463472261) (lf 9463472261)) (node (lf 15570600072) (lf 6125057700878335901710) (lf 15570600072) (lf 15570600072)) (lf 134704470204565) (lf 3375389)) (node (node (lf 24740957888517) (lf 936833944040112140) (lf 24740957888517) (lf 24740957888517)) (node (lf 1499191) (lf 129757942218856) (lf 1499191) (lf 1499191)) (lf 17114587295) (lf 3490145)) (node (node (lf 114358941237388) (lf 15570526312) (lf 114358941237388) (lf 114358941237388)) (lf 12819226783) (lf 15503777959) (lf 95667175669776)) (node (node (lf 84122774184073) (lf 1071964473856475204) (lf 84122774184073) (lf 84122774184073)) (lf 7181279307) (lf 13798732086115580952630) (lf 7084369465202851627036))) (node (node (node (lf 2617368583) (lf 109963377180726) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 17181098006) (lf 59926672416781) (lf 59926672416781)) (lf 9076798001593970114710) (lf 3227943)) (node (node (lf 95118293049477) (lf 85221681004558) (lf 95118293049477) (lf 95118293049477)) (node (lf 516157) (lf 135247849521200) (lf 516157) (lf 516157)) (lf 1892581) (lf 3244397)) (node (node (lf 46731190509573) (lf 1062939682415673380) (lf 46731190509573) (lf 46731190509573)) (lf 11953940561512800755716) (lf 16040943787) (lf 112159850332176)) (node (node (lf 990895282651873428) (lf 1071984265065775208) (lf 990895282651873428) (lf 990895282651873428)) (lf 112713566560397) (lf 140753999134952) (lf 9371729702649489375262))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 114360350015526) (lf 61026049777679) (lf 61026049777679)) (lf 1827037) (lf 3522875)) (node (node (lf 9961448974183116652550) (lf 1130512368053829652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 2056363) (lf 7852564517) (lf 3187075)) (node (node (lf 30238650343447) (lf 1098969578946330662) (lf 30238650343447) (lf 30238650343447)) (lf 126457260597382) (lf 69826438324271) (lf 95667712540696)) (node (node (lf 1417381) (lf 114358336749576) (lf 1417381) (lf 1417381)) (lf 44535388905489) (lf 17249067201) (lf 139648580960286)))) (node (node (node (node (lf 80273610948740) (lf 112161729380396) (lf 80273610948740) (lf 80273610948740)) (node (lf 100617059360903) (lf 107761535320076) (lf 100617059360903) (lf 100617059360903)) (lf 1089988771796639890) (lf 3178765)) (node (node (lf 5033287691) (lf 1071941932593037320) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 17181474884) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 3457357)) (node (node (lf 44533509398543) (lf 11007123492) (lf 44533509398543) (lf 44533509398543)) (lf 4228309023) (lf 7986798663) (lf 86871082516496)) (node (node (lf 6715326495144419672198) (lf 108862053597240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 15638012103) (lf 16443662549) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 116559910174766) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 82473304375316) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 65426780905495) (lf 3359007)) (node (node (lf 86321394720907) (lf 1071941932861472780) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508503) (lf 135255768875116) (lf 65424767508503) (lf 65424767508503)) (lf 193520556818512) (lf 3195235)) (node (node (lf 3422724115) (lf 16846323828) (lf 3422724115) (lf 3422724115)) (lf 1441187619047702584) (lf 1621353597059760200) (lf 7084369458605781860368)) (node (node (lf 84122707067016) (lf 936857584546742342) (lf 84122707067016) (lf 84122707067016)) (lf 13758980235) (lf 17114783927) (lf 9371810766343270563868))) (node (node (node (lf 4765048839) (lf 139650191573046) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 8560172038198548529174) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101255833) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 936833944174329870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1548467) (lf 1044942872669356088) (lf 1548467) (lf 1548467)) (lf 1990887) (lf 3342703)) (node (node (lf 10537312403) (lf 137999849750566) (lf 10537312403) (lf 10537312403)) (lf 1026937276964864197) (lf 7315693645) (lf 116557896908816)) (node (node (lf 10551960982613777399830) (lf 1130538761970434152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912724033677) (lf 25502318652) (lf 9371765731446508404766))) (node (node (node (lf 9740205143286557491204) (lf 1638472) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780147877691534) (lf 13153894448) (lf 855780147877691534) (lf 855780147877691534)) (lf 1810587) (lf 3440961)) (node (node (lf 96216999387271) (lf 10403102742) (lf 96216999387271) (lf 96216999387271)) (lf 4362575901) (lf 15638241477) (lf 3416479)) (node (node (lf 47830836371475) (lf 140754334040102) (lf 47830836371475) (lf 47830836371475)) (lf 44535120453701) (lf 139654017663206) (lf 100065759117336)) (node (node (lf 1876133) (lf 882780298319167496) (lf 1876133) (lf 1876133)) (lf 1513254010118275088) (lf 3195139) (lf 139648580960286)))) (node (node (node (node (lf 2483101701) (lf 139649520484396) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 135249326424076) (lf 15637733541) (lf 15637733541)) (lf 1531270608053633044) (lf 3244303)) (node (node (lf 13624270987) (lf 10403020812) (lf 13624270987) (lf 13624270987)) (node (lf 12684927125) (lf 135253218738246) (lf 12684927125) (lf 12684927125)) (lf 6510338079) (lf 3359063)) (node (node (lf 44533509398537) (lf 2056240) (lf 44533509398537) (lf 44533509398537)) (lf 8523341855) (lf 16577798375) (lf 7084324422609508073488)) (node (node (lf 7896026205551489900678) (lf 130852286480440) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 128107132035269) (lf 16443547861) (lf 94568469331996))) (node (node (node (lf 13221666949) (lf 116559910174766) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 135249863294996) (lf 11745452171) (lf 11745452171)) (lf 14967038151) (lf 3178789)) (node (node (lf 112710479093899) (lf 698139315632504846) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 17181884534) (lf 135801968320663) (lf 135801968320663)) (lf 15101305041) (lf 3178857)) (node (node (lf 14161191059) (lf 2097403) (lf 14161191059) (lf 14161191059)) (lf 12953567420) (lf 1908965) (lf 9371765723749927010320)) (node (node (lf 1302683) (lf 1071965573368102982) (lf 1302683) (lf 1302683)) (lf 59928820162629) (lf 9372058511608756486326) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 11006312484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1745097) (lf 3244337)) (node (node (lf 7527046286980775231620) (lf 1130534357884059662) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564851) (lf 8560226106682844512324) (lf 1564851) (lf 1564851)) (lf 7315726437) (lf 3162487)) (node (node (lf 10268876933) (lf 891803996086911014) (lf 10268876933) (lf 10268876933)) (lf 1026937276964839556) (lf 130307900154029) (lf 6420169582758764707864)) (node (node (lf 999886538786652302) (lf 81372987424776) (lf 999886538786652302) (lf 999886538786652302)) (lf 130305886822541) (lf 1720444884026638398) (lf 9371810767442782191646))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 15972810800) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1826971) (lf 3178821)) (node (node (lf 6420178585566483398790) (lf 137998776008726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 499741) (lf 15906676901) (lf 3359103)) (node (node (lf 100615582834835) (lf 138001863180336) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453641) (lf 1144045712696983726) (lf 112160387203096)) (node (node (lf 15369281669) (lf 7674728314962298044424) (lf 15369281669) (lf 15369281669)) (lf 123159329734856) (lf 3293443) (lf 95669054717996))))))
set_option maxRecDepth 524288 in
private def p18869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9862878c0f0415096e12d82d904c1306e1c7836e983302540774c17802a035a60ac05f0883149c1b742c9873211041644bd797ae0d9228fc4fd0a3d2c361948b0c8cab19c432a4c13876e0f9a608c26917052d662558b5896bf12745af4c0f970214da606c00d0205302e271850d174d15ae24b856a8d3b1bdc34e4c0996da122c603c143082d30162878be2980714341b2410d821a01d2600c50f17bd2ffe27185090a692ea630a8ba90a692ff65d4861497f72e2c038439780d20e5a5fcc069089a0dc2328c0530ca12fde290805f06dd1b8628885430d6f16b435b86e097eb150c2b846cd8de21b325f9c4ed0836165230ec6ef0c391b4e37286d297e3093c27483c517a90e8e27b83a297df093c1e280b4874710ac1d1466b8e0219ac1694bed89b215e25f5c2b317c12fa60da803101252f9e290839b06dd2f96077861f0d19189e377862697c70acc105451f8076147a342c6910d0a16b25eac5430ab92ee609a817a872f14841cb8bb8972f098c08146e997aa1a4228fc3df06b50f761ee83cf091510b628f839708591b7e28983648d6f1bc435b84cc8d0b1a9437446018c021a122b2c6ef0dbd146628c8b9680f715242b2407980f2000403d4b858a9215e2340c51d0af116be12082f28b572e1434044c98b5e13242d543a3807e0e8a5f0c51b04150e8e1d1835c97bf099c1044bdd8d222f541044bdb806e2daa5dac333095e0782364c6c90ca9192e159864b17692f66215816a97af2cd43454bd58d4a194a5e9c4df0a6d2f4630a86710d260d925e7c5250b7e13642bf4bcd96ea1afa5e5c26904112f260358b3c978f161c28084da978b14042148b7a97870af45da46c98ce21b242994bc18a2e10dc1b34bbf9762012c36380770c271a9430942c98a56017c1b842c7858e0b7c1644bbd805e048c5874bbb856a082c5c085388c3f1b9430f4bb988860dc20cbc00f0016065a5dbc00b03312ed628780530415194609a81a50566082c0bd86510c571b543154bb380ca0dba156c1f502d20aa615682d70551067e26685a90d6e1bc4370419b833e004c0cd465b8626127c5b1456b817e2c122b3c56b09a2159a129c0ad16ce156c12986f90db2196a5d8c50d0a6d2ebe04c80d6975b0ca41604bab827606625d4c6710d912e9e29b86898d7e1bbc3448364974b009412881ea9747059c1534b0f8132036a33ec1bf161e122a337c2d30cfa19ba0e8c1bd03a12e8604c80d8973f070c0de80d8973b103c2c646db8de21b6a5cdc09902012e6611d801696ff012c5bf4b97856a082a5cac51b06c92e4e02b836697230a441794b8f85b60bb412b4b8d8a52136a5c5c57b0c1910f60a1843d082d2e262118b7a970f01d4320c641170b1bc430746c38d86197e372865e970714d41048b818af61afa34ccb750d312dfe1b2807516fb1a24377860c96f70e9401a835c8deb136c2e9858b0915181e37a860716f31aa425a4b778c7e2dd6377868896e7016c0494b6d8ba62db25b8c4e307060d3a5b7c61b0c852db62c4848a8ccf139401481ec8c970b3432586ef0ccd2dae09d816a81c312bc19985e881bb037400680e096c72d8c25a4b6983760c5c0b781d694870c445214b6785fa156c2ec4b65896e2d8e19c83458d5e1ac433c41e1837e07821a1c34505aa0d0a2fcc03f06b117de00485f90bed2d6e0348b5a96c317442d885e708f216325afc4b716bb177c376c6ff0d4d18b6376862c96b71134295837296b30cc42f54b5789ee0d5a5a5c4e503d510b62208370884b1094216848a94f30a441614a4385f20ce22f5c5d10bd5046e08c804714f2046c5214a798232012c53c411b96ae0124021811b169629ba5abc119023629ec297804307220dba5aac041002d1b765a985368c03180436e48dd91be23742454b53969a1b025a8c50500820d6a5a7c6a50d092d3637886409697110c1c8836c96930e4c5a3c52106dd1926221839106e118163028648968b005c050c1c301412cee29782788c7b1b2c467460b8c7a12dc30586b28c6f2cec31b4b438ada09f25a0c5490aed2cfe2e8821b0a5214b42f54b3d8a5e0dba59dc7010d4d2ce611c827c965f2cbc25b4b2d837a2cb259bc52f0435103620684308d071a0c30dc6e50c35189636a86248d9f1b943674b358de21a02599c00109d215741a786cf0dca1a0a34fc7010d3d2cc631886a8965f2bf43544b2d892e0c140e84b2b8d0a1a94323433d892e0cf2594c23916212c9e29b8b258d021bc436046cb837e070c0804609899a18243654b23847209e2590c2390ac207cc12c46fb89ae13642bb433b86761bea58fc0a30aa62c6258ec303067d2c6e06881d0963308e412e4b17876e122a58ac06102012c265848336962719d4318c6f70c612c460f7830704ad078e07e81e2961f050c0f04b0d85222c2e11c830705e5071e0dc81c696132bf433a4b07861205740e74b058612074235ac50106b915f631f857b8dde192a083c57b09aa15f2082c1050022041a33dc60b0cf517d62fa86b509992c0e09d8016960306fc0f14aff83ea08aa57ec6f70de92bee3398af98e0218da31dc7050d6218ea37fc7010dfd2bde051825c95eb0c0419f4635860e0962304c6ef0d690cf60de80d50616074219dc6090c69073e0de81ce859f0cf4167833a95e706e417b81c695e306ec24f831303ad2bbe2a882ed0915) (ReplayFast.packedGroup 6 0x143c29b4c6389ca007c62e4bed89ae2fb2630c3890a71310e2828c4298bf110c1b94c5d8c8207b2560c4f11581316e2568b0098b300ec1ac468f871a1a3a35dc01d03521aea62bc4e517d53156282804106bd314e582807898a301d4582c6131609313e2868381003e3136272843e9897006c5bf42438a9e090a624c02100ed311e245813f082d043600d804502193116221838d0db1310e020835c887f2ea403a443b887e10ec24546258c4a07b2620c38b184130fe21585f8974f14245d34c3d89e20d3c0f583bd048a2c3a61ac4f7073e3082217c03f085d308601d8c20986713bc5f54bcb8a2a2f2a617c4f1069d0e4e2908392985b13bc0f64551876a15425bec2910589189631281508dbf01d45c5820887270e4c5d94073808a1b7c5be8072984f0df429a4b7383662dca608c3770ddd2c9e593834e980b0164091809914c52fae012824b03d52f9601581ec97c7014c5f14bdd888630e25c0c02d06f22e040f64bc785220ca416246c385121b0c29c4bbb830205125c0cb4d0d822ec2592c52f18352c16363853895931a1c30281ec8c8b139436e46258c4a1912563c15d158b0c2424b81ce958700b427285350d822cd45a6834f03d60ef41228bbc958300b40f646bd8a1e1af2533c51b00ae09a45ee4a638a36015c2bd8b970411298613a8a5f8a52086a52dc13b181e2eaa529cb2510e9288e19582c487ef0fdc5114659896a196435446e780a21b7c1358be48a770a4415142418482136a1fbc53b07ee0884533461f89aa158a1fbc61f00a20fdc1ba86e68c3f187c531468389d20254013824f016a1a0c1a74a51877e2dc2520c32d05e528d637d85be946718c45794a2f85b207423adc053180914ee1fb854107ee14ec1ba8a3515862b1c3778399159114ee29d83f68d7b2e04600453b86ea0e6435e8a2f0a7628ca35ec75b0d7a2b1429dc53b17291af635e8c0094730dd429c4a3186661df62578b008eb72eec560453b96ea14ea35ec57b0a751a4e24783e28d1b15245e3461f87320fde34683f70c3e1af43ad468d8d1a088435e83f70c3e1a34349877c944305640a24a1189c214da43ac02718211df602e86d914a20144508475b8d262882276c4ed06a11a4e3be887502e605c4427875b0fc11a3e215835c8d1b30e430f8bea8bf717ec077466d806a13dc1ad461f94ca30e45828c270c3d180e23d84c287ef288c61c86930c061af41fb81b5034208845318051148228e452f8a5b026a0acc5ca868f0c5605ec21b85c514d50fde0178a6300a229945338a5d0a1a045c1b2868d16ea19b435f83f7185214d41de8a6109ba0d6a508c6e714a51d6e19581dc8dd30acc374473d85260512349ca650d2630f2380c73d02f21d6a349c603005e30cc58246038d7a299438081b5187a30e43018a11146228845198693146a2d162e582a88d27015461a46039426299435e8701036a30f46168c3914c2290404a80270782013443a874b010a01f45a287e102ee298c2f986030cfe1a4c6174c3d9872187e531837714c117ee30f85fa987712041f24c35804e30442868bd6968b077c23c8b448a771afc29cc53b098a14e22fbc135004602542fb470194ca30b461a8700885f10bc35a4c3980be0db261bc05f0da930d65828035186713dc230835c968b07740ef82df05c211ec0a28b4497f312bc0f24b0594ca2fe402f8b0498630edc050494b9292252c2454c2f869e13141b24c2d944604445094b25964a30a25c0cb8118511af635e8a5e97f32fe45324c01809e3002615c50f041130a62718534984b1afc29946bd80b629941b68c250d791ba65ca86e917c130965328a63184a0ddc5308c27978a0e8c1544c2584422faa608c3c116e11af635e805b17f30db45824beb9446298c52d8a5d0ddf01443774bdd97ba2e525dfc4fd06b51af635e8a2314ce298c5ddc0510dcf143437346bd80b62fe436c8a2314ce296c535804f0d792c6e29f85c50b96163426d4b0594ce0df45314aef816e005a380c08d0e951bde19586f189522c02377cb950a36099c5ee46e786ca2dd435f85388dcb189400446d38da615c236cc52f06e11b5629083708d7b143c5dd46bb87022efa35cc1bd16091ac62878c1084a70bf412946af8baa2bba352c04518011a8e0248bde8d43015c5f541d98376076234dc497163507260dc81c883af06ec0eb41e3865e078a338c6b10d5d180e33886028c4319c431046158ce218522ffc6a50bfd1a4635286908d2f1b6434b46238db2188a32cc6f70cb10b4e37b82d288db1c0423646578daa195a34ac6d50dcd0ece37283b28cdb1b9434d428f8de20a3a2fec6f10bf9186637886188be71bbc2f944cd8d7a1332332c6bb0999198e35c84cc88db1a8423646598d4611b21d9c69507650b4e33682d2851f198c14746578cca0a3a11bc659046d17f632b8236801317f400445fb8bf600222f9c5f3001117fe2ff80088c07180c00446df80a21b7a5f0c05717c12e762e98b9c974b13ac5d24b9580ae2e5258ec323163919260348648828b07040a2458d8ba616322f2c5d10bc9179e2e885e68bd317442f441cb837a072a0e6c1bd0399074e0de81d28aa317542a841df837e077a0f2c1bf03c907760df81dc98470bfc2eb4bf98a562fe2070c5d101c12cde0358b3698430f5c1ad4c1f85ce0b841614c1d82fa005a607c0f1002d)) (q (ReplayFast.packedGroup 6 0x137c1c0850d17520432144c0190a46046412789b90b56183c32e828904c617d401f88ed19d2235447d8c748beb122423b83e90bea26922d5c4df0912070423f8477090a070c59a8b4d174a252c5aa89a5078a0e1c1a74523849e122423b81c3037e149c1b7837507160fa42918611021209d42fa89ab0b56256a308c24f11a617d61e288168a47046408d89ab085b2c1408643e782020464127806f19aa006416d82ed04ba122423b83e70a460f0c66f89c70082299462b863f0c86191c32f86130512098c674812d11ae01142168c748a47122423b83e70232093c03782db05da097429145ab8092143c672452382661c82216c019037a1c8438683c319be029c01f85f3029223c2080c1010b960b6c0f382e90549040666a810103ea01bc112439f869e16ac03a4101800a087c0808397838606fc13a8108820310b408c824f00de335400c88c9020202541cb860f0c3202d41e28947073e148a1cbc045003201d41cb8c748a4701bc1de812b080510b610f894482370f14341410185b60bb412e848908ee0f9c0968a6507861c82002c2ed05c610b413e826319aa0b6c12e81c3037e001408080190236148c4458035006622a445a88a109d20a240f58b4d0cb9148e12782890cba1b345a68bf1174a148c02080351121148e4498033128d046e2448477116e225c127803507d226bc1e280870e41001617682e3085a09e413e826319aa006400288b5023613ac0f586430cbe0a2417682e319a209f2002c2ed05c610b413c827d19aa070c0df80050203042c0804005807a070c0e08b5504c6006400285230bea184412782890cba1984366861317e201c447581a913251846454837b117517d60e181c116aa01d43078611166a197c144824f1152226c274841b117222942e588b28a47098c45b89af049e087c4e783870d8500160e181c116aa001429185f500f2183c3088b350c32197c44e88b717de26ba44ec04700962274144824f115222ac274852f069e192466f45f5808e012c0e181c116aa06fc0d085f5113a066447a88ed11f706a44cb48f5808e110c44ec543113a240c12783c5166517d647a81a9133d148e0258375117617d429189be91770dd429188aa8beb093c144865d0d9a2fc44d285238a5e2eca08dc019091211fc23b8485116a22844a881190a460a2432e86610d9a184c5f88947007e23943fd811b00e20dd402585f48ff706a44a2442d929e10b448b46af893e32ea1cbc1a9034e239447d803f072e251c1bd89488beb2ecc4a545238a0e14bc2918949129a012c26f8381087d10b6216894f126a22d45d286430cbe334c0e181bf02122312216c7fb19aa253c49a88b508ee11fc24484850d5e0064450888b09d607ac31f857b085a228c2c0c049179510b62a188a109d600640f58b4d0d8218fc31382db05d2336c4598523085a17d42c084db09ea0a92216c5110a2622ec21688aa99b7142429a8375070e0e0445488ab007e311436c8b371136227421982af008e068c5dc47fb913e11dc2448cd5006a0fa416d82ed04ba253c49a8543116a070c0df87fb09d62e9432186cf0cbe2fc42ae8cdf19a6336c4694cd384d6043c14447fb806a070c0df8947078a1fec135808701fe23224a7c1f519a922d64a78cd31169253e125824f129d33ae675826b04ce25aa675c48908fe11dc24288cb04d22372674c1c3037e0422673c95b04ce234a672c1c3037e0424365826302161b7a671cb8b00e93386189833699bf337c1e183bf1151337e45783c51351131e263853299bb049c3654cdb824e03fa66cc4e3087d1b7636e8b4a99af2d34360853299ab07040e1801699a7093445048a58386070428488a5002d334608586ca914b070c0e08b5511520064019803d1116226c1c385350d8e184c66881a9114933460e181bf00f231d408581011131333e05881c8999b2c242ec4ccb8baa15342454cc9831e064c00b4cc7865612b40ca81e0998b0cac0c281dc99870cac0c881dc99832b7c59884b4997f1404217835d197b03440e94cbb83b22b8e31b84b495bf0bec05581c894132b7c504837b15c51086205842099330b6416a820f193132e6107822484ff16d425585e684f709fc170827a99630c246584b2f965e2d9a60fc20d183e09e22f4c4a70bda0cc42f441cd8196073265bc2330506094a65ac323067d32ce074874a86830c041a045df863e12942ef4cb182ba072a648c147192132be1918af4995b162c20b4b4381c62d0a596c0cb165932ae10b8bac99530c542ee4ca5818a3292653c1ef0545329605c8016994707bc1124ca185220a9a64fc47b07cd0f961f28c9d89fa0d7264dc2130581326607b8276992f0bfc2a985d8992b05741534c9383de0a92648c58f054d323e0318016896719c42594a358a4a28d2646c321067d322e19083408df30cbc37c4c898a560daa643c2e704b1059e0b381ce990b169c2ee46f981f21bc234bc3bb09150f1e37c8697078d320e06481d099030c8457a4c7f82da16841624c7d841a09da63dc49103a131e6034836c98ef13c45f54c37873630da63ac045022601c25f2c1a917ca190403c4b0380c22c0a639c11f00f131c628d820898df2fac08c8b8694c3018c5304c6d803e04645c38c56823701dc08d807898d7139429a4c69894e179a276c0650881106e20d84ec98cf14141ce8c2098cb) (q (ReplayFast.packedGroup 6 0x44c0d089270a1a0d9c21986cb033222fc0d188c081ff070c0df804b009201144af88d504ea03fa10ac039006e00ec0de80dd02161c84271870d11da25245f28996821b24cc0de81c31302012c086821500ea183c3098b35169a1b1c302861d01be16ac5d8461d877a0f641ef898516e225f2302c933048a09545a58942842b06f40e18214821b012c49981bd0386042c0868019004203641ef897c821b042c49981bd0386043406c8b6f01ae0ef41ef8985048a09544be8b7112861a1c1a8c60516950436085850d037a00e44a18351007625f42d5850d077a2f5c1a7400380da01bc4998003021604344c0898f009618740de81c301b22dbc1ef83ad10ed18762d58ba686a30374122861c821b042c499848908fe11dc2428113023e04341a888dd13922dbc00586ca8c3b2d2c5bb836486a3143449981bd06a219845cf80dd003200ec01c8245128e139436e43518a1a012c3448bfe821b24cc0de89bf136e0f645b78b3d01ba006401c89a5048a25245ff8b531695000e03681bd17521874001870d137e14240868bff09c61b043638b350c260d4403a80790832011c0d08907132e06a45ed88ec821b24cc0e081c3134a00ec00b810d00863132330c3d907be26a2001c9330382070c00c80030042007c330810d0dce323c32e410d891206f423f8477090a070c4a5810d134919860de81c3135e04344a8465d837a070c469810d119118760368933037a070c5bf821580320852216c1250d950856010801f12fa250c086c3df04aa037a036c06d000a018c5d4406d97a624cc10a806d13722354455842d071226dc1ba8387170e2692036c0050086022c03683810a1a312c286838111322f4408644ef89c60d3a036c0050086002c0458933131222cc46d801b112201d4306857b00da243403389670a361a8a036c9331312236c45980050016224433089cf0a92022c021801b00ea18345ba821509fe2f4c037816d178201b44ea8529171a13bc13185b10afd13be499800b1122010c00d80750c1a187460c421597a60014021808b1266225432e80750c1e2d3410a89b9130222dc5a58948842b022c44a893317a61974386800500de08a410a80670116010c44a893317a6197403a860d16ea183c5a68989129a22cc46d890d18ee31bc3308bc1135613bc4e789d50d1a274a32ecb8f000a002c47a865d070222465f7837f138d19764dc88ab07120e1c4db89a50cba22425f7c38106f610fc4d54b7f91ea26044c4898f0a122dfa2fac38b0be92f664c4838712f92f4e002806b175301bc1164ba592ce25ac5ff895a913f15242938578821b043444f4b8787aa2d42409c03f102518063008bf296df0f645cf4b4f8a4a15e2312c4ef0c492cf601d83d7173d2cee1bd8364966707040e1806b002d2c16278802d170e07aa529c1a700f1267e024807493270e0c529494f8712143c6264945894a076249ac89319b226a2495c98513922f2c4b1490385fe176247dcafb066d23d64c48381130122d60a68836902707040de8bd88dcb2ff45e941518dca0542045c005123a227c0878119118a01644464005902600140458cd490eb157c26d4005902607040e188b5000a204c43a828912462474409887511ea227c1de8027122e092c63b86430c3602cc47d48b9805a13c445c8c7691f7337446248f59026335443a808708050a2627e803507420a221f3c3e7124522f61bc850d185121d6409887503820b6c17481c3043a005c01882a291732cac1a746458c8a315a451c37d0706269243ac8750d96228c40948b7891211fc23b84851156092c4a548a3810e335243ac2ed129e24ac409891d000a0b8c13b88a3117233ac34088bb117a315c3238b4f116e21d467348bd91b6099c4b348bb9282099c46446818a921a0245cc92b123a228c08e82e305da09dc45c881291470b8c17682771256204c48e88a31132045c13388b98382070c3978087002d22de0e081c3006a005a45ac033002d22a60248bfb1795204e40988a5925e22862e6893c913b1ccc3a3889b85021c9244bcb6f0169225600f801b114111061ba837b088226e2449c893070e0e244d44893912a0e0c4494891891211fc23b8485129626fc28484e519ae315a084c2ed05c6070c0df810916762eca445c1491349197627e865c902f2cf41144813929e14c41174721934a1b0c4a3470d8a1a2dfa361c04b189d1a0e03a804b124d198604a810f0dcd19761ea807a8c2315245c645f589fa0a222e3c1c1037e110c0cc45ab89c613944be80411285148e0fd8256887f13f41ce828987aa0d6a002c91d000a24ca0a4c3910881040602381a300e102ce04a810f0169001616d82ed04ba335400280b3111a040401a892308ee122401a83e9049e0f1414483a90882204c0a483e7924e0de44974289810e1c8408e892a829300cc01885cb0291040600c888b006a00cc01888a9116a228408088b30292171c45e414985b60ba4155410189d22d2c3238b4d169e1b0452888af075211044558379176102ce44f800519aa006416d82ed04ba046408083e70512012c059811b11b633a4131827512ce146c1048ce50c9a0dec5a689ab174a01044a6411b8096137c1c0850d087d02ce0258119049e006404a8523023626ac020803f129a23cc5d2863f0c86191c2f9861b0c2602cc0a48070823704641bd811a8a47) (ReplayFast.packedGroup 6 0x254011815087b7128c0b881d6879b12d41cbc6ed0bb909861948c7c842b12bc19985e683db09e413e8099191d04561838114832f0c1c0f78115990e324a084c49703a103fe1998bf881bb0f341ed848a81b30124615408b969a2b02038c3a717ed01b602d813b035e067200cc2b304c10016278802d032d000e06e800300be045466a40038006223408a8cd5000a2294036893305b60ba402c8071003226dc46a811701fe228c27e8bc516f610ac153401980b2231403688a5000a01c402e805b0086045449981bd038607b407f807f0116045c28f80d701b204244d48245077a2994271801883db24cc1bc837d1352258c48584fd16f6147c600842b115e19342fb88f081ff01fc3a5407185c60174176805904ee06fc4c08985119e0df441787e100fe32ca002c11500da228449982ed05c60a2407f8071000a017402c8277042a07b448e421580b223120f6c05d07ce2464133807f0e5501b645081c103860dd406e83a50752045403689891372005c02e805912ce1bbc46d4115801600bc002406d80da023c08a4109837a070c0844115926606f40e181150213095406b406d822a0dd449982ed037a11fc17184850386023c06b80d9048a0ef42af806d19aa010c02e805900b6042413b8b4f089e0fdc2728019134a256c37788d2803300b400c406d928625f4016806c832f2b2420d411581060012084c115126606f40e180d704aa042208ac48908fe11dc242896b135e27244df8c1111b9042667582ed05c609e43978109022a01dc31f857b179624ac08b88ca822b26a408b88d28213299408b88c881ff04a45b740dd8006223203bc02d09e207aa038c10b16de022a001c8a1000501b649981bd0386036406b83bd048a09544a184f100330d3c59581ea800701bc499806d00060dd428f8bd900320e041c48387112619844d28071001600e440b4071926606f40e18b3316de037c4ad8125048a095428788d3128e1a8c00f857d16950066001806d12660dd428f8bd900de06f40e189ab06f60e144dc89c707b2006459980fe80330e144e3837b137200841ba82ed05c6002c01b8019088223cc4e7810911b609f4022807700e222a430689670c4e14bc36c8b370c9210cc1578bb9121901de0d081a30b8e243200cc10b02261b2c46d4003925e01bc001801900ee000c0368933022a0e5c06e8429072e0d84599803b111626a206ec06d0006045406e8b33007600dc01c819681bb01b40018077022a0e5c49981c1038603745aa842d14ca27244c2896309ca07b206ec95b01ba01244be88d30226085403a442d89fa310210ac97d19d608521cbc9330cc206f40e1800b008601ac03280df173e10b412a810b0bea251c6318074822b01dc001806d12660bb40de82e303860d1c08a83970016010c0328277085a0f6444f8b6f01be042c122825500ea2c144a188bb042910b64c284fb12c510a62168963009210a2216c2ed05c6227c21682768853143c21444fb91ae044c67186a4885324cc17682e3113e339413b4397822a01b40378cd5007208a21a8c11300e9085630686130af61b1c6158ba483db012435840dd80de038c36580dd021604942848963009224d208ac00300da2ccc01c810d80de08ba06ec48908fe11dc24288dd085a272203bc00300da01dc086800b007600dc01c8215022a03741cb819709c614e400586c10d8e2d34309807500f2011c0d081ed0b8e238a0f6c1ed0ff5065e4a388eb09ca26bc28485350d822d3433340dd801600ec08a803901ba251c46984e5008a317403a40dd8016045401c803707d601bc49981bd032e2dc41de813101ba0914214860f0c262d343638b4b17fe30a4472850b08360d42214c075008a23120cbc1bf0d0e2cd430a86c100ea01e46148045008e068428588c111c20afc0cb435192a225544a985490b0e13ec5c64115837e042c08f81151736233a10ac10d00160854085811f022a18f210ac10d001601dc001821500ea01e402480470342171c47e421580da043401c8037007601dc00186130d8e08541a88049129d0d4630986c70c1e2cd4499895b174a239c2a48527083630a44b7850b09f625cc2c384da842b251c4a084e318c9043603b800300da24cc0e081c3166604341de83df042a0d4421480750c1e183459a857b0c3a2dc44ad86a5002e019432e44298382070c021801686a3000c599806f03ce08a210ac933037a070c085811f01ae1814595861c821b000c599806d00de24cc0de81c301ff037c12a822880ef000c037801980322ccc116400380da24cc001810d00ee0064010801f003a03fc1ef892281ff06f40e180df04aa251c47284fd08560d7a03bc933037a070c03b80ff042a042c06c8b6f01ae10a412282550d0e0d44532421581fe01dc386821488530ef42778660842b24cc0de81c3136e0f645b7812501be23541228255008a252403a8641169503fe03b811f01fe183c34140ff823e24cc24481bd08fe11dc24281c3166a2d3407f892316e20ef406f824504aa2d2c386894a81ff047c4998489037a11fc23b8485038613f41ef835f01be10a412282551696252c4a9804b0a1a138403a8bfd184d01de499800b007600dc01c80ff042a0ef40638077166a13bc4d28661128e047c36140ff807200dc0058245018a01dc5a68b4b122d01de07f81c1037e183c345807500ee)))) (q (q (ReplayFast.packedGroup 6 0x18dc25b4b4f8a5e136a5a1c49f0c5e18c457c86a903b2045c25b435f87be0d7a12fc25f06b11c1624e8b64896712cc3824397872e12da59fc285050e20020b5c13f02d52cf618a8b5e9677265c5d04a218822288240bc1bf102d2cde46781ce96670bdc0e445dd80961772571c41315c52cae58f8358964713dc1ae425f8082097a1e6c49d07992c7e18481630076072a589c29305d60a544a74b09861222a446782a6960b0be46704afb863629fa063c0c7002d28861498a2095c70a4c5dd4ac98b3e0a9245bc08f026100de01b88b6958313f41ab435f89fa0d7a541c17914fd18de31b81d694ff127c57181d6948317441488a408033014c00c425f860e00ec01f825e92bf0184031895e94e30c240de8a6d91520bca084c26b04ce29c2065c0cb0211299624f831314bf12dc31b81d8944f026401780da94470c6c3574a03893e0c4c65d4899802222624e4c08d026126e617f863115fa19042ec80a31391056e067815b0395090e006824283a70c2c0e9449586060c8c4dc4165892a0c2c06781648deb0be42ec463b8a561bd2204c459081107c60f8863a93ab07cc12b45eb8b6e17aa4e9c3b50915273e2f78c8a879f124c24583cf086127262a9825a8c77034c12b429985320b0a2c6c20d065218ea20ac4150b19271e2e189c68d77137c35d49c78b921632479c4071559227e2e9829b05e518ce57c86ff11e515062a0822c852f227c3194273852e13ea04ec273013926fe10b82768b2f165c5ce49b9847226bc381863911e526de1878336935f0bfc3188afd135d23ce18f88f28ff70c5c3fd49af8c822c7c2ec489180b2040a2b9c573112126ae005816a807b0a9c01e82a4935309f413c806317351296252831f03ad11fe18f847e928b0c7c4a2448189260fa424084308b5f064465541ff83fe0aa210cc2910b36166410c456d8baa16ba118c6ff0ada0c5c0dd8af90dfe251415d80e30cd608c413e49a58322063400b42bb863212942e382bb03ad0aae2e982aa932f00dc01c82a8921b00dc48642438016040a04ec09d0485235624b830911a9263e18481631219262617a8338913f18b40d645f7861206f424b85f70ad6227c38644218b1e051c21048c58b3a231247ec4a5063e2be437f88fc92830cac4a048178522205a10dc227045e017410d4341864e17bc1a04195852206524c2c325160108961008224930305b40d6497d96260cda4b9c2f712df05340e34935860e07ec49a4949860e07ec4a4496b88f602f4050456d8ada177a4b3c58f0549258e1bc8a028c770c7c31d495f85220b024adc1e100c22c024aac30702c6033c0e5447988f20782137ca6d144e09bc53f495385ce095a4a8c02f0125253e20b848a920f128c18f84a102f2241a14ec29d05e5253614885b70585252e02d819c929300bc12b463b847209dc59180e30ada18ec4a241fd83fa04524a3c05d14bd250e01882a88c7718ec2ef49418322326a452c33111490d1e1a3841e926b033c12b4195832a0b121e1c3c30bb12476148882f161a174c48e4933861e0b2c19b492f925606723bec4af06661df2495c29302760a8a491c2f90bad24761488b0d0652175410c41618b3a0584154491983de096a452c5750ae6229248bc59b03ee0aa2486c1f50545242e198857504f214b444949078c76075a47ec5c718fe075a47dc631050e23d633a83388dfb0c5437e48f38bbe2d0c4a248f1927a24fc58648ed86761902475c46f193d239e2f88a8291cb175411e82f2905f0c1c0fe859b05491bf637986fd08fe20ba471c183183923862a9819683a703540e948dd8636076246dc1c105262c2a469c2ff11a6071a45dc0fd1175235e0fd815f055123560b18cbc91a70cec61148cf82ae058c00b48cb96260ce2464cafb067123161848ba291832bec0ec477d967e018c3be48bf85ce0b6415248bb81f6005a45bc155002d22ce14888b28c03180401548b3841a0b0a457c2950b322d82455c5b516b122a61498016914b2c2c14a84da83a7125c0e948a3841e03f413d48a1892e0c242fb81cf03c615ac44fc157002d094e143825285570a54179425f84be0aaa44dc8fb16d10d7e01d835e913300540ce4895880a2ab2449c4af066617aa448c57509b522361428a4291170c3c584482f8cf60cda129c2f916ce094c37e82d10cf60ce240bc32b05e5059e18481668ff705e425181d68fc307dc117421989b616cc10c82c28b730a44336425f85ce097a2d9c5b30b72136a390c29114451c3618481ce8dcf07bc11746dd8472096236cc2f919991b2e1be8ba68d4b13c45c046a38a1a309a34dc3830d7917761bc8c0a8a0316742ee44898a021222347c28511351a360258b3a82030074080468386123252336c307192519860278bde8c970694325465d85f6333a2e3c4a50b8d128618c84a08c830bfc0e4463d805a30ba20dc05718e100ae015841a8c4f0c2c6414167892a059a30ec03f0d1d18160348c4480ab01545e045138a2609ac5fa45f7837a1a6a0f1c1bf03c517d61d3866c8bcf01ac36c416582ca074a2eec2911745171e18f85dc8b570bfc3188afd038e32446114587829a157e17f81c689f708345d644a189423212244c357092e32fa23fc4a515f21bfc0eb82b70bb911de24e84b488830324658442d82de2bc2214c32b052206141fbc5b705890f9e24d84b482a3) (ReplayFast.packedGroup 6 0x184c03c81a9054223ba15fc2c3040e087c15f82c106ce14bc1a78bdf09ba11141cf85350d821b1c59a861306ca26544bf8905023e294a1cfc98b135a243c08f8021077e011c1cf444580d614bc62f441b8b0618021b3c02b12510d960108a50858300ac10382c105cb14141a78928858307dc17282bf058600ac10385d5069e270c4d38a110042264c36088ad166a2dc41de82c113790d3e2ea85d3169d0b960158207043e17542e989bb139a14bc1b242bf858600ac103821f0baa174c2838bdf057e0b941b289cc85cb081c10f802b0586141c5ef82bf0baa174c285834f023e0b941b2c4ff09b50b964ce8ab70a721b1c3098a5305ca24421a7c02b0baa121c178847d08ea260c4c8898d09fe18ea15fc34f132a26b44bf89a70a16047c4d985390d8e184c5298905089a0afa1a7c507098a00841df834f0d0e2cd430a86c10a72266c4c589bb023e01ac03c81a718be243a172c445057d00ae015888f05ca0bbe103821f12610b961c085390702143402586888593008436086c7166a184c2778075077a042c08c8113114e2c3c46842bf8ba6174429682bf0b7d0b0e015888e858309542b442b58a6a2ff44cf4207856a081c49842b58a7a13e4159c5d50ba6136a103c02b0a6208b2102c13b036206720a4c3c5069d02461c38c48811f2f3445e406989be14ca015c21d005601a415a814906ea0b241028bdf188610ac047899912c20b04484408f859208145e2837d011e149448f85c30a661afc2bd820712f625644d080911795081e4bb80570d4223fc5e58912840b081c1bc820482930ad4034802b06ea08740a4891f05660b944cc89611212269c161875a85cb0de449242c18c9623ba0a4c2b500d200ac10e8149125a248449d88f912360e0c285875b124a15ec5e286bf126e1384299414980be0ad4034802b06ea087401982ef090e11f417282eb0906052413c82c117d205140f08017020a0284633893b118e249428582c38af6138c61242c180be087417582b500d200ac1ba803305de121c24181270252028400b814506de141c267861d054226c429986bf0af6231a15ac02b06ea0da4015806906ea0ad4159cc4308560aca15ac92506f224a2159c2dd05d62f1415342078b862712102c5c31369023e26f84e11362272c14489d880d3088c498402b843a088c17282eb17de15ec015899b12d2262c047890f040a26ec164839913ae0b0c5ec8068840b00ac1118bef0af608744b4898b16ea174402b841b17c22e4c5e58263055e14642198bcf13a1023e2ea85d100a62f8c1598bcb0a0e08145ed89d080572fbc5ba857b043a0b94175895700560b040478c010a1e0d9448088c306ce245415a8be1040e2424134839909da244a1b3c5d10592242402b841b17262f2c1318433179e244a1b2c50f0baa17440298be3178608245e589a11346098c5f2408f843a246a015c21d0a721b0459a808f0a0e143c015891e811f08745f789570af6174c2e8808f06ca082c157851906ce14ac22685be86cf2dd42bd8bcb04160abc10482630ba617441b385bf0a4a2e544e043678baa174421983670ac914664908bef0af6146449d4365811e08745f78b7517ba0d944b04369888631e2015c2eb05ca087416482c30baa174c5ef84db12ba140c4b8802b11d2110c036408f811e2d6c1b4456597ca27021b4c21d06d1023e10e808f06d324a402b891a8123266402b8958811f0874047891b12420ad449d408f85d60b9410e82c317de255c2bd85d505de17440488277011e1594600826906d2237a2b2c5d50ba22334135836912d9023e1038821119a0e540478965022e1ca2048c21d17de15ec04882071235024610e8bef12ae17542e88263012225d413489dd06d3149c2bf4091843a246c10e8bef12ae09a413182eb05ca0b0c02d8565109e024404785d50ba61744081889908660da42d684db0afe160c28189da909f087417582e50586213a4abc57b12ae25ec3ad88ff17e2264415a8be113062f761cc8bdc97e32dd41648b9513052fbe11186bf0a7224c25f2c5250afd2f7e2ea85d30a0a136a5edc2630afd2f664b482b505de0b94293827913a209a41cc8820923f14342878960918f246c48f8c01118d26c627184e1136115f628d86610afa01da5ebc24d03d52f4e027826717052f460288c028e9f156c3a74bc1892630ec2184b838a1e2e0a14bc14d052e25ba5b2c313093e2d92452c5d111492eee33c867109692ee61838b0b11ca15e2327c24d1031165633080b30c36193a265c595099615725d6c05901252e9e00f80749727146c5c94ba5849a07a25d1c8cb15e512ce2598ca881631e043b580b10ec50e5e24e83969357004c4d54b9f82de0c5c53f4b9d865e12bc51881e102fa22ea5c7c34509712e36290836a97030c741e6456b837a15aa280c3090a0110560148c2c85370a6c20a4b7f85da000c2a982db04b92dde0168c3c94b7018452d4b1b8a7a2c6a44fc1c1113d13d627a81fc96bb12745ae84b480d3110c0344b6f862a0c44187882896c30bf42eb4b5985f607223efcb670f391f463e884a10fbd037e008800b01bd2b8e0aa8ae296ab127424f849b0fe9288e0748a2286770cec5b343db86260f6a5a9c06717552bde318864101460c1c12e82e70b5523762d5864105ce2bda1b8c0e911b901a6034837081af004400580d68c6f)) (q (ReplayFast.packedGroup 6 0x30e2012c04f09e2001c4f98005153e092c63b810f012a18fc137857b07822f2c555801f91da2ae2003c06f03ce0892002c1e7044a00141ba857d0a36015c0038a95005a0ddc55580251512007c3268b4d185a024200fc2090cc22f8c1318a2d149a01646068b72800f00141ba857d0a36015c01a85f509ee0d741de8419003e042c5e283a3157a28fc01484150c7e190c2bd861b0cbe19841058a2d0246287c12580b5000e189454482cb0515007e2be84f7000a0dd401a835d08322dcc5e283a3149a2a2455e8a3f005204d40d28624800b15f40f3801f13e6022c55583ab000a2a541448c35156e096c1278814800b15f400f89f306c20014374401f8afa146c02b801f020a2aac0308a1f0bde04640a484eb0b02098c55b86811571041600f857d0a36015c533811f1572213c28e860f0c1a2d342bd820704122adc1318b8480c3007c2be8c35152a13c4030863f0cfe081c0f5863d156e09141de856680c3146c02b857b179608243308ab904c628b40838125013204145318061176915f60f38201044d0e9e2bd8c05180228b2045c51b0dde28b40458ab309ca1a8c32286bf180a287a045c6ef145a022c50f802f180a048c31f867f16ee2a541d3851f156e13ac5d2408b94ce2ae428d805703ce028c15a824b152a0e9c045863f0af60824131868104b62052045cc330121009628d8129024e287c516824b004a19842ca857d0c9a0ef454a8b4d0bea2d2c5594005811628fc00280918b962af2045c51b00ae022c326868b041602445c948fb97ee2dcc374ca9f149a1ba45444581909e2e2c2c0462983be0774237862887a70d6c1ae83d30792108c245435f88560d7a47cc00f001606720bdc135056e06940bd41c1838232945bf48f585ee2d8a33ec4af0cf915fe191857e83f31b4c0fc434f87060d3a034c50900d10056007801491df0c8453c444b86fa2f421e8c3d1089523b61ca8c1484330ca410c425f9582097a474c309166d237e1748b128bdf009463744f582ce2caa193c4f309e909fe19385ef04fd0d161a284b4912f0cc41794601861618022efc94504d6177a137c025112e07aa084c10904de28ac1348a249183014c5e58ab917862ac2088c2f70626127c2b283390222230246cc2f717451c1618a87048d2f105c34b48d3884610f2468c6a907cd09461288a1d049f093c4688a128a8b0bdc4be897286e3127c1b842378a8a08da468c24d142909461278a69049629f2127c251049e2972466c8bb14611d2e3a588c987e61d4a3a7c74f0e49184613e861104ed015615b8054918f0c4c14288c906e116fe19780f903b9129e25385be91870fc425c4015802a004c58448b99296003c5b940ab85ee02ac47d8b5889ff08e413b8b1909fe095a077c0ef0ae122c657c8af08d330c541e640dd874a13f45df8b8901b90fd61be83f50d32300a456c24f0169229e580862985aa07421a8c04506a1157e032836c856330045c58c74827304e4158828f0c5205ea0a8c55f02a2190233ec5d1066619f221cc40b093610e2342c48f07f6130a02ac055086e1a122a5c125161d112e2a5809b0775111e1bf8c72884b0dbc1b684d50896111c06e835b158200341dd8424911f017c60d45d5823e314a175c49d0ba90b7616e802b05d624fc2e482a490e700d41ac484f80922e9a410c12912a106be018805b035e024a394c31305ee07243188b4311e91b8e194823905222c3446d81c316fe243400b895f137d1b7e17382d90545031e05d80c68db7030c57741a3948a27a40d18a3a89ff13fc30846d7801e2eda0fcc1f910e51b4e1f688768d9b0a1c4c446a1851e19aa344c315093a15a2343ca330d51192607c832f167118ee2dd8bc68c6f0be432d46219406196c1358b5c8c3b12b41b245e5894e1792164c2f7059118564f78a87035228f2084c0e30211181e1908b7c8213042413746018192095a222c49d08890c161828c8c8bab181c2ec45d386fa0e244fe436581f20d922dfc5ed098516b617d824f039115fe182833e8ad30be45b1456585ee2d92296c2f916c914ae07085c3112514961c089fe842b17342e282148a33182c1ed450382e229fa1a2c345066d13a6195818516f9132e1808ca0839b125c0e643f785220cb41fb44c586f627c2243c2f9126511f618e8b5c889b0cb44a6444587e212da1f1c32518b50e7e04a80ef8dae18840774077849a01da0e7c46f039d0d9e24f83170c6d0d961978b00869f0e1c4b1433b86761972177c30105cb0a442d542c9862a0cda161c58f028e234a160c8ed12050afe270824f0a661b0436686db09950ad61e088b8804f13a4013420789d62f5a0fcc3ed10f107ce287811f0569036613480d88293046402486de804f009c0a44091855e10cc036406b8b5a150c36986e28057081c015837517920d9a015c367058200ac15f82c3040e087c297834f09fe07cc0fc806b05ca24c417782c90a721b1c30988f9008e069c04842ef92f623fc02381a70a722ff404842e58216121c23a82e50232044c32483e311622c3c46c42e58c92261a035c2070a5e0afc161821f00d6262c4bd89870c920b92035c207069e07e40f9806b0a5e0b041618c5f05de0b94164c901008e0b2429c42e58a721b1c3098a5311f10b06492802b80560b9410342bf858600ac103821f057e140c1a789991376260c08f85390d8e) (q (ReplayFast.packedGroup 6 0xe6454f402d805a007c0038a95004a2acc2718535164e1afc1de8b7500962aac1df8993156e287c1cc8a9f089628b45618bbd04aa29aa016c007152a00b4022404b8752007a024c3a91555007e0248a810d8e184c35f857b00962a7c0038a95003e27cc010802515660d4451684ed17662ae429780d914e5012e0038a95003e27cc01285dd156501260038a95004a2acc2718bb10a6e2a7c020c0251566143c00e401f804a2acc0208a9f003e29cc0038a95043a1a945354041803a007e0038a95004a2acc540801f0d7a28b200fca81003e2a7c0178aab024e101c2608abe805f0094559850f000e2a5427186a30d7e264c1d38a1e803f2a0400f802f1459007e0038a95004a2acc271869b009e2aac358801e805f2a040128ab3000e2a5427184ed15721ac4029808a8053001c54a80251566023c0128ab300ae300a00cc1b31171001e00c89f300522acc003822114e5001e0148ab3003227cc11180068053010400c83a513e5006e10e8a728033006400d83a31565006e5408a890a6201bc0308a1f045a006c020837500922a7c0258c6d14d600a40318067145a29340d3802e80c301a4024806080d314c45d44061953e2a24034802900ce0182034c531021900a65408049153e012c286804106ea00645448029143e006c08c80750c261b1c50882a1157900a654f802900c329340d3850d00820dd400c839d06be2aac55b86e5088d00a600c803f0276005c21581b100523152024c38d0081011610e8a6a808300642178abd09c200fc21585f91886327454083bd14d62adc12681e90c862d3436786c1098e1572003c00714d500a62b58b6a80330064540401d979229ca00cc0190866012454f8045145a00740148a6b008200945598a3f074a2f1455e84e100c208745558a7306fa1a8c5e68b928033012454f801d005229ac0208045145a00945598a3f074a0184555837d00310186093821d16e62a240488a7280330094559801d178a2af42708049153e143429a86bf0af60094559801d178a2af4270802914d60e945a883bd0a0a2dec20c8049153e14340208045145a24e449d821d151229cc00c83a717c2293450f82af03660afc0cd8ab703b60372024c01d008a28b451f888f0a5e29cc1c785070abe10cc2218a4d0ca22a2200ec02914d601145168025156628fc49c893b13e600740308071153e01241ba838918862d445558427079210ec2af404994e627cc559804900f201a42938ab8809327cc539804900e62aca038c9f300c229cc0248025156628fc00e838100e201ce555811f18a101c60128ab3147e00740148a6b00e62adc08d811900e101ce020843e80d3143c024804104d21ac40a484df143e2adc1ef82550a9501860128ab3147e00740148a6b00d22adc0308a9f0236047c08c8aab00e3319c50f4061804a2acc0388ab90a1201a455b84df008a28b451f852f00e601e429a8aab0d8e184c030407180d22adc0128ab3008a28b451f8529151206a435d8a9f00e601c403cc38b176501a60128ab3005229ac03486130d8e01e46308aaa80f328e45c34069804a2acc0148a6b008228fc030843f155501861c4811f00c201e2014c045145a009451f802900d2079c117407386ea2eca034c00514e62acc0348b4d0d8201cc08b8a9e80e7018c592406998ae2d2c1038a1f048a2adc1ef8bbc808b0094559806914d61394039804513e60e3c1d08a9f1556112c5e686a2808b01cc1ba806914d600945598a3f00520114089835118da04043078613143e2adc5a686c709fa0f7c5a5824500f62ae42848c6a80e701a4535800514e628fc0148105156e081c5a686c1004a2acc039811789ca14342994101804a2acc0348a6b147e00a410386470c26001453981010d8629343028a9e820b01a453580251566139427e851f143e043c04a824b04de0ef41ad80b5806a08ba039cbc9153d01a60128ab3147e14140398023003a287c4f9821d14e63004329857b0d221afc0348a9f08962aac1d08c2080e701cc4f9821d00e627cc2828025156629cc600864d0ca615ec30c86910d7e01a454f844b15560e841448b5118422adc1de8a1f021e02544564069804a2acc539850f0a0a24e449d888f00be0e3c2938ab9016a14cc03484e1156e109455e40b5951229cc0128ab3147e02463258a4c80e700945598a3f005e01860d48a88805f00bc1ba8061153e0e2c038c5d515550186017837518ea18345ba81130a0a046c039844b156e2ae4555854907aa158a017cc750c1a2dd41588a7302262d445e48a9f0236112c55b83d5155500962e68abe800f2a04002c00713e6001454f8025152a01c42be4025800e27cc0128a2d005e2aac0938060805f0094516800713e6001454f802f157213b41ba839b056a2acc50f850f158500be0128a2d000e27cc0028a9f0a2a024415a8a1f005e048c5618ab3073623ea048c005153e001c4f9805f06ea0e0c5a38ab280c30094516802d000e27cc0028a9f072623b45598061169618fc2bd88c101172f745264061848a09341258ab7143e0f645134025800a2a7c00389f300be079c1008025022e2aac5a48226804b001c4f9802d000a2a7c02f802515561a6c5f38ab2804b001c4f98025143e013c13380e3000a2a7c02f8201072a23b44108129157209ec5e5872b0c9a2d341038ab707b21cb41a4873108a6) (ReplayFast.packedGroup 6 0x176c21985b5000211643a58a49155a17242e68aa915462a1c2c1850b0b521bac34a86550d8a1d6c5378bc9153222f41048a8c80eb05b402a84b100ea0cf4202819308b2110c3a581af0329064e258833d080a01ac2da800100aa0c2c0e580cf08b2110c3a58c5916e62ab451e89ef15322a342e4837b08362aa203ac06b061606f4199818f03b6064c03a8163173207ec12b407583b601d20cac5f9153227bc54684b906f61a9c3a088b10e290156228805481ab127c52f405580d616d42ed830b096210cc22c805508860cf400081e908022ab454c85c90b9a145c5548aa30b0616a434a86c5117a2a342fc8c590395015622c806b0b6a176c258843300aa2f2419e800103d210045378aad14920af42e684c915462a1c37586550eb5015622c806b044e035462c84b108b210040f485b5032a29245468a99000217242e6851715522a8c543858306f20152113c4ab0b6a089c2274111850a1dc204fc54d013e0eea035c45900d60cf411e87490ea21d3417c83ed09721aa457e81110bb108f60e8823c8493163c336423d88b20cf4228820900d61d143a0874306920fb425884011519089e2388028844b158443a41eb83d6005a105c3f110f10826185848904bd081e2e482a68403170415341fb80560a720f9ca09069e149456d41db817a076a0f5cb99186107a61f983f110e1076e0678cc8831711cc0504189847224d2074c2391622020449a80e8830f062c5e3408183de020465c417f831205fa074c0bd002d01ae0c3845b00d6127c0de8787096a1a9c57c837116d220f448e885680d707a40c3831f08b6127c19e8433140612d41e68b5d01d21aa457e81db173e144449186f50b0601aa0edc43303b61dfa0f4c18708ee1a9c57c8371094a116c0c381bd05ba1de40b78847161a20aa0f3c3f110f5076e1f88445167a06c635386a90d662bf433d86ff0b8e248c37a8b050b06139c23f86e0830f06c422d81870fde074624e8117822e12d20e7c5910d6d044608889228363116c0c387da832b10245564187830e06c44aa833d032a20f444686790ce2230c43d41b192aa06c40c341b585f21c120d8c33d032a127466381b10efe12d4359867b111a121c41141b1822e11120cec1110bb101660498b7300b2077a0c3c45110ca0cf44308459030e12c427a8401151a0d2442f4195895a0cbc58081e1031e22ea0c3c3f110c106061f887e282ff060400b415b893e182c1b84103820609da0a9c62b001105262d8857280c7162c6034045865e08e41858149008a018c45d88e312d62c02022c17d02a601120a4c30b02b504f63048bd4827717fc26641258c622372091c49f0fd5047e0df88a0823b08ec4d2411b982e066208cc2cb1135045e3548afd022b248c37a81118b1e2382012c2f90049043e3948111021e04745324113935e1aa2086c60716a623ba04cc32b00660264378410583de26e2081c14100ce0672080c31f03762be437f82bb0cd5036618082910b56036206ec62f0de616b448140db85aa23f206cc6390e0603462e384a50b4205b430340cb8c5e1a9c3798641078612da05fc5bb0c0d02462ce84ca811f163c650408b80d22c0203dc0bf01a2005a03cc3330b7a065203bc413031e055c39e40758616072a038c07100e702340db407182fe061c36d406f8c5201a607a8c0e80c70cbc45d81dc80c303d466140578aa62462029c83b01d21fb2027c291131e250400b404b95f21bfc2ef40498652307a023c2f91116248a020c0650da900e636d8a2f014100ce25489a503c100be29e81ef0c6a0c9c08a823d0b32136a016c2d10492091c46581c880530c2c0e840278612032a012c49f118d00861838a40803f10f4245401d83f622a200dc0fd01f6005c4d28272800f04d402685f2800b013404a85fa800300945598007152a00041bc8a9f06ea010427186c9004a2acc0038a9500020e1c4f9838315560de454f800514d62a04476801d08862934460801a803b00945598007152a00041c389f306f22a7c1ba8c38800b2a240008375000e2a540128ab306f22a7c020838713e600140d981b5149a28fc333863f0af62f8c00e400580020dd40038a95004a2acc1c18aab06f22a7c1c389f300be208450f8a81004a2acc0038a9500020e1c4f9838315560de454f88ed15720dd42718beb000a092c3218a730cbe14bc6698bb314590006540802914e600044f98007152a008401786c70c260d445168063003e00940138aab075a047c2978032804f00a4539800113e6001c54a8021005e1b1c3098351145a018c0128ab30d822cd427783bd169a24e449d802d004e01dc50f8a6b013204945cd803902060cbc45d8ba101b609c418582f3028204f4022c1cf03c100b655b802914e600044f98007152a008401786c70c260d44516802515661afc5ba801f008a2ae4284868d005901162948275170900ce03a804706e6110c526402f804a14e45594029800227cc0038a950042009455984e303e62aac00f8029005b0e4454f4001803e01240008ab7150200b4539800514d600cc0128ab30a1e001c54a8993005e1a6c50f8a9f145a048c04c825500be2ef45d783e111d100060128ab3005a29cc2878a81003e001c54a84e30a6a2f4c36086bf145a2cd402c8027143e30140918099153e0e545558a5100022e5c5c1402d804a2acc00f802d0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x140a016c31501ba0be437e8101005a240a06ec67301ba262208cc91d05e206d2065c2f7093e0c4c25a834504e229fa056c2f50231015643c80550416015411880ad00aa095440c4055819612b41b280548507087409540cb81961e12118c255096210142b3874f154908ae106822a831f0ca45c8417b965e202a0adc2390c01032e06587ec824303cc07b8016819705ec24f84b5019601543538af902422bc2065c0cb10cd04860b6863a819701542bf80ca81a31a9c3548af90c622da414540cb80aa1ee43f682ff067609fc191849f01a2207c065863304620b9c47e880881970bfc06540d184fe125444340898606323202ac87900aa022413f88868113022417e855b05d5022606883f101120954391408981a20fac02a86d30f0a20640908325095a0f8c4ad81e101e2063c0448cc882430c0c646817a81133294044813281a3056c06880ad815a0aea068c12101a2095402a827f0541056e09080d104aa1ff2090c0d100aa04840ad8cb704fe095440f415b824209fc3ae412184aa127425b86a915fa0af40ad81d5095a206425b86ad0c460a0c0568120857b2d9c392429f96ce1c9a133cb670f91034622c80d083ab2d9c3e3419396ce20020a9ca7b04d6099a068c19300aa054c13f884300aa054c0ea80d082a7054c0c9c05509621fb419284ad07c607840c7829f07fe21dc2e68443032601a20a9c2bd00aa09fc19381530f190c9e25c86a70096215423f8a7485a316ac3cc42bd998e0af43f642c596ce206215ec055064216ec57d816d058a0b5c646426781c6099c53d41ff8b3e05a40ff426784ce0af2164cb670ed50a7e1ff8aac81a303443b8428b8f66197440540d189721a9c37f8af90f9a034414541218242038c4c2429d90522e7c3e7428b8f9a2e7c413427387e21c2a138c1a50d0d0996139810b04e1082e105875283f70a7c0fd4033865600ca0f4c31303d1092612a888083cf08e413041cf865222ca0dac3070dc506c62518518832f0bdc310405580aa11640fc418b85a229fa0bdc7ed02a72e7c42a40ed83ce1d52053c2f70689015e165818a80ab0a74219819700ae03b4053815300aa05ec0d78b3d0a22127c25b86a715f22da43548afd086611440d888310dea248c2a18593039d06c60d78b3d0a22127c25b86a715f22da43548afd08661bd449185550aae160c35b417b893e12dc3538af916d21aa457e883510520a4459789230492200202ac7cb0f9e127425b8b2f0d521f1457e805482a71dcc3b2849d167a06c425b40a7814e054c24f8313096e1a9c35486b315f218c457e867b03ae09943d3828b165e248c14882490f35054e3e587cf0f1e127459784b70f8a041608286a8814f1dcc3b28313093e1db43af81af096e299435386a90d662be4318867b03ae2bcc59982c9026a01340bd8023014e054a076c82b00af219c14e8057093a12dc35386b30cf60a24076804b036903b624e84b70d522bf408a87c680af219c0768197053a015a16ac7a30f66248c0f78291060e259a02bc3110fee127c25b86a70d521acc57c863115fa19ec0eb828904ca1f0c40c805580aa032402b86f484cb0bdc57981a519c104ee1a6834b027503b614e8779086603b43b3419790ce0b5424f831304ca12dc35386a915f22bf40eb816d0ee210b417c86f50bae154c2c7819707ee208a0cbcb2f07ee065c3fc426590ce0b54193849f096e1acc18986a715f210b40eb816d0b6a29940dd8855065a14b417c82650cde0a341624327886603b6189849f096e1a9c57c81d70d6619ec3548afd14ca03b40dd852d05f2175c58282650cde161409c42d5853a1fb2168c16d07ed0afe5b38802857b04c4553894714dd0a8638e872d05421cd215dcb2f16ce156c23583c685630a043b5429d853a21e2150c49d165d0a761508867053a0ac43fe825300ee1cba15ac2f512650ac61508867053a01dc25c86a90d662bf433d8b67111a1c8a150c867053a01dc02a429d90761e143dc82f7171e0c4419b82cb198e215214bc48710a90a2e24387a485130c44140898883170bdc4db4077895a01dc0c580c3016e01a466481de831712b403b816300de3324034818a82c70c240b181ca84e72034141882c83172c04170818b114d09c634782870ffd09be17c834484d31aa4092cafd192e049212fc0e701ca17fa03ac23903e208e4590820f0ae6227c03a425784ba27542b1425584aa0d0c02a425580aa0c0c19f82df0b9219b2127c1a713bd0936481879684970fac06a423d899e187a114c1ef117e2c4205fc16d017d089e316898083b7076c55a4209896a2cc42c3405590ce1d4c2288054832b065447941e9862a0c3c3eb405580aa043c3f681e900aa089c43e82090d5218c44b9845b0f09089e6638307037e0cbc11c82ab0ba228c4455806b11b603f407d857314c2007445d8635129213cc114420988ee221a0f5c49d177507a666381eb16de015417b81e906720a1441d41eb88b6331c02a81e903d60bdc5da816d04120a5c1658854841322343b741eb911a20da0f4c0550cea18c422d82f70f0a25bc43e405580aa1ee20edc379154106be24e84b2832b232443b419395322a8c1bc8381151a00d44f740c18182064c1bc84c483272a6c1c389ec81832a2c547838113d501d60f580c1002d01ae2e88239112d0156228807500aa01ac19e84b1080a) (ReplayFast.packedGroup 6 0x2882017c1c5016100a605e80470052044401b87bb0356028c01782c082230be4175802f8aa600ba014c029110d03460ac8206805302f402380d100521ee2068c0bd060e034444083e703121aa4172885481a3331c42a878503d6121a01bcb071962030c05b8036817b20640a2888681630be418883350036072c19c86750c6202c459940ab88a221fa03dc3f10f01019e21b8aa0808f019c02380ab00f60c1c12480bd0f55033e18381bf06560a44274882f11ca16ca055c7330ffe094c4198ac70f5602ac18a830f108610a441340bd824a234203dc15d19621c3406780bd08de238c0ef8891036d019e3a9804705f20a14188845b00cd013e0f780d0808f011c17c804f0e161dc466381110622019e440849b16c5013e023801b027a1ccc663811d1102064c1fb844d09360f9c3ff818d00ce1aa4660869d15fa1eac37a89230a020c2424b804f00f6154c2c7883f02aa328209ec2f90622331c440849b07ce1aa45b18afd0d1e05ec491411d80360ef41488cc711020f9c35486310d3a2bf437a89230aa6163c273811d027a0c544008adf12821eb4280830911aa125c00a8b091082328403d8155876e102c0a3834707d104f624d82f916c62cfc14383cd16ba16942d185430279011e3c28855066a03d4440824902b605542ed877d0b6a20ec243830f05961b6402384e701ea19d417c8979159a2b3c10182b90b060b4c11a819e82ab0cd407a824902b60b2c25885f115a105160f5828881eb126c18781e8806f238c238846f03c2077c16f80f500d200dc0a24061998a0614030815484270fe445b420185ce0a54308415581e202340aa81b6805f023401741e78b7e03e40be8183194a057a0e8c32d0bd500be01786e682bf0234095415582aa057c00b40098cae00220e5c2b10ef506c63c387750b4e1e0a0d6c329041a16cc14c41ab83de2c4411482c30dbd00a603b8028820309b408041518ff61e2a09ac13502a103462578333176a256c497409d8612174419984af01a22ed44ad8a31113223e44548a71119e027407082011125058e5da80611462063436d816300d1064e2db8893089a14a414881bf065a17445dc418986320a7200dc01b10f105ee2c7811c82cf102c1f386a90d3a107c355862d0d4e1a7c5c085a10b4a2df4266816d0d2210e434681aa82470c745c0866f0b4616940f340c9842e2eaa014c30b019200a4113411d860e06fc1958291194200f415288e5105e07ec2d9811c8037015400d81231101045e1f3811682b7099444e40d1861603240684123858a0f9a01cc20d08990086199810301fd006e01c801b00aa220424d84b50d522bf4491858f0d6619ec0918297037e00840f788be8247126c25a86a915fa248c2c786b30cf6121c3538af907b616e43ea4117824612d2068cbb5146223e452d81ca8073219c1a0801b80aa03440e8803907e2220425c849b0d6619ec00d811702b60b2c0bd415b859e0a1c243880a822f006c068803900aa22041f884b90d522bf40d88117037a07440ad832905220c242b68267031208fc0c7802b04320a920adc01b01a200e41f884b90d6619ec3548afd03a222340c9401b81a200e41f884b90d6619ec00d829680df22ec308401b81a200e402a888107e206c408b81d100de006c3f7406f822e0c2c068803900aa22041f884b90d6619ec354869d03a2059c4468213108100e608b81d101a2015401c806f1106126c25a86a70d561acc57c862d0cf60f6c0ad8231035a1c9c15a873e835b0cbc07c81dd160205b4237870d028e06b4165885684631f2415a87d682b7126c25a86b30cf62dbc118880b051220a2037c15b00de220439f8231893607a6165826e80df0c2c064806f0936140c25a86b30cf607a4113c9550c4e072c237815700d20a820f4c4870fad01be064830b10b608c416589550396121c0a381570cee089c037415b861a0c3c5b781e90e7e08e407c80c904ee0a0c0ad4039822e0744068805505aa0a2c441849b096a1a9c3548af915fa0f6c14f826701f20d9403085bf08de11ec0c6803911d10a2e16a8883093612d435386a90d662be457e867b07b60c94145872705121cd2145c0610522248c4c7858f161203c414543258f920a243e742d58616220c24d84b50d521a740ce81670eb2084e14881ef05461084336402981920c2c4aa80290396018423a81571732205a0cec0c903de2c4436f823b119e01fc1098ca2822f015406881d1022e220c24d84b50d522bf40ce8b670f4506760e880d100aa045c441849b096a1aa431881d10cba207a08bc2d5033a126c08b419d8f82216c16582f7136e19d457e819d008d0b56441849b05a90c8e08284b485ab0a4415784b50d522bf412282d5096a1aa4318830715e6051c65341d188ee1aa457e8b6703a220620f3c6570cc9047608e872083a3074406841898522263c4d284fa8037062400d81e685eb07dc2d942f189422152068c88710ce034402a830510aa0c6414e8880858b1aa457e82c4853b169c1e640d181a20a7443482bd864a2bd214ec2bb10ce126c25a86a70dfe128442a87b9093612d435486310cba022440c40d180aa0af4444886f16aa32043fb84b5036a034458e829c857b0aec13887ec8577015444042a183be01b4095428b86562c040ee846f00c2063436d86b884e30c7c281423190b62e7c3fa41b58636)) (q (ReplayFast.packedGroup 6 0x344208815905b20f3c22f8431122e0f4c036812c80f73264451809d0ae617842cb4077865e167407c803d0106114465785f100ee0b9c149810304ee0794107847b002e031c0504077865e167407c803d0106114403b815905520a9c16c827704fa087c0a6407781f201dc64c807a80ef0cbc0df856d054e0a940fd823f002e01fc03b408381f20a4405885af00f7024400b403d89260d540b481ff007a0414218840f0c21015e0418055003601ec440849b00ad053651a85ce8107020c2588031029a124c027815505ae0b640ad85f1119a242c33e841102b20ed448b89c709b505560278031096205340ad85f102aa23320adc45f0279055614980d0829b16741aa8169132e117c2038bc0820b0d540b48997090101de45180770aed02162cd808480db0cbc13b826101fe087403682a8810b04142b980e0806300c40884083809e0cbc57a4077842214f4116406f8ada0862018c031127e013c0378077004e17dc09e820f01061502037c32f037e08e418381ef03e22c8446d82ab00de1b7203bc4b100ee03e430e821308d101de09e84591102021403b413d8962065203bc0770e1502460638090823f09ec13b851d048100f617382d9007900c60a68215029a013c0828a3101f612bc0f1811f176a0cbc0188155027a233458188a905520a9c10e82d904f2178414d857282ab013c518814f845a09d429541058b3616642e08104829b013c2588caf0be1052e0d2824e8063245c3f0803116d504f60fa894280ef126c03b413784162252088c01b0f09015e25b86a915fa015a03dc27300f61c1a010c2e705220082086c13107b204aa081c2e7020504162b98892820303e419781bf04720c1c32480cd055613fa05bc239060e148a048c23f1861013e3c2807d107606d405b8029107601f4080810505220c04219804f0122140408685a107ce2e0416886a8809f0414148832100360c0421983e70d5216ac0278797052220bc1908301037a074c47285b30219013e3f887f707ce1aa457e87c7009e2d82082c301139d040605b802900fa0d04061c7d503121fda05bc07d093620ec01480b701860404191876282031de41888769004a1c2c53f8179033a2152061c0c3036a0f9c082879681870cf400d40b780fa20ec01480b7036a072c05b86370ef502de09b83e70d6619ec52187dc80fb220409e8101029620ec0a6807d093e0c043dc84b504d20c6c24f84b510321aa431886a715f20bec08881c680fb2b8c0ae8cb1016e030c36d817f00fa06da0a6c02900a720ec0a5831b093e014c65d4101907604f40a58055029a2cb413f84510636127c35784b50d4e1aa40aa87870ec2053c23e82ff02021dd20aac49f096a1aa43538b9f02aa053c4294155893e12d435486310d4e2e7c0a785870f61053e1808321052223f42d587ba829b20ec5118752829700a43f64147893a1c643e38cc10f2d012e0258688828b127c25a86b30cf60a2418d879f032e206a09ec13d110104e609c866a827b00a441d88670fda116c17c849f062212d453f86210d6605b433d88870f0a0fdc499885480a7014c3a9413b819a096a09bc7dd05021f1a088c147022104d623381f8824b04ec20e407182ba01c4658412386260be424f81bb07ce196c1378a7f0d4e1aa40bc817715fa0b3449186f50cd2164412386a0800b0c4c24f86a70d522be43188af103b22bcc599814f0296001208ec04d026a071a088c1d702da01ca078c2e50d5102f60bc8366814f10dc0004085823a021204fc243175902760fb8ac8810b206403cccc10f7101de38782090ead01a624c88de80c31a9c35486ff15fa128415f884480af0b243bf404f863a2d742b78b810b46163c2c98ca1028e059a023c86b08a221b2014c029057a219a01bc80d05de2012017c31d04660bec0dc83e716ba2e0417586a70d521acc2b785a70ab219ac3188123026e071a014c029008e00bc0278061006e12c403480570f5101a62308037037e17442578a31176a05f4295849917da027c4a7406180361dc2027c45b00a900be0148047004e00bc3d4806100d228c45da877d01e2238c042804e80d3116c02bc06116de220424d83e711ea1aa43188afd0dea154c2d68af70ffd00be0238029005e009c3d4402f8052011c03b802f00ae027403c4057895e167402b83f7089a074405881910a52031c2bc82ad0a9e01a44d2405780ae01e61f38838805f01e4017809d817a1aa203cc2f7066a12c42ce8107013a0a4401786a90c622bf40e48af30146051c65085f105b21bd42a984810aa20d4c21185b31636173a03bc029014e01e42288077017b18c457988b50edd029e663809d805e015e359867b00ad01de33a80578ede015c412402f88ee20f2014c047005200bc5da8a3101e2238c04284290efa013e10a8afe805f00bc03b805503260c1c0274077805e01dc19e87b880ef03340d5402f80ee015404e801b005e1d8204ec163013901de01380a700ee0c4405e856909361efa03bc0a700ee1ee205ec2810f41029e088811d014e02f208ec49b1101029e17b8311066a04742ce831111ea12d405382810d520b2c31882ad10122ccc1fb82e5031a269405182d900d301a461840bd85ee0c4419a80bd023b072c5b140bd8622082405e88f48223331c228887d0f0a0c440a6854511b20b2c1408808817b0a0440e40b1831a) (q (ReplayFast.packedGroup 6 0xd04004800500fa126c0148021096a1aa457e8031158e01da018c00500fa126c25a86a90c6200240148147006100e6004800500521f1a004c009007201ac01e4009807201ac010800902ba0c24002883b063601f424d8433144629fc25a81790d521acc57e867b0512012c0e6807100c1012e39b808f16c100e601c800510760c6c03e8a7f02da05e41fb8804807301ac010800902ba001441d831b00fa126c5118a7f096a05b435380730e4e012c38f40098072002402a803d800a20ec18d807d093629fc25a816d02f21acc1fb867b0512211a01cc34100130154002883b00fa00840d0806b00da0abc24d84b50d521acc57e867b051200243db87df05fa0bac2ac80388013126c25a86a915fa18c4353831b14fe05dc35780eb04660bfc320803d015e308c2c8800880db01ac02a800500fa20ec18d849b14fe12d40bc86b30cf60a24426802f0f5d01ae640800500fa20ec18d806a80ab001441d831b00aa062c02a806d000a20ec03e849b096a051435486a705221e7440880db05c901b6002807d07ce0c8418082910d4e1aa447e82e50f450156002883b00fa0c6c036404780de212201ec2ff15f204740ec400580421184002402b805614ea01bc6a70d521bfc57e8b670fa61f9425087e8800b00f40238021000a00dc0ae81cd08b6045c3548afd00ed00de03c803d008e008400280550f8e00dc44083e70d6619ec03d830f0fa901ee366871880f300f40238caf0fb901de0ea87e680c32204030884d00df0c5c541406180c20f9a036ca7f02f22012023c021000a011c01b805511020c4c035ca7f02f2215202ac15d061206f4148832900de328201bc45b00410016035805500d61e7c01b826300420684036831305fe127c25a8a0314fe1aa43188005023901b60358caf101901ae035806c8013127c25a86a7037629fc357866b009a0022035c49f096a1aa457e86a715f206ec01081a105fa2d842ec806b0f7a32bc2c887b50626196c501826f15e2048c123804d027101ae17e849f096a1aa43188afd0bb216b432d8047995e219a01bc0790f3e01e4023849f096a1aa4353810f006e01ac440807705220bbc19488fd102101de24f84b50d4e2be43fd880880d700dc023810f00f20084131843300d6203c180849f096a1aa457e86311846240c17f86410b56139c05480a5051a01dc4058807063e0f345ae85910dc101de24f84b50d4e06ec18b8a7f0d5e19ac0ba825f046d00de0238079093e12d43538af9021e01dc44087fb006e1aa203cc047093e01e203bc27f101901b601e87ec80d716ec0c34047807a1e5401080551982126c0234055807a1f1a023c45b110100f601e80210b7e060c0be80f902be031c4e484b108ce0ffa01ec021007a011c01e80551461015e2cc808480ab00f410a814e808f06cc5da403d804232bc25884670be204f2016c21f023d00863c2801b805a013c00d8047002e09542e88307004200f41488b0d127a0fdc22680c9040d00f6027802d0036011c00b833d0079005e2e8833111b60c1c066801716fe01aa01ec021005a09540cd8249009e32bc02385d10662236c00d830704722ca405180d303da15d401e817111ee293c15588a50b9208940fe403d87ce1aa4318803d166603d43c8403d935e1e4a00bc3070472033402a80b704ba275401e8016808f00b40278caf096217c447884b1009e32bc2f8802100ae011c21981710336293a02bc0210186011e027802d003608e412480cd162100e60dd84b50d4e2be418f8b5d079a251425285430a22168c21a86630cb2025c1d940318f321c6c56f87c8805b0084016801b00620aec3c087690ef61dac164833b02461bcc3b1878915f214043fd8854806332bc027402d8f0a00b4562815700fe235418481bd009e2e7c42a8329052215b410c8031054a08fc00b821705ea29e2016c021009e01dc01c87690ed61d8c3bd82fd0626037457c8af102da00b43c683f70eee054424f85b500022eec15b8ce0805b0c4c06e802d00f61dda01cc077009e011c02b80390f7e1ed418985028073032c4368271173e21bc01c884a80af013c0108077008e12c43cb87dd0f8e1fcc07a83e70faa1aa43188afd049a08342d6844d11cd011e03b804f00fe011c3da806d00ad011e24f843301960824023407f80421fb203dc329052223f203bc78500420d04180807700f601fc3e1888907ce2e7c35482e510b901fe13887bf01b22e7c42c407b8f2e1fcc1f380f1018501de010834100ee127c03d87c3041202aa03dc021068201dc18f8b9f14fe02fc42a40778f2e1fdc24e820908a21fc2036c5bb039d015e24f80cb0626215405687a080ab08fc07983b70176028201ec0f7040100c6148818f00560a92010c04f0062008401e832f037e0c1c11c82ab00aa03e432484ff018a02e411c832f04ee1674336820f1151015602a81bf123a167402b80fd01f601b40b28b0880db0c1c11c8b3b0a4601b202bc055037e24742ce8056807b013c010810100620954197859d037e247401e806d860e08e419781bf00ae03ec07e88bb14da2884015892a80af0cbc0ee81030cd900f6249835502d2103421888f908f10086088804f0062015c22880f90b3a0cbc258803d010601dc07f8021113201b407088af0ae6027448b8c99040901b625785d1065e167407c803d08a2124c0df807b002e) (ReplayFast.packedGroup 6 0xdaa01dc0b7025200ec05e80908183014c060803b025202f45c680b7012103060608485090600ec09480bd005210ec1b5836d09ae004c0558416804303440108bec81af02ac02984850906013c21e801c8183036405b893c807702ec05e8c2118b22d4401d851f09a2030404080c50846035c06cc2dd0915035e0de82db05da335412c80de81170cac0c6808a80e327944f1807113cd010661b80410261028605781c3162d0016050800480fb01f40024047808e0012027c04f000903563498004805700ac002402f805e0012004c0090009006e00d800480430084002409981320012069c4a7000903462f28004806700cc00240cf98d20012065cc7b000903263788004818f12f400240c589760012061c457000903062468004817f12a400240bd87fa001205dc3fb000902e62618004816f130400240b3897e0012058c491000902be2478004815b14845e48bb304f502ae22e800481532abc50d83c5151d0296231800480bf149c026c36f00be0132051cb23010f021c051407580ea1d4a051c03b026502862478c12813b2a445578065153901d603a887881371b5c5b9409793d601c44f840738136025c039807113f5026e56a89f900ee2b6204bc9f700b62b5a04aca5900e6295a048c9f5152e01a45504063952e2ab40318aa0811f31644398132811302240478a8f00c62a6a047c07100d62a2a046cb6d0b9d022654c8a8d00ca2a8a040c09b01010216116822f0bce310c014408384a22062040c3cb0775002e005835c80ff30e42af813080f32ab454b807100c601e455a407d88ba118c64e407b8dae035c08d4079971a2a8203bc38710ed01d61f7887680e70e1443b4071870621da037c38110ed01b61bf887680d70df443b406986f621da032c37910ed018e1bb887680c30d8c43b405b871221da025c4d90095015e224806280a71154002404f88ba12fc25d8c46808f016c4a586f7033100f643b81db152d00de37c80048053030443b4025875a00dc43b401186d6135c26a836d0022004c34b401d8346052c0124017807a174419888db024208e413b8017060e00a410781c100390116110827a80730e6461c4037806e07cc1a785d2806f07cc01b838506ee281201bca0106fe2b72017c4730c0500ae247868511d611ec1f24029847602e405083b904ad00960d189e1035228da011c17102e61f5200ec30705e629b400e80c505ae254a001c00307e9006e2f6801b00430cc4634401b829217a2004c4910e19001e2328005910a000e00280210052000c0678023060e001c01589af0e060bc2001c0210046001401483070012006c0028021005232bc001802f000e008c1838907004a2bf44d781150f5d00be0028119005100ae00187b88037000c3ca400982260f9a001c01b00420024017803900d6000c0148005008a008c01b831503020e5c2d388548007001419e8029000a0114011802b163a000c3ec87d10dda111201cc003005e00a400280450fdd00be03580090376008c24d80290072098c017831f120e011c0278b3d035e299425b85110b4603943538af9094a05dc21a846d0a8e15c4368828f0bfa0be4335404f809e008c017890700c1011e02780050052008c01780250d3a0c7c48381bb093608e458e884507e2111406a839716be1a9c07380e50b4a168c57c8633094a0b7c0bb8435118a1a0c23680470b1e151c092404f805e00a42c68004805f00bc1898023006e2a0c001885c806f00a4002802b861606f40ae802b161900be001802f060a21a2017c023000a00a458e800310c621341f880bc801300bc38481bd005200140118045163a00dc027831500120cf448e87110b4e01c41cb400988c2008c01b8907005206f40028045163a013c24d833d123a1ce439d82f90011013e389891d120e1cda01bc029000a008c02281bd00061c6c19e891d0e7e05e40768366804700140118248805300a40278052804b127c5bc4007910e000e01280050042015c0128021000a0d04003825504720c1c2e8833111b612c40f7808101d22c4436e806502c22e6c4d4855307a209dc2f18003006e01a45854065868200840038025000a08e4183833101022c444d48b9b00de00dc13b405780ae0192012c04f00521fb441d806d004a001412a883b00da0c4453f816d07ee1c02036c06d009f008c027406d868200a4036407183021c5a037c4b1026d01b63a387dd144620b2035c33d0009019646b8b9c80c30fc4428405598720db4026c065025500be0108023811a00bc002800706060cfc1708023019a0974186810d0266038c125402388ce00bc003800506060cfc18684b1196a02241ff81f900aa20ea003c867005e018400383eb000a033450180e3025d001e1de804d093e00e45328565096e1a9c3548af90c622bc45998af3012a008c05980070c2d018609a804d093e12dc35486311666028c53280e302bd00be3f6802f000901560a980d4809b1ee42208004805b13e4016404b89a606b201ec0c5016d00e612280048037068400d403784ea01d2018c39d07a500be0f3802880130c4c0dd83e708161a9c236862114062d7434c8a7f075e0ec4026851101dd00160178005107600e4004807d093600a425a86b30cf60a243ed402f80720024002807d093610cc014883b004200c41a084b5005e2b1c0388036805f1e5c01787f68063)))) (q (q (ReplayFast.packedGroup 5 0x2fc00a8027006723e40ef81e1065e090a013c0ab000e02940018005017e009c00a8c4306ba133c01981e3043500ce049822e800b000c05f8027002a02940558004804f029405585cd008a2d5a002c005006a0cac0648c430456090a002cc9d06b200cc04c8004802b000c05f8087002a0cac04581e0802b000c05280ab1886028c02684cf006e086a001c0a50156000c5958027000600ec06380a501562c7c35a805300c60b74595835d09a6005405886b9082e0f7201dc0ab014a000c58f835d09a2133c26e8b230162034c00580070aee00ec0498043156a2a8455686cb1575000e003806500a62204052800b0156000c2e685c3007e1b5c5b98084807f00040348437150a2a6454d82b700b627b401a809300ba0b1c01187748007002c05280ab1886000c01a803f168a029401d400380a6220400580a501562c8c1ac83bd156a2a845568061000501a65238a4b00d62922032c0a500520294055808f010e327435a8c4302760b740318007018e206412883dd02d60aa2031c007102602940558c4305b60ba4151405f910223dc05389268017014c05580a50015015e3c280750c2901562458c0900ae173a028c071012a01dc02d8a548077015401d805100da283202acaeb15ca01bc505405180d600ea026c017010e0d72022c0af017100c616e80b3018a30fc01f842b07ae0f2401880d909a6011409f80c3082d003605980c506b20d5c00684d309a2234c1dd80d8808b00fc35c816a80170db41b584cf001500ae5708ae900d2283a014c02b002e02ac014808e805f14742798b8500362d02015c053002e01fc0314029802e014c03f80ab010e01f41ae802b0a7e005c017804501aa03342828017154200a45564045802e14fc0558c59011100ee573805b140d00a60358aed15a6193c5654017802e02ec05e8029015621ca014c029017a02ec00b8b51045d00a600b80bb017a02ac5ab4017802e00a401d80bd016e0114048804d0052005c05e803b017621e405b804501590136111804c802f02ec2b380bb005208f45c280171681011601d80bd00bd00a60148051017a011405d8b510169014605d80bd00522d4401d8bbf009b096c04140298052011405e804d016e00f2026c03b017a0132014c0bd0176020411e804510f200a401d80bd00a60152014c03b015202f40858029013a049c0608065145229dc50b8a9304d601441cf8512818328641e28a8a815b02a45508065152d020626780ab06ad01160228081024e0884084883a810300ec0958393017602f40404045817a02ec0568045010302dc0558b570121011609380448077031405980bd0182020426a803b00a6) (ReplayFast.packedGroup 4 0x8c00387848017000c052805300720222002c003014a014c0038785000a007c00580110166003c01c802380e6069c04b89ee80230014052805319120b7400f800b014a014c00285e7000e1e140558023037e02fc0084023858e008c42c816f0fe5007e05283690009003e0528053000a1b5461b8007015602c405989ab0082015a005c053001602945c680048017001400180a500a602ac0058051018a02cc16e88f700210036027813f195a0232005c00500a600e2002c0a5000a005c2014005800602940028075014a02242e68aac800b000c05280890b9a0294014400380c6002c0528053000e02ac00180b700622204002800d003e003c2e280338002009e0338a4e803f1e14439801c801f000c16e80b3018a02dc031805301560f24245801f001e105c65685890b9d007e00182dd00c6031405983c9091602ac0038053014a00140068031002e0d7426984170026024c00ac01d0f09003616e80b3018a1b5c1ae835909a60f2400f400580060b7405980c5016e018c05280530156001419581e10192005400683c900a9005616e80b3018a005c05280ab16462d5c1e482430916012c21e40058006031400b80a500a6001c055800500662c8a002c007014a000c00b80c5000a00d402c4005814a02ac621822e8007001c0298003000a)) (q (ReplayFast.packedGroup 3 0x62009c00b00a602942e28b8d110202dc019401180a60294002800b171a171416e80c5002e02bc00180070a3a00bc00881070df615dc1da83e90026036405081bf05c606f416d805f162a00b436e807a802700140578003014a002c017851d002215dc1da83e90df6041c0298b8d0b8a005c16e80b7000e02ac242843d082e013c5e3801312a200740d8802a80230294002800b005e14fc28e85c5018a02dc057800300a6001c055801b019e00843c2857905c60ed466583e901ae105c0098820801f14f429f82b3017e06fc05781430282274c58d400b8016029402985cd000601e2005c003014a002c012836900a2) (q (ReplayFast.packedGroup 2 0x341e583090195003600580c5000a02bc06c800105ba02dc02980ab00190006009801100a60294002800b171a171400b8881016e000c00380010122009c04f800f008d004e2e28053014a002c5c68017110202dc00180070002024404d8026802317140088053014a002c5c68017016e000c00980910092) (ReplayFast.packedGroup 1 0x14a000c00580b7000200f402980a5000a001c055803906d20db44d58014800b0024002800b037a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18869 : (runProg 6 (evenMask 217) (s18869,get4 s18869 0) p18869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h39 h46 h56 h62 h64 h80 h84 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u90 := (R (R (R (R (R Z5628 u26 26) u39 39) u56 56) u103 103) u120 120)
  have u92 := (R u124 (R u90 (R u84 Z1454 84) 90) 124)
  have good : Claims4 f s18869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5430,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z6842,Z936,Z936⟩,(R Z2078 u103 103),Z3326⟩,⟨⟨(R u84 Z175 84),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1203,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1203,Z1203⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R Z348 u103 103),(R Z6252 u92 92),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 (R u90 Z1527 90) 93),(R u113 Z2556 113),Z3881⟩,⟨⟨Z542,(R Z6458 u88 88),Z542,Z542⟩,Z1828,Z2893,(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1025 84),Z7054,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R Z2159 u44 44) u46 46),Z3390⟩,⟨⟨Z244,Z6046,Z244,Z244⟩,⟨(R u90 Z1353 90),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2394 45),Z3733⟩,⟨⟨(R Z377 u16 16),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1580 93),(R u113 Z2604 113),Z4804⟩,⟨⟨Z565,(R Z6520 u92 92),Z565,Z565⟩,Z1857,Z2999,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5571,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z2223 108),Z3489⟩,⟨⟨Z283,Z6106,Z283,Z283⟩,⟨(R Z1407 u92 92),Z7492,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u108 Z2478 108),Z3794⟩,⟨⟨(R u65 Z446 65),Z6350,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1655 u80 80) u92 92),(R u124 (R u84 Z2674 84) 124),Z4849⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6588,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1937,(R u124 Z3079 124),Z5182⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5717 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R Z7401 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u124 (R u108 Z2284 108) 124),Z3550⟩,⟨⟨Z299,Z6162,Z299,Z299⟩,⟨(R u93 Z1490 93),(R Z7768 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2524 49),Z3852⟩,⟨⟨(R u90 Z501 90),Z6416,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1765,Z2779,(R (R Z4913 u39 39) u103 103)⟩,⟨⟨(R Z773 u80 80),(R (R Z6764 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1970,Z3242,(R (R Z5269 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5450 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z959 u17 17) u20 20),Z6857,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z2082 u120 120),Z3337⟩,⟨⟨Z180,(R (R Z5859 u56 56) u120 120),Z180,Z180⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z7442 u16 16) u80 80) u92 92),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u109 Z2326 109),Z3642⟩,⟨⟨(R Z352 u103 103),Z6260,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 (R u90 Z1532 90) 93),(R u49 Z2576 49),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z547,(R Z6470 u88 88),Z547,Z547⟩,Z1837,(R u113 Z2927 113),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z7072 u16 16) u80 80),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u108 Z2176 108),Z3424⟩,⟨⟨Z258,Z6062,Z258,Z258⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z7465 u16 16) u80 80),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u109 Z2412 109),Z3759⟩,⟨⟨Z392,(R (R Z6316 u16 16) u80 80),Z392,Z392⟩,(R u93 Z1590 93),(R u113 Z2614 113),Z4814⟩,⟨⟨Z579,Z6538,Z579,Z579⟩,(R u108 Z1862 108),(R Z3020 u60 60),(R (R Z5107 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R (R Z7299 u16 16) u80 80),Z1105,Z1105⟩,Z2231,Z3496⟩,⟨⟨Z287,Z6114,Z287,Z287⟩,⟨(R Z1411 u92 92),Z7533,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2496 49),Z3800⟩,⟨⟨Z460,Z6366,Z460,Z460⟩,Z1723,(R u113 Z2708 113),Z4858⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6614,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1951,(R u124 (R u108 Z3090 108) 124),Z5221⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5731 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z7406 u16 16) u80 80),Z1155,Z1155⟩,(R u108 Z2290 108),Z3582⟩,⟨⟨Z308,Z6184,Z308,Z308⟩,⟨(R u93 Z1494 93),(R Z7796 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2528 49),Z3856⟩,⟨⟨(R u90 Z505 90),Z6428,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1799,(R Z2785 u126 126),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u26 26),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R Z905 u17 17) u20 20) u26 26),(R (R (R Z905 u17 17) u20 20) u26 26)⟩,Z1975,Z3261,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z969 84),Z6887,(R u84 Z969 84),(R u84 Z969 84)⟩,(R u109 Z2116 109),Z3353⟩,⟨⟨(R u84 Z187 84),Z5974,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z7448 u16 16) u80 80),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,(R u109 Z2359 109),Z3649⟩,⟨⟨Z357,Z6276,Z357,Z357⟩,(R u29 Z1555 29),(R u49 Z2586 49),Z4772⟩,⟨⟨Z555,(R Z6488 u88 88),Z555,Z555⟩,(R u108 Z1849 108),(R u62 Z2952 62),Z5061⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5552,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z7085,Z1042,Z1042⟩,Z2187,Z3452⟩,⟨⟨Z267,Z6072,Z267,Z267⟩,⟨Z1363,(R (R Z7475 u16 16) u80 80),Z1363,Z1363⟩,Z2435,Z3763⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6328 u16 16) u80 80),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u93 Z1594 93),Z2628,Z4819⟩,⟨⟨(R u108 Z595 108),Z6560,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u45 Z1880 45),(R u124 Z3026 124),(R (R Z5130 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5672 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z7311,Z1114,Z1114⟩,(R u124 (R u108 Z2271 108) 124),Z3503⟩,⟨⟨Z291,(R Z6128 u92 92),Z291,Z291⟩,⟨(R u29 Z1474 29),(R (R (R Z7642 u64 64) u88 88) u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2507 113),Z3820⟩,⟨⟨(R Z483 u26 26),Z6386,(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1736 u33 33),Z2731,Z4875⟩,⟨⟨(R Z721 u80 80),Z6660,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1960,(R u109 (R u93 Z3147 93) 109),Z5247⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5753 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1186,(R (R Z7419 u16 16) u80 80),Z1186,Z1186⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨Z328,Z6202,Z328,Z328⟩,(R u93 Z1498 93),(R u49 Z2532 49),Z3868⟩,⟨⟨Z519,Z6440,Z519,Z519⟩,(R Z1815 u97 97),(R (R Z2810 u39 39) u56 56),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨(R u84 Z921 84),(R (R Z6787 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,Z2045,(R (R Z3314 u120 120) u126 126),(R (R Z5294 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z35,Z35⟩,⟨Z980,(R (R Z6937 u16 16) u80 80),Z980,Z980⟩,Z2136,Z3373⟩,⟨⟨(R u65 Z221 65),Z6030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2381 u126 126),Z3689⟩,⟨⟨Z365,(R (R Z6298 u16 16) u80 80),Z365,Z365⟩,(R u29 Z1566 29),(R u49 Z2590 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z560,(R Z6500 u92 92),Z560,Z560⟩,(R u108 Z1853 108),(R u124 (R u90 Z2976 90) 124),Z5072⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5560 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2211 u44 44),Z3462⟩,⟨⟨Z276,Z6090,Z276,Z276⟩,⟨Z1375,(R (R Z7484 u16 16) u80 80),Z1375,Z1375⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3769⟩,⟨⟨(R u1 Z420 1),(R (R Z6342 u16 16) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1630 u16 16) u64 64),(R (R (R Z2653 u20 20) u56 56) u60 60),Z4840⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6578,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 Z1917 109),(R u124 Z3034 124),(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5694 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z7371,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u124 (R u108 Z2276 108) 124),Z3524⟩,⟨⟨Z295,Z6140,Z295,Z295⟩,⟨(R u93 Z1486 93),(R Z7706 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨(R u90 Z495 90),(R Z6408 u92 92),(R u90 Z495 90),(R u90 Z495 90)⟩,(R Z1760 u97 97),(R u62 Z2752 62),Z4888⟩,⟨⟨(R Z748 u16 16),Z6680,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1966,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z5259⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1196 u88 88),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2318 109),Z3618⟩,⟨⟨Z334,(R (R Z6236 u16 16) u80 80),Z334,Z334⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2552 113),Z3877⟩,⟨⟨Z531,(R (R Z6449 u88 88) u92 92),Z531,Z531⟩,Z1821,(R (R Z2836 u103 103) u120 120),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R u84 Z925 84),(R Z6831 u92 92),(R u84 Z925 84),(R u84 Z925 84)⟩,Z2069,Z3320,Z5419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z6848,Z954,Z954⟩,(R (R Z2079 u103 103) u120 120),Z3327⟩,⟨⟨(R u84 Z177 84),(R (R Z5827 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1204,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z1204,Z1204⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨(R Z349 u103 103),Z6254,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1528 93),(R u113 Z2557 113),Z3882⟩,⟨⟨Z543,(R Z6460 u88 88),Z543,Z543⟩,Z1830,(R u49 Z2895 49),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5523,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1031 84),(R (R Z7068 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u108 Z2164 108),Z3395⟩,⟨⟨Z247,Z6050,Z247,Z247⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z7462 u16 16) u80 80),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,(R u45 Z2395 45),Z3735⟩,⟨⟨Z380,(R (R Z6310 u16 16) u80 80),Z380,Z380⟩,(R u93 Z1581 93),(R u113 Z2605 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z567,(R Z6528 u92 92),Z567,Z567⟩,(R u108 Z1858 108),Z3011,Z5101⟩⟩,⟨⟨⟨Z88,(R (R Z5583 u56 56) u120 120),Z88,Z88⟩,⟨(R Z1091 u81 81),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u108 Z2224 108),Z3491⟩,⟨⟨Z284,Z6108,Z284,Z284⟩,⟨(R Z1408 u92 92),Z7495,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R Z2485 u80 80),Z3795⟩,⟨⟨(R u65 Z447 65),(R Z6354 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1657 u80 80) u88 88) u92 92),(R u49 Z2682 49),Z4850⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6592,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1940,(R u124 (R u108 Z3084 108) 124),(R (R Z5189 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z7402 u16 16) u80 80),Z1148,Z1148⟩,(R u124 (R u108 Z2285 108) 124),Z3555⟩,⟨⟨Z300,Z6170,Z300,Z300⟩,⟨(R u93 Z1491 93),Z7770,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2525 49),Z3853⟩,⟨⟨(R u90 Z502 90),Z6418,(R u90 Z502 90),(R u90 Z502 90)⟩,Z1774,(R (R Z2781 u120 120) u126 126),(R (R Z4917 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),Z6769,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1971,Z3245,(R (R Z5277 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5453,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z6862 u64 64),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u45 Z2084 45),Z3339⟩,⟨⟨(R u84 Z183 84),Z5954,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z7444 u16 16) u80 80),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u109 Z2328 109),Z3644⟩,⟨⟨Z353,Z6262,Z353,Z353⟩,(R u93 Z1534 93),(R u49 Z2577 49),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z548,(R Z6472 u88 88),Z548,Z548⟩,Z1845,(R u113 Z2933 113),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5534 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z7078 u16 16) u80 80),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R u108 Z2177 108),Z3427⟩,⟨⟨Z261,Z6066,Z261,Z261⟩,⟨(R u90 Z1358 90),(R (R Z7466 u16 16) u80 80),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u109 Z2420 109),Z3760⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6318 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1591 93),(R u113 Z2615 113),Z4816⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z6546,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1863,(R Z3022 u60 60),(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5659 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R Z7301 u16 16) u80 80),Z1107,Z1107⟩,Z2233,Z3498⟩,⟨⟨Z288,Z6118,Z288,Z288⟩,⟨Z1419,(R Z7556 u64 64),Z1419,Z1419⟩,(R u49 Z2499 49),Z3810⟩,⟨⟨Z466,Z6368,Z466,Z466⟩,Z1729,(R u113 Z2713 113),(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R Z718 u80 80),Z6620,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1954,(R u124 (R u108 Z3092 108) 124),Z5226⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5734 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z7409 u16 16) u80 80),Z1158,Z1158⟩,(R u45 Z2303 45),Z3589⟩,⟨⟨Z314,Z6194,Z314,Z314⟩,⟨(R u93 Z1495 93),(R Z7807 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2529 49),Z3857⟩,⟨⟨Z507,Z6434,Z507,Z507⟩,(R (R Z1812 u97 97) u103 103),(R (R Z2786 u120 120) u126 126),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z6783 u16 16) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z2030,Z3263,(R (R Z5286 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),(R (R Z6932 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 Z2122 109),Z3357⟩,⟨⟨Z189,Z5990,Z189,Z189⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z7449 u16 16) u80 80),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u109 Z2360 109),Z3651⟩,⟨⟨Z359,Z6280,Z359,Z359⟩,(R u29 Z1556 29),(R u49 Z2587 49),Z4773⟩,⟨⟨Z556,(R Z6494 u92 92),Z556,Z556⟩,Z1850,(R u62 Z2963 62),Z5062⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5555 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z7086,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2189,Z3454⟩,⟨⟨Z268,Z6078,Z268,Z268⟩,⟨Z1368,(R (R Z7477 u16 16) u80 80),Z1368,Z1368⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3764⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6330 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u93 Z1595 93),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u108 Z600 108),Z6564,(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1894 u33 33) u39 39),(R u124 Z3029 124),Z5137⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5680 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,Z7314,Z1119,Z1119⟩,(R u108 Z2272 108),Z3505⟩,⟨⟨Z292,Z6130,Z292,Z292⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7677 u64 64) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2508 113),Z3821⟩,⟨⟨Z486,Z6390,Z486,Z486⟩,Z1755,Z2734,(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120)⟩,⟨⟨Z722,Z6662,Z722,Z722⟩,Z1961,(R u109 (R u93 Z3150 93) 109),Z5249⟩⟩,⟨⟨⟨Z163,(R (R Z5757 u56 56) u120 120),Z163,Z163⟩,⟨Z1190,(R (R Z7421 u16 16) u80 80),Z1190,Z1190⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨Z329,Z6210,Z329,Z329⟩,(R u93 Z1499 93),(R u113 Z2549 113),Z3873⟩,⟨⟨Z522,Z6442,Z522,Z522⟩,(R (R Z1817 u97 97) u103 103),Z2828,Z4978⟩,⟨⟨(R u84 Z922 84),(R (R Z6791 u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,Z2048,Z3317,(R (R Z5299 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5487 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u81 81),(R (R Z6940 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2156,Z3375⟩,⟨⟨(R u65 Z227 65),Z6034,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2383 45),Z3691⟩,⟨⟨Z366,(R (R Z6300 u16 16) u80 80),Z366,Z366⟩,(R u29 Z1567 29),(R u49 Z2591 49),Z4783⟩,⟨⟨Z561,(R Z6512 u92 92),Z561,Z561⟩,Z1854,(R u124 (R u90 Z2987 90) 124),Z5088⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u108 Z2217 108),Z3465⟩,⟨⟨Z277,Z6094,Z277,Z277⟩,⟨Z1376,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1376,Z1376⟩,(R u108 Z2466 108),Z3771⟩,⟨⟨(R u65 Z434 65),(R (R Z6344 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1631 u16 16) u64 64),(R (R (R Z2654 u20 20) u56 56) u60 60),Z4842⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6580,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1920 u97 97) u103 103),(R u124 Z3035 124),(R (R Z5171 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5697,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R (R Z7398 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u124 (R u108 Z2278 108) 124),Z3531⟩,⟨⟨Z296,Z6146,Z296,Z296⟩,⟨(R u93 Z1487 93),Z7733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3843⟩,⟨⟨Z496,Z6410,Z496,Z496⟩,(R Z1761 u97 97),(R u62 Z2754 62),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z768,Z6692,Z768,Z768⟩,Z1967,Z3211,(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5795 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1197 u88 88),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨Z340,Z6238,Z340,Z340⟩,(R u29 Z1508 29),(R u113 Z2553 113),Z3878⟩,⟨⟨Z536,(R (R Z6452 u88 88) u92 92),Z536,Z536⟩,Z1822,(R (R Z2837 u103 103) u120 120),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨(R u90 Z926 90),(R Z6833 u92 92),(R u90 Z926 90),(R u90 Z926 90)⟩,Z2071,Z3321,Z5422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5446 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z6850,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R (R Z2080 u103 103) u120 120),Z3328⟩,⟨⟨Z178,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z178,Z178⟩,⟨Z1209,(R (R (R Z7435 u16 16) u80 80) u92 92),Z1209,Z1209⟩,(R u109 Z2324 109),Z3639⟩,⟨⟨(R Z350 u103 103),Z6256,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1529 93),(R u113 Z2558 113),Z3885⟩,⟨⟨Z544,(R Z6462 u88 88),Z544,Z544⟩,Z1831,(R u49 Z2902 49),(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5524 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z7069 u16 16) u80 80),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,Z2170,Z3417⟩,⟨⟨Z249,(R Z6058 u92 92),Z249,Z249⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z7463 u16 16) u80 80),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,(R u45 Z2398 45),Z3756⟩,⟨⟨Z383,(R (R Z6312 u16 16) u80 80),Z383,Z383⟩,(R u93 Z1582 93),(R u113 Z2612 113),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z568,Z6534,Z568,Z568⟩,(R u108 Z1859 108),Z3016,Z5103⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1095,Z1095⟩,(R u108 Z2225 108),Z3493⟩,⟨⟨Z285,(R (R Z6110 u16 16) u80 80),Z285,Z285⟩,⟨(R Z1409 u92 92),(R Z7503 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2490 49),Z3797⟩,⟨⟨Z455,(R Z6358 u92 92),Z455,Z455⟩,(R (R (R Z1658 u80 80) u88 88) u92 92),(R u49 Z2688 49),Z4852⟩,⟨⟨Z671,(R Z6600 u64 64),Z671,Z671⟩,Z1943,(R u124 (R u108 Z3086 108) 124),Z5208⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5725 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,(R (R Z7403 u16 16) u80 80),Z1151,Z1151⟩,(R u124 (R u108 Z2287 108) 124),Z3559⟩,⟨⟨Z302,Z6178,Z302,Z302⟩,⟨(R u93 Z1492 93),(R Z7775 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2526 49),Z3854⟩,⟨⟨Z503,Z6420,Z503,Z503⟩,(R (R Z1788 u33 33) u39 39),(R Z2783 u120 120),Z4923⟩,⟨⟨Z776,Z6771,Z776,Z776⟩,Z1972,Z3258,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5456 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R Z6873 u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u109 Z2110 109),Z3351⟩,⟨⟨(R u84 Z184 84),(R (R Z5970 u16 16) u80 80),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1254,(R (R Z7445 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2356 109),Z3645⟩,⟨⟨Z354,Z6270,Z354,Z354⟩,Z1553,(R u49 Z2578 49),Z4753⟩,⟨⟨Z550,(R Z6476 u88 88),Z550,Z550⟩,(R u108 Z1846 108),Z2942,(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5538 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R Z7080 u16 16) u80 80),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,Z2179,Z3434⟩,⟨⟨Z263,Z6068,Z263,Z263⟩,⟨(R (R u90 Z1359 90) u92 92),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,(R u109 Z2421 109),Z3761⟩,⟨⟨(R Z402 u88 88),(R (R Z6320 u16 16) u80 80),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u93 Z1592 93),(R u113 Z2616 113),Z4817⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6548,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1867,(R Z3023 u60 60),Z5114⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5662,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,(R (R Z7305 u16 16) u80 80),Z1108,Z1108⟩,Z2235,Z3500⟩,⟨⟨Z289,Z6120,Z289,Z289⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R Z7567 u88 88) u92 92),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3811⟩,⟨⟨Z472,Z6378,Z472,Z472⟩,Z1730,(R u113 Z2719 113),Z4867⟩,⟨⟨(R Z719 u80 80),Z6656,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1956,(R u124 (R u108 Z3095 108) 124),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5739 u56 56) u120 120),Z139,Z139⟩,⟨Z1164,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1164,Z1164⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3591⟩,⟨⟨Z317,Z6198,Z317,Z317⟩,⟨(R u93 Z1496 93),(R Z7836 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨Z512,Z6436,Z512,Z512⟩,(R (R Z1813 u97 97) u103 103),Z2787,Z4970⟩,⟨⟨(R (R (R Z907 u17 17) u20 20) u26 26),(R (R Z6784 u16 16) u80 80),(R (R (R Z907 u17 17) u20 20) u26 26),(R (R (R Z907 u17 17) u20 20) u26 26)⟩,Z2041,(R u124 Z3296 124),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5469 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u109 Z2128 109),Z3359⟩,⟨⟨(R u1 Z195 1),Z5998,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z7451 u16 16) u80 80),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u109 Z2362 109),Z3665⟩,⟨⟨Z360,Z6288,Z360,Z360⟩,(R u29 Z1557 29),(R u49 Z2588 49),Z4774⟩,⟨⟨Z557,(R Z6496 u92 92),Z557,Z557⟩,Z1851,(R (R Z2970 u26 26) u60 60),(R (R Z5065 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5558,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z7089,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2205,Z3456⟩,⟨⟨Z270,Z6082,Z270,Z270⟩,⟨Z1369,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1369,Z1369⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3765⟩,⟨⟨(R u1 Z408 1),(R (R Z6334 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1606,(R (R Z2651 u20 20) u56 56),Z4825⟩,⟨⟨(R u108 Z606 108),(R Z6568 u64 64),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u109 Z1905 109),(R u124 Z3031 124),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z7354,Z1140,Z1140⟩,(R u124 (R u108 Z2274 108) 124),Z3506⟩,⟨⟨Z293,Z6134,Z293,Z293⟩,⟨(R u93 Z1484 93),(R Z7689 u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2511 113),Z3823⟩,⟨⟨(R u90 Z488 90),Z6394,(R u90 Z488 90),(R u90 Z488 90)⟩,Z1756,(R u62 Z2742 62),(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z724,Z6666,Z724,Z724⟩,Z1962,(R u109 (R u93 Z3151 93) 109),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5762 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1193,(R (R (R (R Z7423 u16 16) u80 80) u88 88) u92 92),Z1193,Z1193⟩,(R u109 Z2316 109),Z3615⟩,⟨⟨Z331,Z6218,Z331,Z331⟩,(R u29 Z1502 29),(R u113 Z2550 113),Z3874⟩,⟨⟨Z524,Z6444,Z524,Z524⟩,Z1818,Z2831,(R (R Z4994 u39 39) u103 103)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R (R Z2051 u39 39) u56 56),Z3318,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5490 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),(R (R Z6941 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R (R Z2157 u44 44) u46 46),Z3382⟩,⟨⟨(R u65 Z232 65),Z6038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1341 90),(R (R Z7456 u16 16) u80 80),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 Z2385 45),Z3708⟩,⟨⟨Z369,(R (R (R Z6302 u16 16) u80 80) u88 88),Z369,Z369⟩,(R u29 Z1568 29),(R u113 Z2602 113),Z4799⟩,⟨⟨Z562,(R Z6516 u92 92),Z562,Z562⟩,(R u108 Z1855 108),(R u124 (R u90 Z2988 90) 124),Z5091⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5565 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z2219 108),Z3467⟩,⟨⟨Z281,(R Z6098 u64 64),Z281,Z281⟩,⟨Z1380,(R (R Z7486 u16 16) u80 80),Z1380,Z1380⟩,(R u108 Z2467 108),Z3773⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1632 u16 16) u64 64),(R u124 (R u84 Z2663 84) 124),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6584,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1924,Z3044,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5704 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u124 (R u108 Z2280 108) 124),Z3546⟩,⟨⟨Z297,Z6154,Z297,Z297⟩,⟨(R u93 Z1488 93),Z7735,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2522,Z3848⟩,⟨⟨(R u90 Z497 90),Z6412,(R u90 Z497 90),(R u90 Z497 90)⟩,(R Z1762 u97 97),(R Z2757 u56 56),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R Z771 u80 80),Z6696,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1968,(R (R Z3234 u61 61) u64 64),(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z172,Z172⟩,⟨(R Z1198 u88 88),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨Z343,Z6242,Z343,Z343⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2554 113),Z3879⟩,⟨⟨Z539,(R Z6454 u88 88),Z539,Z539⟩,Z1824,(R (R Z2838 u103 103) u120 120),(R (R Z5013 u39 39) u103 103)⟩,⟨⟨(R u90 Z927 90),Z6839,(R u90 Z927 90),(R u90 Z927 90)⟩,Z2074,Z3323,(R (R Z5423 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R Z6855 u64 64),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R (R Z2081 u103 103) u120 120),Z3331⟩,⟨⟨(R u84 Z179 84),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1215,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1215,Z1215⟩,(R u109 Z2325 109),Z3641⟩,⟨⟨(R Z351 u103 103),Z6258,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 (R u90 Z1531 90) 93),Z2575,Z4742⟩,⟨⟨Z546,(R Z6464 u88 88),Z546,Z546⟩,Z1834,(R u113 Z2921 113),(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5528 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,(R u108 Z2173 108),Z3422⟩,⟨⟨Z256,(R Z6060 u92 92),Z256,Z256⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z7464 u16 16) u80 80),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,(R u109 Z2411 109),Z3758⟩,⟨⟨Z386,(R (R Z6314 u16 16) u80 80),Z386,Z386⟩,(R u93 Z1583 93),(R u113 Z2613 113),Z4812⟩,⟨⟨Z573,Z6536,Z573,Z573⟩,Z1860,Z3018,Z5106⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5655 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1099,(R (R Z7298 u16 16) u80 80),Z1099,Z1099⟩,Z2230,Z3495⟩,⟨⟨Z286,(R (R Z6112 u16 16) u80 80),Z286,Z286⟩,⟨(R Z1410 u92 92),(R Z7506 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2495 49),Z3799⟩,⟨⟨Z459,Z6362,Z459,Z459⟩,Z1712,(R u49 Z2693 49),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6606,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1948 u46 46),(R u124 Z3089 124),(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z7405 u16 16) u80 80),Z1154,Z1154⟩,(R u124 (R u108 Z2288 108) 124),Z3581⟩,⟨⟨Z305,Z6182,Z305,Z305⟩,⟨(R u93 Z1493 93),(R Z7786 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2527 49),Z3855⟩,⟨⟨(R u90 Z504 90),Z6426,(R u90 Z504 90),(R u90 Z504 90)⟩,(R Z1789 u33 33),(R (R Z2784 u120 120) u126 126),(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z883,Z6773,Z883,Z883⟩,Z1974,Z3260,(R (R Z5281 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5460 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R Z6883 u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u109 Z2115 109),Z3352⟩,⟨⟨(R u84 Z186 84),(R (R Z5972 u16 16) u80 80),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z7447 u16 16) u80 80),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u109 Z2357 109),Z3647⟩,⟨⟨Z356,Z6272,Z356,Z356⟩,(R u29 Z1554 29),(R u49 Z2579 49),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z551,(R Z6478 u88 88),Z551,Z551⟩,Z1848,Z2946,Z5059⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5543 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z7082,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,Z2182,Z3451⟩,⟨⟨Z264,Z6070,Z264,Z264⟩,⟨Z1360,(R (R Z7474 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2424 109),Z3762⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6326 u16 16) u80 80),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u93 Z1593 93),(R u113 Z2617 113),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z593,Z6554,Z593,Z593⟩,(R u45 Z1879 45),(R Z3024 u60 60),Z5127⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5664 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1111,Z1111⟩,Z2241,Z3501⟩,⟨⟨Z290,(R Z6122 u88 88),Z290,Z290⟩,⟨(R u29 Z1468 29),(R (R Z7641 u88 88) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z477,Z6382,Z477,Z477⟩,(R Z1735 u33 33),(R u113 Z2720 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R Z720 u80 80),Z6658,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1957,(R u124 (R Z3100 u92 92) 124),Z5234⟩⟩,⟨⟨⟨Z141,(R (R Z5749 u56 56) u120 120),Z141,Z141⟩,⟨Z1167,(R (R Z7415 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2313 109),Z3596⟩,⟨⟨(R Z323 u39 39),Z6200,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1497 93),(R u49 Z2531 49),Z3866⟩,⟨⟨Z518,Z6438,Z518,Z518⟩,(R (R Z1814 u97 97) u103 103),Z2802,(R (R Z4971 u39 39) u103 103)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z6785 u16 16) u80 80),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2043,(R u124 Z3297 124),(R (R Z5291 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5477 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z979,(R (R Z6936 u16 16) u80 80),Z979,Z979⟩,(R Z2133 u97 97),Z3372⟩,⟨⟨(R u1 Z207 1),Z6014,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2364 109),Z3675⟩,⟨⟨Z363,(R (R Z6294 u16 16) u80 80),Z363,Z363⟩,(R u29 Z1565 29),(R u49 Z2589 49),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z559,(R Z6498 u92 92),Z559,Z559⟩,(R u108 Z1852 108),(R u124 Z2975 124),(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5559 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u17 17),(R (R Z7173 u16 16) u80 80),(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z2209,Z3460⟩,⟨⟨Z275,Z6086,Z275,Z275⟩,⟨Z1370,(R (R Z7481 u16 16) u80 80),Z1370,Z1370⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3767⟩,⟨⟨(R u1 Z414 1),(R (R Z6340 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1629 u16 16) u64 64),(R (R Z2652 u20 20) u60 60),Z4838⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6570,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u109 Z1906 109),(R u124 Z3032 124),Z5147⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5686 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z7356,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u108 Z2275 108),Z3519⟩,⟨⟨Z294,Z6138,Z294,Z294⟩,⟨(R u93 Z1485 93),(R Z7691 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2512 113),Z3825⟩,⟨⟨(R u90 Z491 90),(R Z6404 u88 88),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z1759 u97 97),(R u62 Z2751 62),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R Z747 u16 16),Z6668,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1963,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z5257⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1195 u88 88),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2317 109),Z3616⟩,⟨⟨Z332,(R (R Z6234 u16 16) u80 80),Z332,Z332⟩,(R u29 Z1503 29),(R u113 Z2551 113),Z3875⟩,⟨⟨Z525,(R Z6448 u64 64),Z525,Z525⟩,Z1819,(R (R Z2834 u103 103) u120 120),(R (R Z4998 u56 56) u120 120)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z6829 u92 92),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R (R Z2053 u39 39) u56 56),Z3319,(R (R Z5309 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5505 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R (R Z6944 u16 16) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R Z2158 u44 44) u46 46),Z3385⟩,⟨⟨(R u65 Z233 65),(R (R Z6042 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1350 90),(R (R Z7459 u16 16) u80 80),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨Z372,(R (R (R Z6304 u16 16) u80 80) u88 88),Z372,Z372⟩,(R u29 Z1569 29),(R u113 Z2603 113),Z4802⟩,⟨⟨Z563,(R Z6518 u92 92),Z563,Z563⟩,Z1856,(R u90 Z2992 90),(R (R Z5094 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5568 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u108 Z2220 108),Z3488⟩,⟨⟨Z282,Z6102,Z282,Z282⟩,⟨Z1406,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1406,Z1406⟩,(R u108 Z2472 108),Z3793⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1653 u80 80) u88 88) u92 92),(R u124 (R u84 Z2669 84) 124),Z4848⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6586,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1936,Z3051,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5709 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1146,Z1146⟩,(R u124 (R u108 Z2282 108) 124),Z3547⟩,⟨⟨Z298,Z6156,Z298,Z298⟩,⟨(R u93 Z1489 93),Z7742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2523 49),Z3850⟩,⟨⟨(R u90 Z499 90),Z6414,(R u90 Z499 90),(R u90 Z499 90)⟩,(R Z1763 u97 97),Z2770,Z4907⟩,⟨⟨(R Z772 u80 80),(R (R Z6749 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1969,(R (R Z3235 u61 61) u64 64),Z5267⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5822 u39 39) u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1199 u88 88),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2321 109),Z3632⟩,⟨⟨Z347,(R Z6248 u88 88),Z347,Z347⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2555 113),Z3880⟩,⟨⟨Z541,(R Z6456 u88 88),Z541,Z541⟩,Z1825,(R Z2839 u103 103),(R (R Z5021 u39 39) u103 103)⟩,⟨⟨(R u90 Z929 90),Z6840,(R u90 Z929 90),(R u90 Z929 90)⟩,(R (R Z2077 u103 103) u120 120),Z3325,(R (R Z5427 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18869 ok18869)
